/**
 * Real Meteora DLMM (mainnet bytes, pinned by scripts/fetch-meteora-dlmm.sh) in LiteSVM.
 *
 * Instructions are encoded from the IDL shipped in @meteora-ag/dlmm (0.12.0) and accounts are derived with the
 * SDK's own PDA helpers, so nothing about Meteora's account model is hand-written here. Prices move only by real
 * swaps through the real program.
 */
import { existsSync, readFileSync } from "fs";
import { join, resolve } from "path";
import { BorshCoder, type Idl } from "@coral-xyz/anchor";
import BN from "bn.js";
import {
  IDL,
  deriveBinArray,
  deriveBinArrayBitmapExtension,
  deriveCustomizablePermissionlessLbPair,
  deriveEventAuthority,
  deriveOracle,
  deriveReserve,
} from "@meteora-ag/dlmm";
import { Clock, FailedTransactionMetadata, LiteSVM, TransactionMetadata } from "litesvm";
import type { Address, Lamports } from "@solana/kit";
import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import {
  MINT_SIZE,
  NATIVE_MINT,
  TOKEN_PROGRAM_ID,
  createAssociatedTokenAccountIdempotentInstruction,
  createInitializeMintInstruction,
  createSyncNativeInstruction,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";

export const ROOT = resolve(import.meta.dir, "../..");
export const METEORA_SO = join(ROOT, "tests/fixtures/meteora_dlmm_mainnet.so");
export const HAVE_METEORA = existsSync(METEORA_SO);
export const METEORA = new PublicKey("LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo");
export const MEMO = new PublicKey("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
export const RENT = new PublicKey("SysvarRent111111111111111111111111111111111");
export const [EVENT_AUTHORITY] = deriveEventAuthority(METEORA);
export const BINS_PER_ARRAY = 70;

const coder = new BorshCoder(IDL as unknown as Idl);
export const addr = (pk: PublicKey) => pk.toBase58() as Address;
export type Res = TransactionMetadata | FailedTransactionMetadata;

export function send(svm: LiteSVM, ixs: TransactionInstruction[], payer: Keypair, signers: Keypair[] = [payer]): Res {
  // Real Meteora needs more than the 200k default (e.g. initialize_bin_array); mainnet callers set this too.
  const tx = new Transaction({ feePayer: payer.publicKey, recentBlockhash: svm.latestBlockhash() })
    .add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.sign(...signers);
  const signatures: Record<string, Uint8Array> = {};
  for (const s of tx.signatures) signatures[s.publicKey.toBase58()] = new Uint8Array(s.signature!);
  const res = svm.sendTransaction({ messageBytes: tx.serializeMessage(), signatures } as never);
  svm.expireBlockhash();
  return res;
}
export function ok(res: Res, label: string): TransactionMetadata {
  if (res instanceof FailedTransactionMetadata) {
    throw new Error(`${label} FAILED: ${res.toString()}\n${res.meta().logs().join("\n")}`);
  }
  return res;
}
export function logsOf(res: Res): string[] {
  return res instanceof FailedTransactionMetadata ? res.meta().logs() : res.logs();
}

/** `floor(bin / 70)`, the bin array index Meteora uses (negative bins round down). */
export const binArrayIndex = (bin: number) => Math.floor(bin / BINS_PER_ARRAY);
export const binArrayPda = (lbPair: PublicKey, index: number) => deriveBinArray(lbPair, new BN(index), METEORA)[0];

/** Meteora's `emit_cpi!` events from a transaction's inner instructions (8-byte event-ix tag, then the event). */
const EVENT_IX_TAG = Buffer.from("e445a52e51cb9a1d", "hex");
export function meteoraEvents(res: TransactionMetadata): { name: string; data: Record<string, unknown> }[] {
  const out: { name: string; data: Record<string, unknown> }[] = [];
  for (const group of res.innerInstructions()) {
    for (const ii of group) {
      const d = Buffer.from(ii.instruction().data());
      if (d.length < 16 || !d.subarray(0, 8).equals(EVENT_IX_TAG)) continue;
      const ev = coder.events.decode(d.subarray(8).toString("base64"));
      if (ev) out.push(ev as { name: string; data: Record<string, unknown> });
    }
  }
  return out;
}

/** A Meteora instruction from the IDL: `accounts` in IDL order as [pubkey, writable, signer]. */
export function meteoraIx(name: string, args: Record<string, unknown>, accounts: [PublicKey, boolean, boolean][], rest: PublicKey[] = []) {
  return new TransactionInstruction({
    programId: METEORA,
    keys: [
      ...accounts.map(([pubkey, isWritable, isSigner]) => ({ pubkey, isWritable, isSigner })),
      ...rest.map((pubkey) => ({ pubkey, isWritable: true, isSigner: false })),
    ],
    data: coder.instruction.encode(name, args),
  });
}

export interface RealWorld {
  svm: LiteSVM;
  payer: Keypair;
  mintX: PublicKey;
  mintY: PublicKey;
  /** Token program of each mint (SPL Token or Token-2022). */
  tpX: PublicKey;
  tpY: PublicKey;
  /** BinArrayBitmapExtension PDA when the pair has one, else the Meteora program id (Anchor's None). */
  bitmap: PublicKey;
  lbPair: PublicKey;
  reserveX: PublicKey;
  reserveY: PublicKey;
  oracle: PublicKey;
  binStep: number;
  /** Creates bin arrays covering [loBin, hiBin] (idempotent). */
  ensureBinArrays: (loBin: number, hiBin: number) => PublicKey[];
  binArraysFor: (loBin: number, hiBin: number) => PublicKey[];
  activeId: () => number;
  warp: (slots: bigint, secs: bigint) => void;
  bal: (ta: PublicKey) => bigint;
  /** Creates `owner`'s ATA (real ATA program) and credits `amount`: wrapped SOL via lamports + SyncNative,
   * any other mint by raising the token account's amount (mint authorities of cloned mainnet mints are not ours). */
  mintTo: (mint: PublicKey, owner: PublicKey, amount: bigint) => PublicKey;
}

/** Shared world plumbing once the pair exists. */
function finishWorld(
  svm: LiteSVM,
  payer: Keypair,
  f: { mintX: PublicKey; mintY: PublicKey; tpX: PublicKey; tpY: PublicKey; lbPair: PublicKey; reserveX: PublicKey; reserveY: PublicKey; oracle: PublicKey; bitmap: PublicKey; binStep: number },
): RealWorld {
  const binArraysFor = (lo: number, hi: number) => {
    const out: PublicKey[] = [];
    for (let i = binArrayIndex(lo); i <= binArrayIndex(hi); i++) out.push(binArrayPda(f.lbPair, i));
    return out;
  };
  const ensureBinArrays = (lo: number, hi: number) => {
    for (let i = binArrayIndex(lo); i <= binArrayIndex(hi); i++) {
      const ba = binArrayPda(f.lbPair, i);
      if (svm.getAccount(addr(ba)).exists) continue;
      ok(
        send(svm, [meteoraIx("initialize_bin_array", { index: new BN(i) }, [[f.lbPair, false, false], [ba, true, false], [payer.publicKey, true, true], [SystemProgram.programId, false, false]])], payer),
        `initialize_bin_array ${i}`,
      );
    }
    return binArraysFor(lo, hi);
  };
  return {
    svm,
    payer,
    ...f,
    ensureBinArrays,
    binArraysFor,
    activeId: () => {
      const a = svm.getAccount(addr(f.lbPair));
      if (!a.exists) throw new Error("lb pair missing");
      return Buffer.from(a.data).readInt32LE(76);
    },
    warp: (slots, secs) => {
      const c = svm.getClock();
      svm.setClock(new Clock(c.slot + slots, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs));
    },
    bal: (ta) => {
      const a = svm.getAccount(addr(ta));
      return a.exists ? Buffer.from(a.data).readBigUInt64LE(64) : 0n;
    },
    mintTo: makeFund(svm, payer, (m) => (m.equals(f.mintX) ? f.tpX : f.tpY)),
  };
}

function makeFund(svm: LiteSVM, payer: Keypair, tpOf: (mint: PublicKey) => PublicKey) {
  return (mint: PublicKey, owner: PublicKey, amount: bigint) => {
    const tp = tpOf(mint);
    const ata = getAssociatedTokenAddressSync(mint, owner, true, tp);
    const ixs: TransactionInstruction[] = [createAssociatedTokenAccountIdempotentInstruction(payer.publicKey, ata, owner, mint, tp)];
    if (amount > 0n && mint.equals(NATIVE_MINT)) {
      ixs.push(SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: ata, lamports: amount }), createSyncNativeInstruction(ata, tp));
    }
    ok(send(svm, ixs, payer), "fund");
    if (amount > 0n && !mint.equals(NATIVE_MINT)) {
      const a = svm.getAccount(addr(ata));
      if (!a.exists) throw new Error("ATA missing");
      const d = Buffer.from(a.data);
      d.writeBigUInt64LE(d.readBigUInt64LE(64) + amount, 64);
      svm.setAccount({ ...a, data: new Uint8Array(d) });
    }
    return ata;
  };
}

export function realWorld(
  polId: PublicKey,
  polSo: string,
  opts: { active?: number; binStep?: number; tpX?: PublicKey; bitmapExtension?: boolean } = {},
): RealWorld {
  const active = opts.active ?? 0;
  const binStep = opts.binStep ?? 100;
  const tpX = opts.tpX ?? TOKEN_PROGRAM_ID;
  const tpY = TOKEN_PROGRAM_ID;
  const svm = new LiteSVM();
  svm.addProgramFromFile(addr(polId), polSo);
  svm.addProgramFromFile(addr(METEORA), METEORA_SO);
  const c0 = svm.getClock();
  svm.setClock(new Clock(1000n, c0.epochStartTimestamp, c0.epoch, c0.leaderScheduleEpoch, 1_700_000_000n));

  const payer = Keypair.generate();
  svm.airdrop(addr(payer.publicKey), 100_000_000_000n as Lamports);

  const kx = Keypair.generate();
  const ky = Keypair.generate();
  const mintRent = Number(svm.minimumBalanceForRentExemption(BigInt(MINT_SIZE)));
  ok(
    send(
      svm,
      [
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: kx.publicKey, lamports: mintRent, space: MINT_SIZE, programId: tpX }),
        createInitializeMintInstruction(kx.publicKey, 6, payer.publicKey, null, tpX),
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: ky.publicKey, lamports: mintRent, space: MINT_SIZE, programId: tpY }),
        createInitializeMintInstruction(ky.publicKey, 9, payer.publicKey, null, tpY),
      ],
      payer,
      [payer, kx, ky],
    ),
    "mints",
  );
  const mintX = kx.publicKey;
  const mintY = ky.publicKey;
  const mintTo = makeFund(svm, payer, (m) => (m.equals(mintX) ? tpX : tpY));
  const payerX = mintTo(mintX, payer.publicKey, 1n);
  const payerY = mintTo(mintY, payer.publicKey, 1n);

  const [lbPair] = deriveCustomizablePermissionlessLbPair(mintX, mintY, METEORA);
  const [reserveX] = deriveReserve(mintX, lbPair, METEORA);
  const [reserveY] = deriveReserve(mintY, lbPair, METEORA);
  const [oracle] = deriveOracle(lbPair, METEORA);
  const [ext] = deriveBinArrayBitmapExtension(lbPair, METEORA);
  const bitmap = opts.bitmapExtension ? ext : METEORA;
  ok(
    send(
      svm,
      [
        meteoraIx(
          "initialize_customizable_permissionless_lb_pair2",
          {
            params: {
              active_id: active,
              bin_step: binStep,
              base_factor: 10000,
              activation_type: 0,
              has_alpha_vault: false,
              activation_point: null,
              creator_pool_on_off_control: false,
              base_fee_power_factor: 0,
              concrete_function_type: 0,
              collect_fee_mode: 0,
              padding: new Array(60).fill(0),
            },
          },
          [
            [lbPair, true, false],
            [bitmap, !bitmap.equals(METEORA), false], // bin_array_bitmap_extension (Meteora id = None)
            [mintX, false, false],
            [mintY, false, false],
            [reserveX, true, false],
            [reserveY, true, false],
            [oracle, true, false],
            [payerX, false, false],
            [payer.publicKey, true, true],
            [METEORA, false, false], // token_badge_x: None
            [METEORA, false, false], // token_badge_y: None
            [tpX, false, false],
            [tpY, false, false],
            [SystemProgram.programId, false, false],
            [payerY, false, false],
            [EVENT_AUTHORITY, false, false],
            [METEORA, false, false],
          ],
        ),
      ],
      payer,
    ),
    "initialize_customizable_permissionless_lb_pair2",
  );

  if (opts.bitmapExtension && !svm.getAccount(addr(ext)).exists) {
    ok(send(svm, [meteoraIx("initialize_bin_array_bitmap_extension", {}, [[lbPair, false, false], [ext, true, false], [payer.publicKey, true, true], [SystemProgram.programId, false, false], [RENT, false, false]])], payer), "bitmap extension");
  }
  return finishWorld(svm, payer, { mintX, mintY, tpX, tpY, lbPair, reserveX, reserveY, oracle, bitmap, binStep });
}

/** One account of a mainnet snapshot (see scripts/dump-mainnet-pool.ts). */
interface SnapAccount { pubkey: string; owner: string; lamports: number; executable: boolean; data: string }
export interface PoolSnapshot { name: string; lbPair: string; slot: number; unixTimestamp: number; accounts: SnapAccount[] }

/** A live mainnet pair, cloned account-for-account at one slot, with the clock set to that slot's time. */
export function clonedWorld(polId: PublicKey, polSo: string, snapshotPath: string): RealWorld & { snapshot: PoolSnapshot } {
  const snap = JSON.parse(readFileSync(snapshotPath, "utf8")) as PoolSnapshot;
  const svm = new LiteSVM();
  svm.addProgramFromFile(addr(polId), polSo);
  svm.addProgramFromFile(addr(METEORA), METEORA_SO);
  for (const a of snap.accounts) {
    const data = new Uint8Array(Buffer.from(a.data, "base64"));
    svm.setAccount({ address: a.pubkey as Address, lamports: BigInt(a.lamports) as Lamports, data, programAddress: a.owner as Address, executable: a.executable, space: BigInt(data.length) } as never);
  }
  const c0 = svm.getClock();
  svm.setClock(new Clock(BigInt(snap.slot), c0.epochStartTimestamp, c0.epoch, c0.leaderScheduleEpoch, BigInt(snap.unixTimestamp)));
  const payer = Keypair.generate();
  svm.airdrop(addr(payer.publicKey), 1_000_000_000_000n as Lamports);
  const lbPair = new PublicKey(snap.lbPair);
  const lb = svm.getAccount(addr(lbPair));
  if (!lb.exists) throw new Error("snapshot has no LbPair");
  const d = Buffer.from(lb.data);
  const key = (o: number) => new PublicKey(d.subarray(o, o + 32));
  const mintX = key(88), mintY = key(120);
  const owner = (pk: PublicKey) => {
    const a = svm.getAccount(addr(pk));
    if (!a.exists) throw new Error(`snapshot misses ${pk.toBase58()}`);
    return new PublicKey(a.programAddress);
  };
  const [ext] = deriveBinArrayBitmapExtension(lbPair, METEORA);
  const w = finishWorld(svm, payer, {
    mintX, mintY, tpX: owner(mintX), tpY: owner(mintY), lbPair, reserveX: key(152), reserveY: key(184),
    oracle: deriveOracle(lbPair, METEORA)[0], bitmap: svm.getAccount(addr(ext)).exists ? ext : METEORA, binStep: d.readUInt16LE(80),
  });
  return { ...w, snapshot: snap };
}

/** A real swap through Meteora (moves the active bin). `xForY`: sell X for Y (price down). */
export function swap(w: RealWorld, trader: Keypair, amountIn: bigint, xForY: boolean, binArrays: PublicKey[]): Res {
  const inMint = xForY ? w.mintX : w.mintY;
  const outMint = xForY ? w.mintY : w.mintX;
  const ataIn = w.mintTo(inMint, trader.publicKey, amountIn);
  const ataOut = w.mintTo(outMint, trader.publicKey, 0n);
  // swap2 walks bin arrays in remaining-account order from the active bin's array in the swap direction.
  const act = binArrayIndex(w.activeId());
  const idx = (b: PublicKey) => {
    const acc = w.svm.getAccount(addr(b));
    return acc.exists ? Buffer.from(acc.data).readBigInt64LE(8) : 0n;
  };
  binArrays = binArrays
    .filter((b) => w.svm.getAccount(addr(b)).exists && (xForY ? idx(b) <= BigInt(act) : idx(b) >= BigInt(act)))
    .sort((a, b) => (xForY ? Number(idx(b) - idx(a)) : Number(idx(a) - idx(b))));
  return send(
    w.svm,
    [
      meteoraIx(
        "swap2",
        { amount_in: new BN(amountIn.toString()), min_amount_out: new BN(0), remaining_accounts_info: { slices: [] } },
        [
          [w.lbPair, true, false],
          [w.bitmap, !w.bitmap.equals(METEORA), false],
          [w.reserveX, true, false],
          [w.reserveY, true, false],
          [ataIn, true, false],
          [ataOut, true, false],
          [w.mintX, false, false],
          [w.mintY, false, false],
          [w.oracle, true, false],
          [METEORA, false, false],
          [trader.publicKey, false, true],
          [w.tpX, false, false],
          [w.tpY, false, false],
          [MEMO, false, false],
          [EVENT_AUTHORITY, false, false],
          [METEORA, false, false],
        ],
        binArrays,
      ),
    ],
    trader,
  );
}

/** A third-party LP position (keypair position, owner = `owner`): depth for swaps and a fee source. */
export function addLp(
  w: RealWorld,
  owner: Keypair,
  lower: number,
  width: number,
  amountX: bigint,
  amountY: bigint,
  strategyType: number,
  minBin: number,
  maxBin: number,
  binsOverride?: PublicKey[],
): PublicKey {
  const pos = Keypair.generate();
  const bins = binsOverride ?? w.ensureBinArrays(lower, lower + width - 1);
  w.ensureBinArrays(lower, lower + width - 1);
  const ataX = w.mintTo(w.mintX, owner.publicKey, amountX);
  const ataY = w.mintTo(w.mintY, owner.publicKey, amountY);
  ok(
    send(
      w.svm,
      [
        meteoraIx("initialize_position", { lower_bin_id: lower, width }, [
          [owner.publicKey, true, true],
          [pos.publicKey, true, true],
          [w.lbPair, false, false],
          [owner.publicKey, false, true],
          [SystemProgram.programId, false, false],
          [RENT, false, false],
          [EVENT_AUTHORITY, false, false],
          [METEORA, false, false],
        ]),
        meteoraIx(
          "add_liquidity_by_strategy2",
          {
            liquidity_parameter: {
              amount_x: new BN(amountX.toString()),
              amount_y: new BN(amountY.toString()),
              active_id: w.activeId(),
              max_active_bin_slippage: 100,
              strategy_parameters: { min_bin_id: minBin, max_bin_id: maxBin, strategy_type: { [["SpotOneSide", "CurveOneSide", "BidAskOneSide", "SpotBalanced", "CurveBalanced", "BidAskBalanced", "SpotImBalanced", "CurveImBalanced", "BidAskImBalanced"][strategyType]!]: {} }, parameteres: new Array(64).fill(0) },
            },
            remaining_accounts_info: { slices: [] },
          },
          [
            [pos.publicKey, true, false],
            [w.lbPair, true, false],
            [w.bitmap, !w.bitmap.equals(METEORA), false],
            [ataX, true, false],
            [ataY, true, false],
            [w.reserveX, true, false],
            [w.reserveY, true, false],
            [w.mintX, false, false],
            [w.mintY, false, false],
            [owner.publicKey, false, true],
            [w.tpX, false, false],
            [w.tpY, false, false],
            [EVENT_AUTHORITY, false, false],
            [METEORA, false, false],
          ],
          bins,
        ),
      ],
      owner,
      [owner, pos],
    ),
    "third-party LP",
  );
  return pos.publicKey;
}
