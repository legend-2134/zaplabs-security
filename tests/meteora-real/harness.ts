/**
 * Real Meteora DLMM (mainnet bytes, pinned by scripts/fetch-meteora-dlmm.sh) in LiteSVM.
 *
 * Instructions are encoded from the IDL shipped in @meteora-ag/dlmm (0.12.0) and accounts are derived with the
 * SDK's own PDA helpers, so nothing about Meteora's account model is hand-written here. Prices move only by real
 * swaps through the real program.
 */
import { existsSync } from "fs";
import { join, resolve } from "path";
import { BorshCoder, type Idl } from "@coral-xyz/anchor";
import BN from "bn.js";
import { IDL, deriveBinArray, deriveCustomizablePermissionlessLbPair, deriveEventAuthority, deriveOracle, deriveReserve } from "@meteora-ag/dlmm";
import { Clock, FailedTransactionMetadata, LiteSVM, TransactionMetadata } from "litesvm";
import type { Address, Lamports } from "@solana/kit";
import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import {
  MINT_SIZE,
  TOKEN_PROGRAM_ID,
  createAssociatedTokenAccountIdempotentInstruction,
  createInitializeMintInstruction,
  createMintToInstruction,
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
  mintTo: (mint: PublicKey, owner: PublicKey, amount: bigint) => PublicKey;
}

export function realWorld(polId: PublicKey, polSo: string, opts: { active?: number; binStep?: number } = {}): RealWorld {
  const active = opts.active ?? 0;
  const binStep = opts.binStep ?? 100;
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
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: kx.publicKey, lamports: mintRent, space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
        createInitializeMintInstruction(kx.publicKey, 6, payer.publicKey, null),
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: ky.publicKey, lamports: mintRent, space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
        createInitializeMintInstruction(ky.publicKey, 9, payer.publicKey, null),
      ],
      payer,
      [payer, kx, ky],
    ),
    "mints",
  );
  const mintX = kx.publicKey;
  const mintY = ky.publicKey;

  const mintTo = (mint: PublicKey, owner: PublicKey, amount: bigint) => {
    const ata = getAssociatedTokenAddressSync(mint, owner, true);
    ok(
      send(svm, [createAssociatedTokenAccountIdempotentInstruction(payer.publicKey, ata, owner, mint), ...(amount > 0n ? [createMintToInstruction(mint, ata, payer.publicKey, amount)] : [])], payer),
      "mintTo",
    );
    return ata;
  };
  const payerX = mintTo(mintX, payer.publicKey, 1n);
  const payerY = mintTo(mintY, payer.publicKey, 1n);

  const [lbPair] = deriveCustomizablePermissionlessLbPair(mintX, mintY, METEORA);
  const [reserveX] = deriveReserve(mintX, lbPair, METEORA);
  const [reserveY] = deriveReserve(mintY, lbPair, METEORA);
  const [oracle] = deriveOracle(lbPair, METEORA);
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
            [METEORA, false, false], // bin_array_bitmap_extension: None
            [mintX, false, false],
            [mintY, false, false],
            [reserveX, true, false],
            [reserveY, true, false],
            [oracle, true, false],
            [payerX, false, false],
            [payer.publicKey, true, true],
            [METEORA, false, false], // token_badge_x: None
            [METEORA, false, false], // token_badge_y: None
            [TOKEN_PROGRAM_ID, false, false],
            [TOKEN_PROGRAM_ID, false, false],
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

  const binArraysFor = (lo: number, hi: number) => {
    const out: PublicKey[] = [];
    for (let i = binArrayIndex(lo); i <= binArrayIndex(hi); i++) out.push(binArrayPda(lbPair, i));
    return out;
  };
  const ensureBinArrays = (lo: number, hi: number) => {
    for (let i = binArrayIndex(lo); i <= binArrayIndex(hi); i++) {
      const ba = binArrayPda(lbPair, i);
      if (svm.getAccount(addr(ba)).exists) continue;
      ok(
        send(svm, [meteoraIx("initialize_bin_array", { index: new BN(i) }, [[lbPair, false, false], [ba, true, false], [payer.publicKey, true, true], [SystemProgram.programId, false, false]])], payer),
        `initialize_bin_array ${i}`,
      );
    }
    return binArraysFor(lo, hi);
  };

  return {
    svm,
    payer,
    mintX,
    mintY,
    lbPair,
    reserveX,
    reserveY,
    oracle,
    binStep,
    ensureBinArrays,
    binArraysFor,
    activeId: () => {
      const a = svm.getAccount(addr(lbPair));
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
    mintTo,
  };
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
          [METEORA, false, false],
          [w.reserveX, true, false],
          [w.reserveY, true, false],
          [ataIn, true, false],
          [ataOut, true, false],
          [w.mintX, false, false],
          [w.mintY, false, false],
          [w.oracle, true, false],
          [METEORA, false, false],
          [trader.publicKey, false, true],
          [TOKEN_PROGRAM_ID, false, false],
          [TOKEN_PROGRAM_ID, false, false],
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
            [METEORA, false, false],
            [ataX, true, false],
            [ataY, true, false],
            [w.reserveX, true, false],
            [w.reserveY, true, false],
            [w.mintX, false, false],
            [w.mintY, false, false],
            [owner.publicKey, false, true],
            [TOKEN_PROGRAM_ID, false, false],
            [TOKEN_PROGRAM_ID, false, false],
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
