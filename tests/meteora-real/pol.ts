/** ZAPPOL01 pool helpers shared by the real-Meteora suites (synthetic pairs and mainnet clones). */
import { expect } from "bun:test";
import { existsSync } from "fs";
import { join } from "path";
import type { Lamports } from "@solana/kit";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { FailedTransactionMetadata } from "litesvm";
import { EVENT_AUTHORITY, MEMO, METEORA, RENT, ROOT, addr, logsOf, ok, send, swap, type RealWorld, type Res } from "./harness";

export const POL_SO = [join(ROOT, "tests/fixtures/zaplabs_pol.so"), join(ROOT, "program-pol/target/deploy/zaplabs_pol.so")].find((p) => existsSync(p))!;
export const k = (pubkey: PublicKey, isWritable: boolean, isSigner = false) => ({ pubkey, isSigner, isWritable });
export const E = { INVALID_BIN_ARRAY: 3020, INVALID_SYSTEM_ACCOUNT: 3024, INVALID_ROLL_ACCOUNT: 3025, ACTIVE_OUTSIDE_TARGET: 3017 } as const;

export function reverts(res: Res, label: string, code?: number) {
  if (!(res instanceof FailedTransactionMetadata)) throw new Error(`${label} unexpectedly SUCCEEDED:\n${res.logs().join("\n")}`);
  if (code !== undefined) expect(`${res.toString()} ${res.meta().logs().join(" ")}`).toContain(`custom program error: 0x${code.toString(16)}`);
}
export const lamports = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  return a.exists ? BigInt(a.lamports) : 0n;
};
export const data = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  if (!a.exists) throw new Error(`missing ${pk.toBase58()}`);
  return Buffer.from(a.data);
};
export const cuOf = (res: Res) => Number(logsOf(res).filter((l) => / consumed /.test(l)).pop()!.split(" consumed ")[1]!.split(" ")[0]);

/** A ZAPPOL01 pool on a real Meteora pair: genesis + helpers for every instruction. */
export function polPool(w: RealWorld, polId: PublicKey, fundX: bigint, fundY: bigint, hw = 5) {
  const genesis = Keypair.generate();
  const [pool] = PublicKey.findProgramAddressSync([Buffer.from("zappol"), w.lbPair.toBuffer(), genesis.publicKey.toBuffer()], polId);
  const [vault] = PublicKey.findProgramAddressSync([Buffer.from("zappol_rent"), pool.toBuffer()], polId);
  // The pool's ATAs under each mint's own token program (SPL Token or Token-2022), funded before genesis.
  const ataX = w.mintTo(w.mintX, pool, fundX);
  const ataY = w.mintTo(w.mintY, pool, fundY);

  const state = () => {
    const d = data(w, pool);
    return {
      position: new PublicKey(d.subarray(40, 72)),
      q: d.readBigInt64LE(224),
      e: Number(d.readBigInt64LE(224) >> 16n),
      obs: d.readUInt32LE(240),
      center: d.readInt32LE(244),
      rebalances: d.readBigUInt64LE(264),
      genesis: new PublicKey(d.subarray(280, 312)),
      epoch: d.readUInt32LE(312),
    };
  };
  const envelope = (pos: PublicKey) => {
    const d = data(w, pos);
    return [d.readInt32LE(7912), d.readInt32LE(7916)] as const;
  };
  const common = (position: PublicKey) => [
    k(pool, true), k(w.lbPair, true), k(position, true), k(w.bitmap, !w.bitmap.equals(METEORA)), k(w.mintX, false), k(w.mintY, false),
    k(ataX, true), k(ataY, true), k(w.reserveX, true), k(w.reserveY, true), k(w.tpX, false), k(w.tpY, false),
    k(MEMO, false), k(EVENT_AUTHORITY, false), k(METEORA, false),
  ];
  const baseFor = (epoch: number) => {
    const ep = Buffer.alloc(4);
    ep.writeUInt32LE(epoch);
    return PublicKey.findProgramAddressSync([Buffer.from("zappol_base"), pool.toBuffer(), ep], polId)[0];
  };
  const positionPda = (base: PublicKey, lower: number) => {
    const lo = Buffer.alloc(4);
    lo.writeInt32LE(lower);
    const wd = Buffer.alloc(4);
    wd.writeInt32LE(69);
    return PublicKey.findProgramAddressSync([Buffer.from("position"), w.lbPair.toBuffer(), base.toBuffer(), lo, wd], METEORA)[0];
  };
  /** The roll block a cranker computes from public state: next epoch's base, and the PDA at e - 34. */
  const rollPlan = () => {
    const st = state();
    const base = baseFor(st.epoch + 1);
    const lower = st.e - 34;
    return { base, lower, newPosition: positionPda(base, lower) };
  };

  // Genesis (Ix 0): hw, drift 2, cooldown 60 s, min_obs 5 slots, max_step 20, alpha 5000, ratchet 0, SpotImBalanced.
  const init = () => {
    const bins = w.ensureBinArrays(w.activeId() - 34, w.activeId() + 34);
    const d = Buffer.alloc(18);
    d.writeUInt8(0, 0); d.writeUInt8(hw, 1); d.writeUInt16LE(2, 2); d.writeUInt32LE(60, 4); d.writeUInt32LE(5, 8);
    d.writeUInt8(20, 12); d.writeUInt16LE(5000, 13); d.writeUInt8(0, 15); d.writeUInt8(6, 16); d.writeUInt8(0, 17);
    return send(w.svm, [new TransactionInstruction({
      programId: polId,
      keys: [k(w.payer.publicKey, true, true), k(genesis.publicKey, true, true), k(SystemProgram.programId, false), k(RENT, false), ...common(genesis.publicKey), ...bins.map((b) => k(b, true))],
      data: d,
    })], w.payer, [w.payer, genesis]);
  };
  const caller = Keypair.generate();
  w.svm.airdrop(addr(caller.publicKey), 1_000_000_000n as Lamports);
  const observe = () => {
    w.warp(5n, 2n);
    return send(w.svm, [new TransactionInstruction({ programId: polId, keys: [k(pool, true), k(w.lbPair, false)], data: Buffer.from([1]) })], caller);
  };
  /** Bin arrays for a reprice: the current position's and the target's (deduplicated, <= 4). */
  const repriceBins = () => {
    const st = state();
    const [lo, hi] = envelope(st.position);
    const set = new Map<string, PublicKey>();
    for (const b of [...w.ensureBinArrays(lo, hi), ...w.ensureBinArrays(st.e - hw, st.e + hw)]) set.set(b.toBase58(), b);
    return [...set.values()];
  };
  type RollOverride = Partial<{ vault: PublicKey; base: PublicKey; newPosition: PublicKey; system: PublicKey; rent: PublicKey; bins: PublicKey[] }>;
  /** The Ix 2 instruction a cranker would sign now (no clock change). */
  const repriceIx = (o: RollOverride = {}) => {
    const plan = rollPlan();
    const st = state();
    return new TransactionInstruction({
      programId: polId,
      keys: [
        ...common(st.position),
        k(o.vault ?? vault, true), k(o.base ?? plan.base, false), k(o.newPosition ?? plan.newPosition, true),
        k(o.system ?? SystemProgram.programId, false), k(o.rent ?? RENT, false),
        ...(o.bins ?? repriceBins()).map((b) => k(b, true)),
      ],
      data: Buffer.from([2]),
    });
  };
  const reprice = (o: RollOverride = {}) => {
    w.warp(1n, 61n);
    return send(w.svm, [repriceIx(o)], caller);
  };
  const compound = () => {
    const st = state();
    const [lo, hi] = envelope(st.position);
    return send(w.svm, [new TransactionInstruction({
      programId: polId,
      keys: [...common(st.position), ...w.ensureBinArrays(lo, hi).map((b) => k(b, true))],
      data: Buffer.from([3]),
    })], caller);
  };
  /** Observe until the EWMA bin is within 1 of the live active bin (max 400 observations). */
  const converge = () => {
    for (let i = 0; i < 400 && Math.abs(state().e - w.activeId()) > 1; i++) ok(observe(), `observe ${i}`);
    expect(Math.abs(state().e - w.activeId())).toBeLessThanOrEqual(1);
  };
  return { genesis: genesis.publicKey, pool, vault, ataX, ataY, caller, state, envelope, rollPlan, baseFor, positionPda, init, observe, repriceIx, reprice, compound, converge };
}

/** Sells X (price down) in chunks until the active bin is at or below `target`. */
export function pushDown(w: RealWorld, trader: Keypair, target: number, chunk: bigint, bins: PublicKey[]) {
  for (let i = 0; i < 200 && w.activeId() > target; i++) ok(swap(w, trader, chunk, true, bins), `sell X ${i}`);
}
export function pushUp(w: RealWorld, trader: Keypair, target: number, chunk: bigint, bins: PublicKey[]) {
  for (let i = 0; i < 200 && w.activeId() < target; i++) ok(swap(w, trader, chunk, false, bins), `buy X ${i}`);
}

