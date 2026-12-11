/**
 * ZAPPOL01 v1.1 against the REAL Meteora DLMM program (mainnet bytes of LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo,
 * slot 423977638, sha256 d296c677...c1f, fetched and pinned by scripts/fetch-meteora-dlmm.sh; skipped if absent).
 *
 * Everything Meteora-side is real: the pool is created with initialize_customizable_permissionless_lb_pair2,
 * third-party LPs add liquidity, and prices move only through real swap2 calls. ZAPPOL01 is the staged sBPFv3
 * binary. What this file proves that the mock suite cannot: the exact accounts, sysvars, event authority, bin
 * arrays and rounding of the real program are accepted, the v1 dust bug is gone, and v1.1 rolls the position
 * across bin arrays (negative bins included) and across more than 1,400 bins in one crank with no net lamports
 * for anyone.
 */
import { describe, expect, test } from "bun:test";
import { existsSync } from "fs";
import { join } from "path";
import type { Lamports } from "@solana/kit";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAssociatedTokenAccountIdempotentInstruction, createMintToInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import { FailedTransactionMetadata, TransactionMetadata } from "litesvm";
import {
  EVENT_AUTHORITY,
  HAVE_METEORA,
  MEMO,
  METEORA,
  RENT,
  ROOT,
  addLp,
  addr,
  binArrayIndex,
  logsOf,
  ok,
  realWorld,
  send,
  swap,
  type RealWorld,
  type Res,
} from "./meteora-real/harness";

const POL_SO = [join(ROOT, "tests/fixtures/zaplabs_pol.so"), join(ROOT, "program-pol/target/deploy/zaplabs_pol.so")].find((p) => existsSync(p))!;
const k = (pubkey: PublicKey, isWritable: boolean, isSigner = false) => ({ pubkey, isSigner, isWritable });
const E = { INVALID_BIN_ARRAY: 3020, INVALID_SYSTEM_ACCOUNT: 3024, INVALID_ROLL_ACCOUNT: 3025, ACTIVE_OUTSIDE_TARGET: 3017 } as const;

function reverts(res: Res, label: string, code?: number) {
  if (!(res instanceof FailedTransactionMetadata)) throw new Error(`${label} unexpectedly SUCCEEDED:\n${res.logs().join("\n")}`);
  if (code !== undefined) expect(`${res.toString()} ${res.meta().logs().join(" ")}`).toContain(`custom program error: 0x${code.toString(16)}`);
}
const lamports = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  return a.exists ? BigInt(a.lamports) : 0n;
};
const data = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  if (!a.exists) throw new Error(`missing ${pk.toBase58()}`);
  return Buffer.from(a.data);
};
const cuOf = (res: Res) => Number(logsOf(res).filter((l) => / consumed /.test(l)).pop()!.split(" consumed ")[1]!.split(" ")[0]);

/** A ZAPPOL01 pool on a real Meteora pair: genesis + helpers for every instruction. */
function polPool(w: RealWorld, polId: PublicKey, fundX: bigint, fundY: bigint, hw = 5) {
  const genesis = Keypair.generate();
  const [pool] = PublicKey.findProgramAddressSync([Buffer.from("zappol"), w.lbPair.toBuffer(), genesis.publicKey.toBuffer()], polId);
  const [vault] = PublicKey.findProgramAddressSync([Buffer.from("zappol_rent"), pool.toBuffer()], polId);
  const ataX = getAssociatedTokenAddressSync(w.mintX, pool, true);
  const ataY = getAssociatedTokenAddressSync(w.mintY, pool, true);
  ok(send(w.svm, [
    createAssociatedTokenAccountIdempotentInstruction(w.payer.publicKey, ataX, pool, w.mintX),
    createAssociatedTokenAccountIdempotentInstruction(w.payer.publicKey, ataY, pool, w.mintY),
    createMintToInstruction(w.mintX, ataX, w.payer.publicKey, fundX),
    createMintToInstruction(w.mintY, ataY, w.payer.publicKey, fundY),
  ], w.payer), "fund pool ATAs");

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
    k(pool, true), k(w.lbPair, true), k(position, true), k(METEORA, false), k(w.mintX, false), k(w.mintY, false),
    k(ataX, true), k(ataY, true), k(w.reserveX, true), k(w.reserveY, true), k(TOKEN_PROGRAM_ID, false), k(TOKEN_PROGRAM_ID, false),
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
  const reprice = (o: RollOverride = {}) => {
    w.warp(1n, 61n);
    const plan = rollPlan();
    const st = state();
    return send(w.svm, [new TransactionInstruction({
      programId: polId,
      keys: [
        ...common(st.position),
        k(o.vault ?? vault, true), k(o.base ?? plan.base, false), k(o.newPosition ?? plan.newPosition, true),
        k(o.system ?? SystemProgram.programId, false), k(o.rent ?? RENT, false),
        ...(o.bins ?? repriceBins()).map((b) => k(b, true)),
      ],
      data: Buffer.from([2]),
    })], caller);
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
  return { genesis: genesis.publicKey, pool, vault, ataX, ataY, caller, state, envelope, rollPlan, baseFor, positionPda, init, observe, reprice, compound, converge };
}

/** Sells X (price down) in chunks until the active bin is at or below `target`. */
function pushDown(w: RealWorld, trader: Keypair, target: number, chunk: bigint, bins: PublicKey[]) {
  for (let i = 0; i < 200 && w.activeId() > target; i++) ok(swap(w, trader, chunk, true, bins), `sell X ${i}`);
}
function pushUp(w: RealWorld, trader: Keypair, target: number, chunk: bigint, bins: PublicKey[]) {
  for (let i = 0; i < 200 && w.activeId() < target; i++) ok(swap(w, trader, chunk, false, bins), `buy X ${i}`);
}

describe.skipIf(!HAVE_METEORA)("ZAPPOL01 v1.1 on the real Meteora DLMM binary", () => {
  test("genesis, in-position reprice with rounding dust (v1 reverted STRANDED here), compound", () => {
    const polId = Keypair.generate().publicKey;
    const w = realWorld(polId, POL_SO, { active: 100 });
    const lp = Keypair.generate();
    w.svm.airdrop(addr(lp.publicKey), 10_000_000_000n as Lamports);
    addLp(w, lp, 66, 69, 5_000_000_000n, 5_000_000_000n, 3, 66, 134);
    const p = polPool(w, polId, 1_000_000n, 2_000_000n);
    const g = ok(p.init(), "Ix 0");
    expect(p.envelope(p.genesis)).toEqual([66, 134]);
    expect(p.state().epoch).toBe(0);
    expect(p.state().genesis.equals(p.genesis)).toBe(true);
    // Real Meteora rounding: 2 base units of each token stay in the ATAs (the mock left none).
    const idleX = w.bal(p.ataX);
    const idleY = w.bal(p.ataY);
    expect(idleX).toBeLessThanOrEqual(256n);
    expect(idleY).toBeLessThanOrEqual(256n);
    console.log(`  Ix0 CU ${cuOf(g)}; idle after genesis X ${idleX} Y ${idleY}`);

    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 10_000_000_000n as Lamports);
    const bins = w.binArraysFor(66, 134);
    pushUp(w, trader, 116, 600_000_000n, bins);
    p.converge();
    const before = p.state();
    const r = ok(p.reprice(), "Ix 2 in-position");
    const after = p.state();
    expect(after.position.equals(before.position)).toBe(true); // no roll: [e-5, e+5] fits [66, 134]
    expect(after.epoch).toBe(0);
    expect(after.center).toBe(before.e);
    expect(after.rebalances).toBe(1n);
    expect(w.bal(p.ataX)).toBeLessThanOrEqual(256n);
    expect(w.bal(p.ataY)).toBeLessThanOrEqual(256n);
    console.log(`  Ix2 (no roll) CU ${cuOf(r)}; active ${w.activeId()} ewma ${after.e}`);

    for (let i = 0; i < 4; i++) ok(swap(w, trader, 50_000_000n, i % 2 === 0, bins), `fee swap ${i}`);
    const c = ok(p.compound(), "Ix 3");
    console.log(`  Ix3 CU ${cuOf(c)}; idle after compound X ${w.bal(p.ataX)} Y ${w.bal(p.ataY)}`);
    expect(w.bal(p.ataX)).toBeLessThanOrEqual(256n);
    expect(w.bal(p.ataY)).toBeLessThanOrEqual(256n);
  });

  test("rolls down across bin arrays -1 .. -5 (negative bins), epoch PDAs, rent recycled 1:1", () => {
    const polId = Keypair.generate().publicKey;
    const w = realWorld(polId, POL_SO, { active: -20 });
    const lp = Keypair.generate();
    w.svm.airdrop(addr(lp.publicKey), 50_000_000_000n as Lamports);
    // Third-party depth from -360 to +14 in 69-bin positions.
    for (let lo = -365; lo <= -54; lo += 69) addLp(w, lp, lo, 69, 0n, 1_000_000_000n, 3, lo, lo + 68);
    addLp(w, lp, -54, 69, 1_000_000_000n, 1_000_000_000n, 3, -54, 14);
    const p = polPool(w, polId, 3_000_000n, 3_000_000n);
    ok(p.init(), "Ix 0");
    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 50_000_000_000n as Lamports);
    const allBins = w.binArraysFor(-365, 14);

    const seen: { epoch: number; lo: number; hi: number; arrays: number[] }[] = [];
    let crankerFees = 0n;
    for (const target of [-80, -150, -220, -300]) {
      pushDown(w, trader, target, 400_000_000n, allBins);
      p.converge();
      const before = p.state();
      const plan = p.rollPlan();
      const oldRent = lamports(w, before.position);
      const crankerBefore = lamports(w, p.caller.publicKey);
      const res = ok(p.reprice(), `roll to ${target}`);
      crankerFees += crankerBefore - lamports(w, p.caller.publicKey);
      const after = p.state();
      // A new position at the epoch PDA, the old one closed, rent moved 1:1, the vault empty again.
      expect(after.epoch).toBe(before.epoch + 1);
      expect(after.position.equals(plan.newPosition)).toBe(true);
      expect(w.svm.getAccount(addr(before.position)).exists).toBe(false);
      expect(lamports(w, after.position)).toBe(oldRent);
      expect(lamports(w, p.vault)).toBe(0n);
      const [lo, hi] = p.envelope(after.position);
      expect([lo, hi]).toEqual([before.e - 34, before.e + 34]);
      expect(lo).toBeLessThanOrEqual(w.activeId());
      expect(hi).toBeGreaterThanOrEqual(w.activeId());
      expect(new PublicKey(data(w, after.position).subarray(40, 72)).equals(p.pool)).toBe(true); // owner = pool PDA
      expect(w.bal(p.ataX)).toBeLessThanOrEqual(256n);
      expect(w.bal(p.ataY)).toBeLessThanOrEqual(256n);
      seen.push({ epoch: after.epoch, lo, hi, arrays: [binArrayIndex(lo), binArrayIndex(hi)] });
      console.log(`  roll epoch ${after.epoch}: active ${w.activeId()} position [${lo}, ${hi}] arrays ${binArrayIndex(lo)}..${binArrayIndex(hi)} CU ${cuOf(res)}`);
    }
    // Every bin array from -1 down to -5 hosted the position at some point; all bins negative at the end.
    const arrays = new Set(seen.flatMap((s) => s.arrays));
    for (const a of [-1, -2, -3, -4, -5]) expect(arrays.has(a)).toBe(true);
    expect(seen.at(-1)!.hi).toBeLessThan(0);
    // Net lamports for the cranker: transaction fees only (4 rolls -> 4 signatures).
    expect(crankerFees).toBe(4n * 5000n);
    // The pool's tokens are all deployed in the last position (only dust idle).
    expect(lamports(w, p.state().position)).toBe(w.svm.minimumBalanceForRentExemption(8120n));
    console.log(`  4 rolls, cranker paid ${crankerFees} lamports (fees only); every position holds exactly the 8,120-byte rent`);
  });

  test("one crank rolls more than 1,400 bins (no expansion ceiling)", () => {
    const polId = Keypair.generate().publicKey;
    const w = realWorld(polId, POL_SO, { active: -20 });
    const lp = Keypair.generate();
    w.svm.airdrop(addr(lp.publicKey), 50_000_000_000n as Lamports);
    addLp(w, lp, -54, 69, 0n, 200_000_000n, 3, -54, -21);
    // The only other liquidity is ~1,700 bins away.
    addLp(w, lp, -1790, 69, 0n, 5_000_000_000n, 3, -1790, -1722);
    const p = polPool(w, polId, 2_000_000n, 2_000_000n);
    ok(p.init(), "Ix 0");
    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 50_000_000_000n as Lamports);
    pushDown(w, trader, -1722, 2_000_000_000n, [...w.binArraysFor(-54, 14), ...w.binArraysFor(-1790, -1722)]);
    expect(w.activeId()).toBeLessThan(-1700);
    p.converge();
    const before = p.state();
    const [oldLo] = p.envelope(before.position);
    const res = ok(p.reprice(), "far roll");
    const after = p.state();
    const [lo, hi] = p.envelope(after.position);
    expect(oldLo - lo).toBeGreaterThan(1400);
    expect(hi - lo).toBe(68);
    expect(after.epoch).toBe(1);
    expect(lamports(w, p.vault)).toBe(0n);
    console.log(`  rolled ${oldLo - lo} bins in one crank: [${oldLo}..] -> [${lo}, ${hi}], CU ${cuOf(res)}`);
  });

  test("roll accounts are pinned; pre-funding the next position or the vault cannot block a roll", () => {
    const polId = Keypair.generate().publicKey;
    const w = realWorld(polId, POL_SO, { active: 0 });
    const lp = Keypair.generate();
    w.svm.airdrop(addr(lp.publicKey), 50_000_000_000n as Lamports);
    addLp(w, lp, -34, 69, 1_000_000_000n, 1_000_000_000n, 3, -34, 34);
    addLp(w, lp, 35, 69, 3_000_000_000n, 0n, 3, 35, 103);
    const p = polPool(w, polId, 1_000_000n, 1_000_000n);
    ok(p.init(), "Ix 0");
    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 50_000_000_000n as Lamports);
    pushUp(w, trader, 60, 500_000_000n, [...w.binArraysFor(-34, 103)]);
    p.converge();
    const plan = p.rollPlan();
    const st = p.state();
    const other = Keypair.generate().publicKey;

    reverts(p.reprice({ vault: other }), "wrong rent vault", E.INVALID_ROLL_ACCOUNT);
    reverts(p.reprice({ base: p.baseFor(st.epoch + 2) }), "base of a later epoch", E.INVALID_ROLL_ACCOUNT);
    reverts(p.reprice({ base: p.baseFor(st.epoch) }), "base of the current epoch", E.INVALID_ROLL_ACCOUNT);
    reverts(p.reprice({ newPosition: st.position }), "new position = current", E.INVALID_ROLL_ACCOUNT);
    reverts(p.reprice({ system: other }), "fake system program", E.INVALID_SYSTEM_ACCOUNT);
    reverts(p.reprice({ rent: other }), "fake rent sysvar", E.INVALID_SYSTEM_ACCOUNT);
    // A position address Meteora would not derive for (lb_pair, base, e - 34, 69): Meteora refuses it.
    reverts(p.reprice({ newPosition: p.positionPda(plan.base, plan.lower + 1) }), "new position at a different lower bin");
    // Bin array of another LbPair.
    const foreign = Keypair.generate().publicKey;
    const fd = Buffer.alloc(10136);
    Buffer.from([92, 142, 92, 220, 5, 148, 70, 181]).copy(fd, 0);
    Keypair.generate().publicKey.toBuffer().copy(fd, 24); // a different LbPair
    w.svm.setAccount({ address: addr(foreign), lamports: 1_000_000_000n as Lamports, data: new Uint8Array(fd), programAddress: addr(METEORA), executable: false, space: 10136n });
    reverts(p.reprice({ bins: [foreign] }), "foreign bin array", E.INVALID_BIN_ARRAY);
    expect(p.state().epoch).toBe(st.epoch);

    // Griefing: pre-fund the predicted new position and donate to the vault. The roll still goes through;
    // the shortfall comes from the old position's rent, and only the donation stays in the vault.
    const attacker = Keypair.generate();
    w.svm.airdrop(addr(attacker.publicKey), 1_000_000_000n as Lamports);
    ok(send(w.svm, [
      SystemProgram.transfer({ fromPubkey: attacker.publicKey, toPubkey: plan.newPosition, lamports: 1_000_000 }),
      SystemProgram.transfer({ fromPubkey: attacker.publicKey, toPubkey: p.vault, lamports: 2_000_000 }),
    ], attacker), "grief pre-fund");
    const oldRent = lamports(w, st.position);
    ok(p.reprice(), "roll after griefing");
    const after = p.state();
    expect(after.position.equals(plan.newPosition)).toBe(true);
    expect(lamports(w, after.position)).toBe(oldRent);
    expect(lamports(w, p.vault)).toBe(2_000_000n + 1_000_000n);
  });
});
