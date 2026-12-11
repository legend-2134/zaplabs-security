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
import { E, POL_SO, cuOf, data, k, lamports, polPool, pushDown, pushUp, reverts } from "./meteora-real/pol";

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
