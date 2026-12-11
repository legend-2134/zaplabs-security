/**
 * @zaplabs/pro POL crank helper (packages/pro/src/pol.ts) against the real Meteora binary: the compute budget
 * is always sized from a simulation (min(1.4M, ceil(CU x 1.15)), fallback 950k; loaded-data limit from the
 * same simulation), and the instruction builders reproduce exactly what the ZAPPOL01 suites send.
 */
import { describe, expect, test } from "bun:test";
import { existsSync } from "fs";
import { join } from "path";
import type { Lamports } from "@solana/kit";
import { ComputeBudgetProgram, Keypair, PublicKey, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { TOKEN_2022_PROGRAM_ID } from "@solana/spl-token";
import { FailedTransactionMetadata } from "litesvm";
import {
  POL_CU_FALLBACK,
  POL_CU_MAX,
  PolCrankSimulationError,
  buildPolCrankTransaction,
  buildPolRepriceIx,
  loadPolCrankContext,
  polComputeBudget,
  setLoadedAccountsDataSizeLimitIx,
  type PolAccountReader,
  type PolSimulator,
} from "../packages/pro/src/pol";
import { HAVE_METEORA, ROOT, addLp, addr, clonedWorld, ok, realWorld, type RealWorld } from "./meteora-real/harness";
import { POL_SO, polPool, pushUp } from "./meteora-real/pol";

const kit = (tx: VersionedTransaction, signer: Keypair) =>
  ({ messageBytes: tx.message.serialize(), signatures: { [signer.publicKey.toBase58()]: tx.signatures[0]! } }) as never;

const reader = (w: RealWorld): PolAccountReader => async (keys) =>
  keys.map((k) => {
    const a = w.svm.getAccount(addr(k));
    return a.exists ? { owner: new PublicKey(a.programAddress), data: a.data } : null;
  });

/**
 * A LiteSVM stand-in for RPC simulateTransaction: CU from the simulation; `loadedAccountsDataSize` (which the
 * RPC reports and LiteSVM does not) found as the smallest SetLoadedAccountsDataSizeLimit that still lands.
 */
function litesvmSimulator(w: RealWorld, signer: Keypair): PolSimulator {
  return async (tx) => {
    tx.sign([signer]);
    const r = w.svm.simulateTransaction(kit(tx, signer));
    if (r instanceof FailedTransactionMetadata) return { err: r.err().toString(), unitsConsumed: null, loadedAccountsDataSize: null, logs: r.meta().logs() };
    const msg = TransactionMessage.decompile(tx.message);
    const lands = (bytes: number) => {
      const t = new VersionedTransaction(
        new TransactionMessage({ ...msg, instructions: [setLoadedAccountsDataSizeLimitIx(bytes), ...msg.instructions] }).compileToV0Message(),
      );
      t.sign([signer]);
      return !(w.svm.simulateTransaction(kit(t, signer)) instanceof FailedTransactionMetadata);
    };
    let [lo, hi] = [1, 64 * 1024 * 1024];
    while (hi - lo > 1) {
      const m = Math.floor((lo + hi) / 2);
      if (lands(m)) hi = m;
      else lo = m;
    }
    return { err: null, unitsConsumed: Number(r.meta().computeUnitsConsumed()), loadedAccountsDataSize: hi, logs: r.meta().logs() };
  };
}

const unavailable: PolSimulator = async () => {
  throw new Error("RPC down");
};

/** Lands `tx` (signed by `signer`) and returns the CU it used. */
function land(w: RealWorld, tx: VersionedTransaction, signer: Keypair, label: string) {
  tx.sign([signer]);
  const res = ok(w.svm.sendTransaction(kit(tx, signer)), label);
  w.svm.expireBlockhash();
  return Number(res.computeUnitsConsumed());
}

describe("polComputeBudget", () => {
  test("min(1.4M, ceil(sim x 1.15)); 950k fallback; loaded-data limit x 1.15 or omitted", () => {
    expect(polComputeBudget({ unitsConsumed: 814_395, loadedAccountsDataSize: 3_900_000 })).toEqual({ units: 936_555, loadedAccountsDataSize: 4_485_000, source: "simulated" });
    expect(polComputeBudget({ unitsConsumed: 100, loadedAccountsDataSize: null }).units).toBe(115);
    expect(polComputeBudget({ unitsConsumed: 101, loadedAccountsDataSize: null }).units).toBe(117); // 116.15 -> 117
    expect(polComputeBudget({ unitsConsumed: 1_300_000, loadedAccountsDataSize: 60 * 1024 * 1024 })).toEqual({
      units: POL_CU_MAX,
      loadedAccountsDataSize: 64 * 1024 * 1024,
      source: "simulated",
    });
    for (const sim of [null, { unitsConsumed: null, loadedAccountsDataSize: null }, { unitsConsumed: 0, loadedAccountsDataSize: 5 }]) {
      const b = polComputeBudget(sim);
      expect(b.units).toBe(POL_CU_FALLBACK);
      expect(b.source).toBe("fallback");
    }
    const ix = setLoadedAccountsDataSizeLimitIx(131_072);
    expect(ix.programId.equals(ComputeBudgetProgram.programId)).toBe(true);
    expect([...ix.data]).toEqual([4, 0x00, 0x00, 0x02, 0x00]);
    expect(() => setLoadedAccountsDataSizeLimitIx(0)).toThrow();
    expect(() => setLoadedAccountsDataSizeLimitIx(64 * 1024 * 1024 + 1)).toThrow();
  });
});

describe.skipIf(!HAVE_METEORA)("POL crank helper on the real Meteora binary", () => {
  test("worst-case roll (814k CU): simulated budget lands, 350k and 131,072-byte limits would not, fallback lands", async () => {
    const polId = Keypair.generate().publicKey;
    const w = realWorld(polId, POL_SO, { active: 40_000, binStep: 1, tpX: TOKEN_2022_PROGRAM_ID, bitmapExtension: true });
    const lp = Keypair.generate();
    w.svm.airdrop(addr(lp.publicKey), 50_000_000_000n as Lamports);
    addLp(w, lp, 39_932, 69, 1_000_000_000n, 1_000_000_000_000n, 3, 39_932, 40_000);
    for (let lo = 40_001; lo <= 40_300; lo += 69) addLp(w, lp, lo, 69, 1_000_000_000n, 0n, 3, lo, lo + 68);
    const p = polPool(w, polId, 2_000_000n, 100_000_000n, 34);
    ok(p.init(), "Ix 0");
    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 50_000_000_000n as Lamports);
    pushUp(w, trader, 40_180, 20_000_000_000n, w.binArraysFor(39_900, 40_400));
    p.converge();
    w.warp(1n, 61n);

    // The SDK builds the same instruction as the suites (bin arrays in ascending order).
    const ctx = await loadPolCrankContext(reader(w), polId, p.pool);
    const { ix, plan } = buildPolRepriceIx(ctx);
    const ref = p.repriceIx();
    expect(plan.roll).toBe(true);
    expect(ix.keys.slice(0, 20).map((k) => [k.pubkey.toBase58(), k.isWritable])).toEqual(ref.keys.slice(0, 20).map((k) => [k.pubkey.toBase58(), k.isWritable]));
    expect(new Set(ix.keys.slice(20).map((k) => k.pubkey.toBase58()))).toEqual(new Set(ref.keys.slice(20).map((k) => k.pubkey.toBase58())));
    expect(plan.binArrays.length).toBe(4);

    const base = { payer: p.caller.publicKey, instructions: [ix], recentBlockhash: w.svm.latestBlockhash(), priorityFeeMicroLamports: 50_000 };
    const sim = await buildPolCrankTransaction({ ...base, simulate: litesvmSimulator(w, p.caller) });
    const simCu = sim.simulation!.unitsConsumed!;
    expect(simCu).toBeGreaterThan(350_000);
    expect(sim.budget).toEqual({ units: Math.min(POL_CU_MAX, Math.ceil((simCu * 115) / 100)), loadedAccountsDataSize: Math.ceil((sim.simulation!.loadedAccountsDataSize! * 115) / 100), source: "simulated" });
    expect(sim.simulation!.loadedAccountsDataSize!).toBeGreaterThan(131_072); // a fixed 131,072 limit could never land

    // The fallback (no simulation) also fits the worst case; check it without landing, then land the simulated one.
    const fb = await buildPolCrankTransaction({ ...base, simulate: unavailable });
    expect(fb.budget).toEqual({ units: POL_CU_FALLBACK, loadedAccountsDataSize: null, source: "fallback" });
    fb.tx.sign([p.caller]);
    expect(w.svm.simulateTransaction(kit(fb.tx, p.caller))).not.toBeInstanceOf(FailedTransactionMetadata);

    const epoch = p.state().epoch;
    const used = land(w, sim.tx, p.caller, "simulated-budget roll");
    expect(p.state().epoch).toBe(epoch + 1);
    expect(used).toBeLessThanOrEqual(sim.budget.units);
    console.log(
      `  worst case: simulated ${simCu} CU -> limit ${sim.budget.units} (used ${used}); loaded ${sim.simulation!.loadedAccountsDataSize} B -> limit ${sim.budget.loadedAccountsDataSize}; v0 ${sim.tx.serialize().length} B`,
    );

    // A crank the program would reject (cooldown not over right after the roll) throws instead of being sent.
    const again = buildPolRepriceIx(await loadPolCrankContext(reader(w), polId, p.pool)).ix;
    await expect(buildPolCrankTransaction({ ...base, instructions: [again], recentBlockhash: w.svm.latestBlockhash(), simulate: litesvmSimulator(w, p.caller) })).rejects.toBeInstanceOf(
      PolCrankSimulationError,
    );
  });

  const clone = join(ROOT, "tests/fixtures/mainnet-pools/sol-usdc-bs4.json");
  test.skipIf(!existsSync(clone))("cloned mainnet SOL-USDC: SDK-built roll with simulated budget lands", async () => {
    const polId = Keypair.generate().publicKey;
    const w = clonedWorld(polId, POL_SO, clone);
    const p = polPool(w, polId, 1_000_000_000n, 150_000_000n, 5);
    ok(p.init(), "Ix 0");
    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 10_000_000_000n as Lamports);
    pushUp(w, trader, w.activeId() + 80, 200_000_000_000n, w.binArraysFor(w.activeId() - 300, w.activeId() + 300));
    p.converge();
    w.warp(1n, 61n);
    const { ix, plan } = buildPolRepriceIx(await loadPolCrankContext(reader(w), polId, p.pool));
    expect(plan.roll).toBe(true);
    const built = await buildPolCrankTransaction({
      payer: p.caller.publicKey,
      instructions: [ix],
      recentBlockhash: w.svm.latestBlockhash(),
      priorityFeeMicroLamports: 50_000,
      simulate: litesvmSimulator(w, p.caller),
    });
    const epoch = p.state().epoch;
    const used = land(w, built.tx, p.caller, "clone roll");
    expect(p.state().epoch).toBe(epoch + 1);
    expect(p.state().position.equals(plan.newPosition)).toBe(true);
    console.log(
      `  SOL-USDC clone: simulated ${built.simulation!.unitsConsumed} CU -> limit ${built.budget.units} (used ${used}); loaded ${built.simulation!.loadedAccountsDataSize} B -> limit ${built.budget.loadedAccountsDataSize}`,
    );
  });
});
