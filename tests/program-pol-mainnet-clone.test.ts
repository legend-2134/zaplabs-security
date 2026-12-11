/**
 * ZAPPOL01 pre-mainnet invariants on the real Meteora DLMM binary (pinned, see scripts/fetch-meteora-dlmm.sh):
 *
 * 1. Wire size and compute of the heaviest CrankReprice: a roll (claim_fee2, remove_liquidity_by_range2,
 *    close_position2, initialize_position_pda, add_liquidity_by_strategy2) on a Token-2022 pair whose bins sit
 *    outside the internal bitmap (real BinArrayBitmapExtension), touching 4 distinct bin arrays, signed as a
 *    real VersionedTransaction with ComputeBudget (350,000 CU limit + priority fee), both legacy (no ALT) and
 *    v0 with a static address lookup table. Measured against the 1,232-byte packet limit.
 * 2. Replay on cloned mainnet pools (tests/fixtures/mainnet-pools, written by scripts/dump-mainnet-pool.ts at one
 *    slot): one SPL pair and one Token-2022 pair, each run through genesis, real swaps, multi-slot EWMA
 *    observations, a 70+ bin rolling reprice and a fee compound.
 */
import { describe, expect, test } from "bun:test";
import { existsSync } from "fs";
import { join } from "path";
import type { Address, Lamports } from "@solana/kit";
import {
  AddressLookupTableAccount,
  AddressLookupTableProgram,
  ComputeBudgetProgram,
  Keypair,
  PublicKey,
  TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
} from "@solana/web3.js";
import { TOKEN_2022_PROGRAM_ID } from "@solana/spl-token";
import { FailedTransactionMetadata, SimulatedTransactionInfo, TransactionMetadata } from "litesvm";
import { HAVE_METEORA, METEORA, ROOT, addLp, addr, binArrayIndex, clonedWorld, logsOf, meteoraEvents, ok, realWorld, swap, type RealWorld } from "./meteora-real/harness";
import { POL_SO, cuOf, lamports, polPool, pushUp } from "./meteora-real/pol";

const PACKET_DATA_SIZE = 1232;
const CU_LIMIT = 350_000;
const PRIORITY_MICRO_LAMPORTS = 50_000;
const ROLL_ACCS = 5;
const COMMON = 15;
const FIXTURES = join(ROOT, "tests/fixtures/mainnet-pools");

type Pool = ReturnType<typeof polPool>;

/** A lookup-table account holding `addresses`, active from slot 0 (what create + extend + one slot gives). */
function putLookupTable(w: RealWorld, addresses: PublicKey[]): AddressLookupTableAccount {
  const key = Keypair.generate().publicKey;
  const data = Buffer.alloc(56 + 32 * addresses.length);
  data.writeUInt32LE(1, 0); // ProgramState::LookupTable
  data.writeBigUInt64LE(0xffff_ffff_ffff_ffffn, 4); // deactivation_slot: never
  data.writeBigUInt64LE(0n, 12); // last_extended_slot
  data.writeUInt8(0, 20); // last_extended_slot_start_index
  data.writeUInt8(0, 21); // authority: None (frozen)
  addresses.forEach((a, i) => a.toBuffer().copy(data, 56 + 32 * i));
  w.svm.setAccount({
    address: addr(key),
    lamports: w.svm.minimumBalanceForRentExemption(BigInt(data.length)) as Lamports,
    data: new Uint8Array(data),
    programAddress: addr(AddressLookupTableProgram.programId),
    executable: false,
    space: BigInt(data.length),
  } as never);
  return new AddressLookupTableAccount({ key, state: { deactivationSlot: 0xffff_ffff_ffff_ffffn, lastExtendedSlot: 0, lastExtendedSlotStartIndex: 0, addresses } });
}

interface Wire {
  /** Whether the transaction lands with the 350,000 CU limit (both encodings simulated). */
  fits350k: boolean;
  /** Exact CU the whole transaction needs (from a simulation at the 1.4M maximum); it is then landed with exactly this limit. */
  cuNeeded: number;
  legacyBytes: number;
  v0Bytes: number;
  altAddresses: number;
  staticKeysV0: number;
  binArrays: number;
  cuTx: number;
  cuProgram: number;
  res: TransactionMetadata;
}

/**
 * Signs `ix` the way a cranker would (ComputeBudget limit + price, then Ix 2), as a legacy and a v0+ALT
 * VersionedTransaction; checks both fit a packet and both simulate within the limit, then lands the v0 one.
 * The ALT is static per pool: everything but the signer, the invoked programs and the three per-epoch accounts
 * (current position, next base, next position).
 */
function wireAndSend(w: RealWorld, p: Pool, ix: TransactionInstruction, label: string): Wire {
  const keys = ix.keys.map((m) => m.pubkey);
  const perEpoch = new Set([keys[2]!, keys[COMMON + 1]!, keys[COMMON + 2]!].map((k) => k.toBase58()));
  const altAddresses = [...new Map(keys.filter((k) => !perEpoch.has(k.toBase58())).map((k) => [k.toBase58(), k])).values()];
  const alt = putLookupTable(w, altAddresses);
  const kit = (tx: VersionedTransaction) =>
    ({ messageBytes: tx.message.serialize(), signatures: { [p.caller.publicKey.toBase58()]: tx.signatures[0]! } }) as never;
  const build = (units: number) => {
    const instructions = [
      ComputeBudgetProgram.setComputeUnitLimit({ units }),
      ComputeBudgetProgram.setComputeUnitPrice({ microLamports: PRIORITY_MICRO_LAMPORTS }),
      ix,
    ];
    const msg = new TransactionMessage({ payerKey: p.caller.publicKey, recentBlockhash: w.svm.latestBlockhash(), instructions });
    const legacy = new VersionedTransaction(msg.compileToLegacyMessage());
    const v0Msg = msg.compileToV0Message([alt]);
    const v0 = new VersionedTransaction(v0Msg);
    legacy.sign([p.caller]);
    v0.sign([p.caller]);
    return { legacy, v0, v0Msg };
  };
  const at350 = build(CU_LIMIT);
  const fits350k = [at350.legacy, at350.v0].every((tx) => !(w.svm.simulateTransaction(kit(tx)) instanceof FailedTransactionMetadata));
  const atMax = build(1_400_000);
  const sims = [atMax.legacy, atMax.v0].map((tx) => w.svm.simulateTransaction(kit(tx)));
  for (const sim of sims) {
    if (sim instanceof FailedTransactionMetadata) throw new Error(`${label} simulation FAILED at 1.4M CU:\n${sim.meta().logs().join("\n")}`);
  }
  const cuNeeded = Number((sims[1] as SimulatedTransactionInfo).meta().computeUnitsConsumed());
  expect(Number((sims[0] as SimulatedTransactionInfo).meta().computeUnitsConsumed())).toBe(cuNeeded); // ALT changes nothing on-chain
  // Land the v0 transaction with exactly the CU it needs; one unit less must fail.
  const exact = build(cuNeeded);
  expect(w.svm.simulateTransaction(kit(build(cuNeeded - 1).v0))).toBeInstanceOf(FailedTransactionMetadata);
  const res = ok(w.svm.sendTransaction(kit(exact.v0)), `${label} (v0 + ALT)`);
  w.svm.expireBlockhash();
  return {
    fits350k,
    cuNeeded,
    legacyBytes: exact.legacy.serialize().length,
    v0Bytes: exact.v0.serialize().length,
    altAddresses: altAddresses.length,
    staticKeysV0: exact.v0Msg.staticAccountKeys.length,
    binArrays: keys.length - COMMON - ROLL_ACCS,
    cuTx: Number(res.computeUnitsConsumed()),
    cuProgram: cuOf(res),
    res,
  };
}

/** CU of each instruction ZAPPOL01 invoked directly (depth 3: ComputeBudget/ZAPPOL01 are depth 1), from the log stack. */
function cpiCosts(res: TransactionMetadata): string {
  const stack: { name: string }[] = [];
  const out: string[] = [];
  for (const l of logsOf(res)) {
    const inv = /^Program (\w+) invoke \[(\d+)\]$/.exec(l);
    if (inv) {
      stack.length = Number(inv[2]) - 1; // builtins (ComputeBudget) log no "consumed" line
      stack.push({ name: inv[1]! === "LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo" ? "Meteora" : inv[1]!.slice(0, 8) });
      continue;
    }
    const ins = /^Program log: Instruction: (\w+)$/.exec(l);
    if (ins && stack.length && !stack.at(-1)!.name.includes(":")) stack.at(-1)!.name += `:${ins[1]}`;
    const used = /^Program \w+ consumed (\d+) of/.exec(l);
    if (used) {
      const depth = stack.length;
      const top = stack.pop()!;
      if (depth === 2) out.push(`${top.name.split(":").pop()} ${used[1]}`);
    }
  }
  return out.join(", ");
}

const cpis = (res: TransactionMetadata) =>
  logsOf(res)
    .filter((l) => l.startsWith("Program log: Instruction: "))
    .map((l) => l.slice("Program log: Instruction: ".length));

describe.skipIf(!HAVE_METEORA)("ZAPPOL01 pre-mainnet invariants (real Meteora binary)", () => {
  test("1. worst-case roll: Token-2022 + bitmap extension + 4 bin arrays fits one packet and 350k CU", () => {
    const polId = Keypair.generate().publicKey;
    // bin_step 1 at bin 40,000: bin array 571, outside the internal bitmap (-512..=511), so Meteora needs the
    // real BinArrayBitmapExtension PDA (passed writable). X is a Token-2022 mint, Y an SPL Token mint.
    const w = realWorld(polId, POL_SO, { active: 40_000, binStep: 1, tpX: TOKEN_2022_PROGRAM_ID, bitmapExtension: true });
    expect(w.bitmap.equals(METEORA)).toBe(false);
    expect(binArrayIndex(w.activeId())).toBeGreaterThan(511);
    const lp = Keypair.generate();
    w.svm.airdrop(addr(lp.publicKey), 50_000_000_000n as Lamports);
    addLp(w, lp, 39_932, 69, 1_000_000_000n, 1_000_000_000_000n, 3, 39_932, 40_000);
    for (let lo = 40_001; lo <= 40_300; lo += 69) addLp(w, lp, lo, 69, 1_000_000_000n, 0n, 3, lo, lo + 68);

    // hw 34 (the maximum): the new range spans two bin arrays as well as the old position.
    const p = polPool(w, polId, 2_000_000n, 100_000_000n, 34);
    ok(p.init(), "Ix 0");
    const [oldLo, oldHi] = p.envelope(p.state().position);
    const trader = Keypair.generate();
    w.svm.airdrop(addr(trader.publicKey), 50_000_000_000n as Lamports);
    pushUp(w, trader, 40_180, 20_000_000_000n, w.binArraysFor(39_900, 40_400));
    p.converge();
    w.warp(1n, 61n);
    const st = p.state();
    const ix = p.repriceIx();
    const arrays = ix.keys.slice(COMMON + ROLL_ACCS).map((m) => m.pubkey.toBase58());
    expect(new Set(arrays).size).toBe(4); // the maximum ZAPPOL01 accepts
    expect(ix.keys[10]!.pubkey.equals(TOKEN_2022_PROGRAM_ID)).toBe(true);

    const wire = wireAndSend(w, p, ix, "worst-case roll");
    const after = p.state();
    expect(after.epoch).toBe(st.epoch + 1); // it rolled
    expect(w.svm.getAccount(addr(st.position)).exists).toBe(false);
    const [lo, hi] = p.envelope(after.position);
    expect(lo).toBe(st.e - 34);
    expect(cpis(wire.res)).toEqual(expect.arrayContaining(["ClaimFee2", "RemoveLiquidityByRange2", "ClosePosition2", "InitializePositionPda", "AddLiquidityByStrategy2"]));
    expect(wire.legacyBytes).toBeLessThanOrEqual(PACKET_DATA_SIZE);
    expect(wire.v0Bytes).toBeLessThanOrEqual(PACKET_DATA_SIZE);
    expect(wire.cuTx).toBe(wire.cuNeeded);
    expect(wire.cuNeeded).toBeLessThan(1_400_000);
    console.log(
      `  worst-case roll [${oldLo}, ${oldHi}] -> [${lo}, ${hi}], arrays ${[oldLo, oldHi, lo, hi].map(binArrayIndex).join(",")}, ${ix.keys.length} ix accounts\n` +
        `  wire: legacy ${wire.legacyBytes} B, v0+ALT ${wire.v0Bytes} B (${wire.altAddresses} in ALT, ${wire.staticKeysV0} static) of ${PACKET_DATA_SIZE}\n` +
        `  CU: tx needs ${wire.cuNeeded} (ZAPPOL01 incl. CPIs ${wire.cuProgram}); ${CU_LIMIT} limit: ${wire.fits350k ? "fits" : "EXCEEDED"}; CPIs ${cpis(wire.res).join(",")}\n` +
        `  per-CPI: ${cpiCosts(wire.res)}`,
    );
  });

  // `pre`: bins to move before genesis; `move`: bins to move after it (the roll distance). The USDe-USDG pair holds
  // real liquidity only in bins -48..+37 of its active bin, so it starts at the top edge and is pushed to the bottom.
  const replays = [
    { file: "sol-usdc-bs4.json", label: "SPL SOL-USDC bs4", pre: 0, move: 80, fundX: 1_000_000_000n, fundY: 150_000_000n, chunkX: 2_000_000_000_000n, chunkY: 200_000_000_000n, smallX: 2_000_000_000n, smallY: 300_000_000n },
    { file: "usde-usdg-bs1-t22.json", label: "T22 USDe-USDG bs1", pre: 36, move: -82, fundX: 10_000_000_000_000n, fundY: 10_000_000_000n, chunkX: 200_000_000_000_000n, chunkY: 200_000_000_000n, smallX: 3_000_000_000_000n, smallY: 3_000_000_000n },
  ];
  /** Real swaps until the active bin reaches `target`; a swap that would run past the last liquidity is halved. */
  const push = (w: RealWorld, trader: Keypair, target: number, chunkX: bigint, chunkY: bigint, arrays: PublicKey[]) => {
    let n = 0;
    let [cx, cy] = [chunkX, chunkY];
    while (n < 400 && w.activeId() !== target) {
      const up = w.activeId() < target;
      const r = swap(w, trader, up ? cy : cx, !up, arrays);
      if (r instanceof FailedTransactionMetadata) {
        if (!/0x1795|6037/.test(r.toString() + logsOf(r).join(" ")) || (up ? cy : cx) < 1000n) ok(r, `swap ${n}`);
        if (up) cy /= 2n;
        else cx /= 2n;
      } else n++;
      if ((up && w.activeId() > target) || (!up && w.activeId() < target)) break;
    }
    return n;
  };
  for (const r of replays) {
    const path = join(FIXTURES, r.file);
    test.skipIf(!existsSync(path))(`2. mainnet clone ${r.label}: genesis, swaps, EWMA, 70+ bin roll, compound`, () => {
      const polId = Keypair.generate().publicKey;
      const w = clonedWorld(polId, POL_SO, path);
      const snapActive = w.activeId();
      expect(snapActive).toBe((w.snapshot as unknown as { activeId: number }).activeId);
      const trader = Keypair.generate();
      w.svm.airdrop(addr(trader.publicKey), 100_000_000_000n as Lamports);
      const swapArrays = w.binArraysFor(snapActive - 350, snapActive + 350);
      let swaps = r.pre ? push(w, trader, snapActive + r.pre, r.chunkX, r.chunkY, swapArrays) : 0;
      const a0 = w.activeId();
      const p = polPool(w, polId, r.fundX, r.fundY, 5);
      const g = ok(p.init(), "Ix 0 on the cloned pair");
      const [oldLo, oldHi] = p.envelope(p.state().position);
      swaps += push(w, trader, a0 + r.move, r.chunkX, r.chunkY, swapArrays);
      expect(Math.abs(w.activeId() - a0)).toBeGreaterThanOrEqual(Math.abs(r.move) - 1);
      const obsBefore = p.state().obs;
      p.converge();
      const st = p.state();
      w.warp(1n, 61n);
      const ix = p.repriceIx();
      const wire = wireAndSend(w, p, ix, `${r.label} roll`);
      const after = p.state();
      const [lo, hi] = p.envelope(after.position);
      expect(after.epoch).toBe(st.epoch + 1);
      expect(Math.abs(lo - oldLo)).toBeGreaterThanOrEqual(70);
      expect(w.svm.getAccount(addr(st.position)).exists).toBe(false);
      expect(lamports(w, after.position)).toBe(w.svm.minimumBalanceForRentExemption(8120n));
      expect(lamports(w, p.vault)).toBe(0n);
      expect(w.bal(p.ataX)).toBeLessThanOrEqual(256n);
      expect(w.bal(p.ataY)).toBeLessThanOrEqual(256n);
      expect(wire.legacyBytes).toBeLessThanOrEqual(PACKET_DATA_SIZE);
      expect(wire.v0Bytes).toBeLessThanOrEqual(PACKET_DATA_SIZE);

      // Fees: round trips through the active bin (inside the new range), then Ix 3 claims and redeploys them.
      const roundTrips = swapArrays;
      for (let i = 0; i < 6; i++) {
        ok(swap(w, trader, r.smallY, false, roundTrips), `fee buy ${i}`);
        ok(swap(w, trader, r.smallX, true, roundTrips), `fee sell ${i}`);
      }
      w.warp(1n, 1n);
      const c = ok(p.compound(), "Ix 3 compound");
      const claim = meteoraEvents(c).find((e) => e.name === "ClaimFee2" || e.name === "ClaimFee");
      const feeX = BigInt(String(claim?.data.feeX ?? claim?.data.fee_x ?? 0));
      const feeY = BigInt(String(claim?.data.feeY ?? claim?.data.fee_y ?? 0));
      expect(feeX + feeY).toBeGreaterThan(0n);
      expect(w.bal(p.ataX)).toBeLessThanOrEqual(256n);
      expect(w.bal(p.ataY)).toBeLessThanOrEqual(256n);
      console.log(
        `  ${r.label} @ slot ${w.snapshot.slot} (active ${snapActive}): genesis at ${a0} CU ${cuOf(g)} [${oldLo}, ${oldHi}]; ${swaps} real swaps; ` +
          `${st.obs - obsBefore} EWMA observations over ${(st.obs - obsBefore) * 5} slots -> e ${st.e}\n` +
          `  roll [${oldLo}, ${oldHi}] -> [${lo}, ${hi}] (${lo - oldLo} bins, ${wire.binArrays} arrays): legacy ${wire.legacyBytes} B, v0+ALT ${wire.v0Bytes} B; CU ${wire.cuNeeded}, 350k ${wire.fits350k ? "fits" : "EXCEEDED"}\n` +
          `  compound CU ${cuOf(c)}: claimed fee X ${feeX} Y ${feeY}, redeployed (idle X ${w.bal(p.ataX)} Y ${w.bal(p.ataY)})`,
      );
    });
  }
});
