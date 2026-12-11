/**
 * Why ZAPPOL01 v1.1 rolls with close_position2 + initialize_position_pda instead of sliding one position with
 * decrease_position_length / increase_position_length: measured on the real mainnet Meteora DLMM binary.
 *
 * - Roll (what v1.1 does): an 8,120-byte PositionV2 costs 41,899,840 lamports of rent; close_position2
 *   refunds exactly that, initialize_position_pda takes exactly that again. Net: 0 lamports, any distance.
 *   A base signer that is still live cannot re-create the same (lower, width) address; v1.1's per-epoch base
 *   PDA always yields a fresh address.
 * - Resize: a slide of <= 70 bins keeps the account at 8,120 bytes (no rent moves) but takes two
 *   instructions; a jump of N > 70 bins must first grow the position to N + 1 bins (17,192 bytes for 151 bins, the extra
 *   rent fronted by the funder until it shrinks back), at most ~91 bins per instruction (10 KiB realloc limit),
 *   and stops at POSITION_MAX_LENGTH = 1,400 bins: 15 grow instructions and ~0.8 SOL of fronted rent to reach it.
 */
import { expect, test } from "bun:test";
import type { Lamports } from "@solana/kit";
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import { EVENT_AUTHORITY, HAVE_METEORA, METEORA, RENT, ROOT, addLp, addr, logsOf, meteoraIx, ok, realWorld, send, type RealWorld, type Res } from "./harness";

const lamports = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  return a.exists ? BigInt(a.lamports) : 0n;
};
const size = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  return a.exists ? a.data.length : 0;
};
const envelope = (w: RealWorld, pk: PublicKey) => {
  const a = w.svm.getAccount(addr(pk));
  if (!a.exists) throw new Error("no position");
  const d = Buffer.from(a.data);
  return [d.readInt32LE(7912), d.readInt32LE(7916)];
};
const meteoraCu = (r: Res) => logsOf(r).filter((l) => l.startsWith(`Program ${METEORA.toBase58()} consumed`)).map((l) => Number(l.split(" consumed ")[1]!.split(" ")[0])).filter((n) => n > 1000);
const SIG = 5000n; // fee per signature

test.skipIf(!HAVE_METEORA)("roll (close + init_position_pda) recycles rent 1:1; resize is capped and fronts rent", () => {
  const w = realWorld(Keypair.generate().publicKey, `${ROOT}/tests/fixtures/zaplabs_pol.so`, { active: -20 });
  const lp = Keypair.generate();
  w.svm.airdrop(addr(lp.publicKey), 10_000_000_000n as Lamports);
  addLp(w, lp, -54, 69, 1_000_000_000n, 1_000_000_000n, 3, -54, 14);
  const owner = Keypair.generate();
  const cranker = Keypair.generate();
  for (const kp of [owner, cranker]) w.svm.airdrop(addr(kp.publicKey), 5_000_000_000n as Lamports);
  w.ensureBinArrays(-200, 200);
  const pdaPos = (base: PublicKey, lower: number) => {
    const l = Buffer.alloc(4);
    l.writeInt32LE(lower);
    const wd = Buffer.alloc(4);
    wd.writeInt32LE(69);
    return PublicKey.findProgramAddressSync([Buffer.from("position"), w.lbPair.toBuffer(), base.toBuffer(), l, wd], METEORA)[0];
  };
  const initPda = (base: Keypair, lower: number) =>
    send(w.svm, [meteoraIx("initialize_position_pda", { lower_bin_id: lower, width: 69 }, [
      [cranker.publicKey, true, true], [base.publicKey, false, true], [pdaPos(base.publicKey, lower), true, false], [w.lbPair, false, false],
      [owner.publicKey, false, true], [SystemProgram.programId, false, false], [RENT, false, false], [EVENT_AUTHORITY, false, false], [METEORA, false, false]])], cranker, [cranker, base, owner]);
  const close = (pos: PublicKey, ix = "close_position2") =>
    send(w.svm, [meteoraIx(ix, {}, [[pos, true, false], [owner.publicKey, false, true], [cranker.publicKey, true, false], [EVENT_AUTHORITY, false, false], [METEORA, false, false]])], cranker, [cranker, owner]);

  // ---- Roll.
  const b0 = Keypair.generate();
  let l0 = lamports(w, cranker.publicKey);
  const i0 = ok(initPda(b0, -54), "init_position_pda");
  const rent = l0 - lamports(w, cranker.publicKey) - 3n * SIG; // cranker + base + owner signatures
  const p0 = pdaPos(b0.publicKey, -54);
  expect(size(w, p0)).toBe(8120);
  expect(rent).toBe(w.svm.minimumBalanceForRentExemption(8120n));
  expect(lamports(w, p0)).toBe(rent);
  l0 = lamports(w, cranker.publicKey);
  const c0 = ok(close(p0), "close_position2");
  expect(lamports(w, cranker.publicKey) - l0 + 2n * SIG).toBe(rent); // refunded exactly
  expect(w.svm.getAccount(addr(p0)).exists).toBe(false);
  const b1 = Keypair.generate();
  ok(initPda(b1, 15), "re-create one window up");
  // A live base cannot open the same (lower, width) twice: hence a fresh base (epoch) per roll.
  expect(initPda(b1, 15).constructor.name).toBe("FailedTransactionMetadata");
  ok(close(pdaPos(b1.publicKey, 15), "close_position_if_empty"), "close_position_if_empty on an empty position");
  console.log(`  roll: rent ${rent} lamports out and back in; CU init_position_pda ${meteoraCu(i0)}, close_position2 ${meteoraCu(c0)}`);

  // ---- Resize.
  const kp = Keypair.generate();
  ok(send(w.svm, [meteoraIx("initialize_position", { lower_bin_id: -54, width: 69 }, [
    [cranker.publicKey, true, true], [kp.publicKey, true, true], [w.lbPair, false, false], [owner.publicKey, false, true],
    [SystemProgram.programId, false, false], [RENT, false, false], [EVENT_AUTHORITY, false, false], [METEORA, false, false]])], cranker, [cranker, kp, owner]), "keypair position");
  const dec = (n: number, side: number) => send(w.svm, [meteoraIx("decrease_position_length", { length_to_remove: n, side }, [[cranker.publicKey, true, false], [kp.publicKey, true, false], [owner.publicKey, false, true], [SystemProgram.programId, false, false], [EVENT_AUTHORITY, false, false], [METEORA, false, false]])], cranker, [cranker, owner]);
  const inc = (n: number, side: number) => send(w.svm, [meteoraIx("increase_position_length", { length_to_add: n, side }, [[cranker.publicKey, true, true], [w.lbPair, false, false], [kp.publicKey, true, false], [owner.publicKey, false, true], [SystemProgram.programId, false, false], [EVENT_AUTHORITY, false, false], [METEORA, false, false]])], cranker, [cranker, owner]);
  // Small slide (30 bins down): two instructions, no rent moves.
  l0 = lamports(w, cranker.publicKey);
  const d1 = ok(dec(30, 1), "decrease upper 30");
  const i1 = ok(inc(30, 0), "increase lower 30");
  expect(envelope(w, kp.publicKey)).toEqual([-84, -16]);
  expect(size(w, kp.publicKey)).toBe(8120);
  expect(l0 - lamports(w, cranker.publicKey)).toBe(4n * SIG); // two transactions, two signers each
  // Jump of 150 bins: shrink to 1 bin, then grow 150 bins (17,192 bytes, rent fronted), then shrink back.
  ok(dec(68, 0), "decrease lower 68");
  l0 = lamports(w, cranker.publicKey);
  ok(inc(150, 1), "increase upper 150");
  const fronted = l0 - lamports(w, cranker.publicKey) - 2n * SIG;
  expect(size(w, kp.publicKey)).toBe(17192);
  expect(fronted).toBe(w.svm.minimumBalanceForRentExemption(17192n) - rent);
  ok(dec(150, 0), "decrease lower 150");
  expect(size(w, kp.publicKey)).toBe(8120);
  // The ceiling. One instruction may grow the account by at most 10 KiB (MAX_PERMITTED_DATA_INCREASE), so a
  // long jump needs many increases; and the width stops at POSITION_MAX_LENGTH = 1,400 bins.
  expect(inc(1400, 1).constructor.name).toBe("FailedTransactionMetadata");
  w.svm.airdrop(addr(cranker.publicKey), 20_000_000_000n as Lamports);
  let steps = 0;
  for (; steps < 40; steps++) if (inc(91, 1).constructor.name === "FailedTransactionMetadata") break;
  const width = () => envelope(w, kp.publicKey)[1]! - envelope(w, kp.publicKey)[0]! + 1;
  for (let n = 90; n >= 1; n--) if (width() < 1400) inc(n, 1);
  expect(width()).toBe(1400);
  expect(inc(1, 1).constructor.name).toBe("FailedTransactionMetadata");
  console.log(`  resize ceiling: ${steps} increases of 91 bins, then refused at ${width()} bins (${size(w, kp.publicKey)} bytes, ${lamports(w, kp.publicKey)} lamports rent)`);
  console.log(`  resize: 30-bin slide CU ${meteoraCu(d1)} + ${meteoraCu(i1)}; 150-bin jump fronts ${fronted} lamports (17,192 bytes) until shrunk`);
});
