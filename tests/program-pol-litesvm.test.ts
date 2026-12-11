/**
 * ZAPPOL01 (zero-admin autonomous repricing LP) executed as the compiled sBPFv3 binary in LiteSVM.
 *
 * Binaries:
 * - program-pol/target/deploy/zaplabs_pol.so (ZAPPOL01, e_flags 0x3)
 * - tests/fixtures/mock_meteora_pol.so (source: tests/fixtures/mock-meteora-pol). A deliberately permissive
 *   Meteora stand-in loaded at the real DLMM program id: it checks only the signer and moves real SPL tokens
 *   between the pool's ATAs and the reserves (the LbPair PDA is the reserves' authority, as on Meteora).
 *   Because it checks nothing else, every rejection below is ZAPPOL01's own.
 *
 * Trust boundary: Meteora itself is mocked. These tests prove what ZAPPOL01's bytecode accepts and refuses;
 * they do not prove how the real DLMM program prices, rounds or distributes the liquidity it is given.
 */
import { describe, expect, test } from "bun:test";
import { existsSync, readFileSync } from "fs";
import { join, resolve } from "path";
import { Clock, FailedTransactionMetadata, LiteSVM, TransactionMetadata } from "litesvm";
import type { Address, Lamports } from "@solana/kit";
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import {
  ACCOUNT_SIZE,
  MINT_SIZE,
  TOKEN_PROGRAM_ID,
  createAssociatedTokenAccountIdempotentInstruction,
  createInitializeAccountInstruction,
  createInitializeMintInstruction,
  createMintToInstruction,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";

const ROOT = resolve(import.meta.dir, "..");
// Public repo ships the staged binary as a fixture; the private tree builds it in place.
const POL_SO = [join(ROOT, "tests/fixtures/zaplabs_pol.so"), join(ROOT, "program-pol/target/deploy/zaplabs_pol.so")]
  .find((p) => existsSync(p)) ?? join(ROOT, "tests/fixtures/zaplabs_pol.so");
const MOCK_SO = join(ROOT, "tests/fixtures/mock_meteora_pol.so");

/** Account data of an account that must exist (throws otherwise, so a missing account fails loudly). */
function accData(svm: LiteSVM, key: PublicKey): Uint8Array {
  const a = svm.getAccount(addr(key));
  if (!a.exists) throw new Error(`account ${key.toBase58()} does not exist`);
  return a.data;
}

const POL_ID = Keypair.generate().publicKey;
const METEORA = new PublicKey("LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo");
const EVENT_AUTHORITY = new PublicKey("D1ZN9Wj1fRSUQfCjhvnu1hqDMT7hzjzBBpi12nVniYD6");
const MEMO = new PublicKey("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
const RENT = new PublicKey("SysvarRent111111111111111111111111111111111");
const LB_PAIR_DISC = Buffer.from([0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d]);
const BIN_ARRAY_DISC = Buffer.from([92, 142, 92, 220, 5, 148, 70, 181]);

const E = {
  INVALID_PARAMS: 3001,
  INVALID_LB_PAIR: 3002,
  INVALID_POSITION: 3003,
  INVALID_ATA: 3004,
  INVALID_MINT: 3005,
  INVALID_TOKEN_PROGRAM: 3006,
  INVALID_RESERVE: 3007,
  INVALID_CPI_TARGET: 3008,
  INVALID_EVENT_AUTHORITY: 3009,
  INVALID_POOL: 3011,
  ALREADY_INITIALIZED: 3012,
  OBS_TOO_SOON: 3013,
  NOT_ENOUGH_OBS: 3014,
  COOLDOWN: 3015,
  DRIFT_NOT_MET: 3016,
  ACTIVE_OUTSIDE_TARGET: 3017,
  RATCHET_FLOOR: 3018,
  STRANDED: 3019,
  INVALID_BIN_ARRAY: 3020,
} as const;

const addr = (pk: PublicKey) => pk.toBase58() as Address;
type Res = TransactionMetadata | FailedTransactionMetadata;

function send(svm: LiteSVM, ixs: TransactionInstruction[], payer: Keypair, signers: Keypair[] = [payer]): Res {
  const tx = new Transaction({ feePayer: payer.publicKey, recentBlockhash: svm.latestBlockhash() }).add(...ixs);
  tx.sign(...signers);
  const signatures: Record<string, Uint8Array> = {};
  for (const s of tx.signatures) signatures[s.publicKey.toBase58()] = new Uint8Array(s.signature!);
  const res = svm.sendTransaction({ messageBytes: tx.serializeMessage(), signatures } as never);
  svm.expireBlockhash();
  return res;
}
function ok(res: Res, label: string): TransactionMetadata {
  if (res instanceof FailedTransactionMetadata) {
    throw new Error(`${label} FAILED: ${res.toString()}\n${res.meta().logs().join("\n")}`);
  }
  return res;
}
/** Asserts a revert with custom error `code` from ZAPPOL01 (0x hex as the runtime prints it). */
function reverts(res: Res, label: string, code?: number) {
  if (!(res instanceof FailedTransactionMetadata)) throw new Error(`${label} unexpectedly SUCCEEDED:\n${res.logs().join("\n")}`);
  if (code !== undefined) {
    const text = `${res.toString()} ${res.meta().logs().join(" ")}`;
    expect(text).toContain(`custom program error: 0x${code.toString(16)}`);
  }
}

interface World {
  svm: LiteSVM;
  payer: Keypair;
  attacker: Keypair;
  mintX: PublicKey;
  mintY: PublicKey;
  lbPair: PublicKey;
  lbNonce: bigint;
  reserveX: PublicKey;
  reserveY: PublicKey;
  binArrays: PublicKey[];
  setActive: (id: number) => void;
  setLbByte: (off: number, v: number) => void;
  setFees: (fx: bigint, fy: bigint) => void;
  warp: (slots: bigint, secs: bigint) => void;
  bal: (ta: PublicKey) => bigint;
}

function lbPairData(w: { active: number; mintX: PublicKey; mintY: PublicKey; reserveX: PublicKey; reserveY: PublicKey; nonce: bigint; bump: number }) {
  const b = Buffer.alloc(904);
  LB_PAIR_DISC.copy(b, 0);
  b.writeInt32LE(w.active, 76);
  b.writeUInt16LE(100, 80);
  w.mintX.toBuffer().copy(b, 88);
  w.mintY.toBuffer().copy(b, 120);
  w.reserveX.toBuffer().copy(b, 152);
  w.reserveY.toBuffer().copy(b, 184);
  b.writeBigUInt64LE(w.nonce, 820);
  b.writeUInt8(w.bump, 828);
  return b;
}

function world(active = 0): World {
  const svm = new LiteSVM();
  svm.addProgramFromFile(addr(POL_ID), POL_SO);
  svm.addProgramFromFile(addr(METEORA), MOCK_SO);
  const c0 = svm.getClock();
  svm.setClock(new Clock(1000n, c0.epochStartTimestamp, c0.epoch, c0.leaderScheduleEpoch, 1_700_000_000n));

  const payer = Keypair.generate();
  const attacker = Keypair.generate();
  for (const k of [payer, attacker]) svm.airdrop(addr(k.publicKey), 50_000_000_000n as Lamports);

  const mintX = Keypair.generate();
  const mintY = Keypair.generate();
  const lbNonce = BigInt(Math.floor(Math.random() * 1e9));
  const nb = Buffer.alloc(8);
  nb.writeBigUInt64LE(lbNonce);
  const [lbPair, lbBump] = PublicKey.findProgramAddressSync([Buffer.from("lb_pair"), nb], METEORA);
  const rX = Keypair.generate();
  const rY = Keypair.generate();
  const mintRent = Number(svm.minimumBalanceForRentExemption(BigInt(MINT_SIZE)));
  const accRent = Number(svm.minimumBalanceForRentExemption(BigInt(ACCOUNT_SIZE)));
  ok(
    send(
      svm,
      [
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: mintX.publicKey, lamports: mintRent, space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
        createInitializeMintInstruction(mintX.publicKey, 6, payer.publicKey, null),
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: mintY.publicKey, lamports: mintRent, space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
        createInitializeMintInstruction(mintY.publicKey, 9, payer.publicKey, null),
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: rX.publicKey, lamports: accRent, space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
        createInitializeAccountInstruction(rX.publicKey, mintX.publicKey, lbPair),
        SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: rY.publicKey, lamports: accRent, space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
        createInitializeAccountInstruction(rY.publicKey, mintY.publicKey, lbPair),
        // Liquidity already in the pool from other LPs; also funds fee payouts.
        createMintToInstruction(mintX.publicKey, rX.publicKey, payer.publicKey, 50_000_000n),
        createMintToInstruction(mintY.publicKey, rY.publicKey, payer.publicKey, 50_000_000n),
      ],
      payer,
      [payer, mintX, mintY, rX, rY],
    ),
    "mints+reserves",
  );

  let cur = active;
  const writeLb = (mut?: (b: Buffer) => void) => {
    const prev = svm.getAccount(addr(lbPair));
    const b = prev?.exists
      ? Buffer.from(prev.data)
      : lbPairData({ active: cur, mintX: mintX.publicKey, mintY: mintY.publicKey, reserveX: rX.publicKey, reserveY: rY.publicKey, nonce: lbNonce, bump: lbBump });
    mut?.(b);
    svm.setAccount({ address: addr(lbPair), lamports: 10_000_000n as Lamports, data: new Uint8Array(b), programAddress: addr(METEORA), executable: false, space: 904n });
  };
  writeLb();

  const binArrays = [Keypair.generate().publicKey, Keypair.generate().publicKey];
  // Meteora BinArray header: discriminator, then its LbPair at offset 24 (ZAPPOL01 v1.1 binds both).
  const binArrayData = (pair: PublicKey) => {
    const d = Buffer.alloc(64);
    BIN_ARRAY_DISC.copy(d, 0);
    pair.toBuffer().copy(d, 24);
    return new Uint8Array(d);
  };
  for (const b of binArrays) {
    svm.setAccount({ address: addr(b), lamports: 10_000_000n as Lamports, data: binArrayData(lbPair), programAddress: addr(METEORA), executable: false, space: 64n });
  }

  return {
    svm,
    payer,
    attacker,
    mintX: mintX.publicKey,
    mintY: mintY.publicKey,
    lbPair,
    lbNonce,
    reserveX: rX.publicKey,
    reserveY: rY.publicKey,
    binArrays,
    setActive: (id) => {
      cur = id;
      writeLb((b) => b.writeInt32LE(id, 76));
    },
    setLbByte: (off, v) => writeLb((b) => b.writeUInt8(v, off)),
    setFees: (fx, fy) =>
      writeLb((b) => {
        b.writeBigUInt64LE(fx, 800);
        b.writeBigUInt64LE(fy, 808);
      }),
    warp: (slots, secs) => {
      const c = svm.getClock();
      svm.setClock(new Clock(c.slot + slots, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs));
    },
    bal: (ta) => {
      const a = svm.getAccount(addr(ta));
      return a?.exists ? Buffer.from(a.data).readBigUInt64LE(64) : 0n;
    },
  };
}

interface Params {
  hw: number;
  drift: number;
  cooldown: number;
  minObs: number;
  maxStep: number;
  alpha: number;
  ratchet: number;
  strategy: number;
  inverted: number;
}
const DEFAULTS: Params = { hw: 5, drift: 2, cooldown: 60, minObs: 5, maxStep: 20, alpha: 5000, ratchet: 0, strategy: 6, inverted: 0 };

interface Pool {
  pool: PublicKey;
  position: PublicKey;
  ataX: PublicKey;
  ataY: PublicKey;
}

type Overrides = Partial<Record<"pool" | "lbPair" | "position" | "bitmap" | "mintX" | "mintY" | "ataX" | "ataY" | "reserveX" | "reserveY" | "tpX" | "tpY" | "memo" | "eventAuthority" | "meteora", PublicKey>>;

function commonKeys(w: World, p: Pool, o: Overrides = {}, bins = w.binArrays) {
  const k = (pk: PublicKey, wr: boolean) => ({ pubkey: pk, isSigner: false, isWritable: wr });
  return [
    k(o.pool ?? p.pool, true),
    k(o.lbPair ?? w.lbPair, true),
    k(o.position ?? p.position, true),
    k(o.bitmap ?? METEORA, false),
    k(o.mintX ?? w.mintX, false),
    k(o.mintY ?? w.mintY, false),
    k(o.ataX ?? p.ataX, true),
    k(o.ataY ?? p.ataY, true),
    k(o.reserveX ?? w.reserveX, true),
    k(o.reserveY ?? w.reserveY, true),
    k(o.tpX ?? TOKEN_PROGRAM_ID, false),
    k(o.tpY ?? TOKEN_PROGRAM_ID, false),
    k(o.memo ?? MEMO, false),
    k(o.eventAuthority ?? EVENT_AUTHORITY, false),
    k(o.meteora ?? METEORA, false),
    ...bins.map((b) => k(b, true)),
  ];
}

function initData(p: Params) {
  const d = Buffer.alloc(18);
  d.writeUInt8(0, 0);
  d.writeUInt8(p.hw, 1);
  d.writeUInt16LE(p.drift, 2);
  d.writeUInt32LE(p.cooldown, 4);
  d.writeUInt32LE(p.minObs, 8);
  d.writeUInt8(p.maxStep, 12);
  d.writeUInt16LE(p.alpha, 13);
  d.writeUInt8(p.ratchet, 15);
  d.writeUInt8(p.strategy, 16);
  d.writeUInt8(p.inverted, 17);
  return d;
}

function derive(w: World, position: PublicKey): Pool {
  const [pool] = PublicKey.findProgramAddressSync([Buffer.from("zappol"), w.lbPair.toBuffer(), position.toBuffer()], POL_ID);
  return {
    pool,
    position,
    ataX: getAssociatedTokenAddressSync(w.mintX, pool, true),
    ataY: getAssociatedTokenAddressSync(w.mintY, pool, true),
  };
}

function initIx(w: World, p: Pool, params: Params, o: Overrides = {}) {
  return new TransactionInstruction({
    programId: POL_ID,
    keys: [
      { pubkey: w.payer.publicKey, isSigner: true, isWritable: true },
      { pubkey: p.position, isSigner: true, isWritable: true },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
      { pubkey: RENT, isSigner: false, isWritable: false },
      ...commonKeys(w, p, o),
    ],
    data: initData(params),
  });
}

/** Funds the pool's ATAs (created idempotently, as anyone can) and runs Ix 0. */
function fundAndInit(w: World, params: Partial<Params> = {}, amountX = 1_000_000n, amountY = 2_000_000n): { pool: Pool; res: Res; posKp: Keypair } {
  const posKp = Keypair.generate();
  const pool = derive(w, posKp.publicKey);
  ok(
    send(
      w.svm,
      [
        createAssociatedTokenAccountIdempotentInstruction(w.payer.publicKey, pool.ataX, pool.pool, w.mintX),
        createAssociatedTokenAccountIdempotentInstruction(w.payer.publicKey, pool.ataY, pool.pool, w.mintY),
        createMintToInstruction(w.mintX, pool.ataX, w.payer.publicKey, amountX),
        createMintToInstruction(w.mintY, pool.ataY, w.payer.publicKey, amountY),
      ],
      w.payer,
    ),
    "fund ATAs",
  );
  const res = send(w.svm, [initIx(w, pool, { ...DEFAULTS, ...params })], w.payer, [w.payer, posKp]);
  return { pool, res, posKp };
}

const observeIx = (w: World, p: Pool, lb = w.lbPair, extra: PublicKey[] = []) =>
  new TransactionInstruction({
    programId: POL_ID,
    keys: [
      { pubkey: p.pool, isSigner: false, isWritable: true },
      { pubkey: lb, isSigner: false, isWritable: false },
      ...extra.map((e) => ({ pubkey: e, isSigner: false, isWritable: false })),
    ],
    data: Buffer.from([1]),
  });
/** v1.1 Ix 2: common block, roll block (rent vault, base, new position, system, rent), bin arrays. The mock
 * cannot close or open positions, so these tests stay inside the 69-bin envelope (no roll); rolling is
 * tested against the real Meteora binary in program-pol-meteora-real.test.ts. */
const repriceIx = (w: World, p: Pool, o: Overrides = {}, bins = w.binArrays) => {
  const keys = commonKeys(w, p, o, bins);
  const [vault] = PublicKey.findProgramAddressSync([Buffer.from("zappol_rent"), p.pool.toBuffer()], POL_ID);
  keys.splice(15, 0,
    { pubkey: vault, isSigner: false, isWritable: true },
    { pubkey: Keypair.generate().publicKey, isSigner: false, isWritable: false },
    { pubkey: Keypair.generate().publicKey, isSigner: false, isWritable: true },
    { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    { pubkey: RENT, isSigner: false, isWritable: false });
  return new TransactionInstruction({ programId: POL_ID, keys, data: Buffer.from([2]) });
};
const compoundIx = (w: World, p: Pool, o: Overrides = {}) =>
  new TransactionInstruction({ programId: POL_ID, keys: commonKeys(w, p, o), data: Buffer.from([3]) });

function poolState(w: World, p: Pool) {
  const d = Buffer.from(accData(w.svm, p.pool));
  return {
    params: d.subarray(0, 218).toString("hex"),
    ewmaQ16: d.readBigInt64LE(224),
    ewmaBin: Number(d.readBigInt64LE(224) >> 16n),
    lastObsSlot: d.readBigUInt64LE(232),
    obsCount: d.readUInt32LE(240),
    center: d.readInt32LE(244),
    floor: d.readInt32LE(248),
    lastTs: d.readBigInt64LE(256),
    count: d.readBigUInt64LE(264),
  };
}
function positionState(w: World, p: Pool) {
  const d = Buffer.from(accData(w.svm, p.position));
  return { depX: d.readBigUInt64LE(72), depY: d.readBigUInt64LE(80), addMin: d.readInt32LE(88), addMax: d.readInt32LE(92), adds: d.readUInt32LE(96), lo: d.readInt32LE(7912), hi: d.readInt32LE(7916) };
}

/** `n` observations, each `minObs` slots apart, from a single random (non-signing) caller. */
function observeN(w: World, p: Pool, n: number, minObs = 5) {
  const caller = Keypair.generate();
  w.svm.airdrop(addr(caller.publicKey), 1_000_000_000n as Lamports);
  for (let i = 0; i < n; i++) {
    w.warp(BigInt(minObs), 2n);
    ok(send(w.svm, [observeIx(w, p)], caller), `observe ${i}`);
  }
}

describe("ZAPPOL01 compiled sBPFv3 in LiteSVM", () => {
  test("binaries are sBPFv3 (e_flags == 3)", () => {
    for (const p of [POL_SO, MOCK_SO]) {
      expect(existsSync(p)).toBe(true);
      const elf = readFileSync(p);
      expect(elf.subarray(0, 4).equals(Buffer.from([0x7f, 0x45, 0x4c, 0x46]))).toBe(true);
      expect(elf.readUInt32LE(48)).toBe(3);
    }
  });

  test("InitPolPool: genesis state, 69-bin position owned by the pool, >= 98% seeded; parameter bounds enforced", () => {
    const w = world(100);
    // Out-of-bounds parameters are refused before anything is created.
    for (const bad of [{ hw: 0 }, { hw: 35 }, { drift: 1 }, { cooldown: 59 }, { minObs: 4 }, { maxStep: 0 }, { maxStep: 21 }, { alpha: 499 }, { alpha: 5001 }, { ratchet: 2 }, { strategy: 5 }, { strategy: 9 }, { inverted: 2 }]) {
      const { res } = fundAndInit(w, bad);
      reverts(res, `params ${JSON.stringify(bad)}`, E.INVALID_PARAMS);
    }
    const { pool, res } = fundAndInit(w, { hw: 5 });
    ok(res, "init");
    const s = poolState(w, pool);
    expect(s.ewmaQ16).toBe(100n << 16n);
    expect(s.center).toBe(100);
    // v1.1 layout: 320 bytes, genesis position @280 (= current position @40), position_epoch 0 @312.
    const raw = Buffer.from(accData(w.svm, pool.pool));
    expect(raw.length).toBe(320);
    expect(new PublicKey(raw.subarray(280, 312)).equals(pool.position)).toBe(true);
    expect(new PublicKey(raw.subarray(40, 72)).equals(pool.position)).toBe(true);
    expect(raw.readUInt32LE(312)).toBe(0);
    expect(s.floor).toBe(95);
    expect(s.obsCount).toBe(0);
    const pos = positionState(w, pool);
    expect([pos.lo, pos.hi]).toEqual([66, 134]);
    expect([pos.addMin, pos.addMax]).toEqual([95, 105]);
    expect([pos.depX, pos.depY]).toEqual([1_000_000n, 2_000_000n]);
    expect(w.bal(pool.ataX)).toBe(0n);
    expect(w.bal(pool.ataY)).toBe(0n);
    expect(Buffer.from(accData(w.svm, pool.position)).subarray(40, 72).equals(pool.pool.toBuffer())).toBe(true);
  });

  test("1,000x single-block flash wick: same-slot observe reverts, one later observation moves the EWMA <= max_step_bins", () => {
    const w = world(0);
    const { pool, res } = fundAndInit(w, { maxStep: 20, alpha: 5000, minObs: 5 });
    ok(res, "init");
    const before = poolState(w, pool);

    // Slot N: attacker moves the spot bin +500 and tries observe + crank in the same transaction.
    w.setActive(500);
    reverts(send(w.svm, [observeIx(w, pool), repriceIx(w, pool)], w.attacker), "same-slot observe+crank", E.OBS_TOO_SOON);
    // A fabricated clock-like account cannot help: the program reads the Clock via syscall, not an account.
    const fakeClock = Keypair.generate().publicKey;
    const fc = Buffer.alloc(40);
    fc.writeBigUInt64LE(999_999_999n, 0);
    w.svm.setAccount({ address: addr(fakeClock), lamports: 1_000_000n as Lamports, data: new Uint8Array(fc), programAddress: addr(w.attacker.publicKey), executable: false, space: 40n });
    reverts(send(w.svm, [observeIx(w, pool, w.lbPair, [fakeClock])], w.attacker), "fake clock account", E.OBS_TOO_SOON);
    w.warp(4n, 1n);
    reverts(send(w.svm, [observeIx(w, pool)], w.attacker), "min_obs_slots - 1 later", E.OBS_TOO_SOON);

    // After min_obs_slots: one observation of a +500 bin spot moves the EWMA by at most max_step_bins.
    w.warp(1n, 1n);
    ok(send(w.svm, [observeIx(w, pool)], w.attacker), "observe after min_obs_slots");
    const after = poolState(w, pool);
    const moved = after.ewmaQ16 - before.ewmaQ16;
    expect(moved).toBe((20n * 65536n * 5000n) / 10000n); // exactly max_step * alpha in Q16
    expect(after.ewmaBin - before.ewmaBin).toBeLessThanOrEqual(20);
    // Same slot again: refused.
    reverts(send(w.svm, [observeIx(w, pool)], w.attacker), "second observe same slot", E.OBS_TOO_SOON);
    // Crank cannot follow the wick: too few observations, then the EWMA range does not contain the spot bin.
    w.warp(0n, 120n);
    reverts(send(w.svm, [repriceIx(w, pool)], w.attacker), "crank after 1 obs", E.NOT_ENOUGH_OBS);
    observeN(w, pool, 2);
    const s3 = poolState(w, pool);
    expect(s3.ewmaBin).toBeLessThanOrEqual(3 * 20);
    reverts(send(w.svm, [repriceIx(w, pool)], w.attacker), "crank toward +500 wick", E.ACTIVE_OUTSIDE_TARGET);
    // The wick reverts; liquidity never moved.
    expect(positionState(w, pool).adds).toBe(1);
  });

  test("upward ratchet floor lock (canonical): crank trails the price up and raises the floor, refuses to lower it", () => {
    const w = world(0);
    const { pool, res } = fundAndInit(w, { hw: 5, drift: 2, maxStep: 5, alpha: 5000, ratchet: 1 });
    ok(res, "init");
    expect(poolState(w, pool).floor).toBe(-5);

    w.setActive(8);
    observeN(w, pool, 4); // 0 -> 2.5 -> 5.25 -> 6.6 -> 7.3 (bins, Q16-truncated)
    const s1 = poolState(w, pool);
    expect(s1.ewmaBin).toBeGreaterThanOrEqual(5);
    w.warp(1n, 60n);
    const cranker = Keypair.generate();
    w.svm.airdrop(addr(cranker.publicKey), 1_000_000_000n as Lamports);
    ok(send(w.svm, [repriceIx(w, pool)], cranker), "permissionless crank up");
    const s2 = poolState(w, pool);
    expect(s2.center).toBe(s1.ewmaBin);
    expect(s2.floor).toBe(s1.ewmaBin - 5);
    expect(s2.floor).toBeGreaterThan(-5);
    const pos = positionState(w, pool);
    expect([pos.addMin, pos.addMax]).toEqual([s1.ewmaBin - 5, s1.ewmaBin + 5]);
    expect(w.bal(pool.ataX) * 100n).toBeLessThanOrEqual(1_000_000n * 2n);

    // Price dumps below the floor; once the EWMA catches up, the crank refuses to lower the floor.
    w.setActive(-6);
    observeN(w, pool, 8);
    w.warp(1n, 60n);
    const s3 = poolState(w, pool);
    expect(s3.ewmaBin).toBeLessThan(s2.floor);
    reverts(send(w.svm, [repriceIx(w, pool)], cranker), "crank below floor", E.RATCHET_FLOOR);
    expect(poolState(w, pool).floor).toBe(s2.floor);
  });

  test("ratchet on an inverted pool moves the floor down only (our token is Y)", () => {
    const w = world(0);
    const { pool, res } = fundAndInit(w, { hw: 5, maxStep: 5, alpha: 5000, ratchet: 1, inverted: 1 });
    ok(res, "init");
    expect(poolState(w, pool).floor).toBe(5);
    w.setActive(-8);
    observeN(w, pool, 4);
    w.warp(1n, 60n);
    ok(send(w.svm, [repriceIx(w, pool)], w.attacker), "crank down (price of Y up)");
    const s = poolState(w, pool);
    expect(s.floor).toBe(s.center + 5);
    expect(s.floor).toBeLessThan(5);
    w.setActive(6);
    observeN(w, pool, 8);
    w.warp(1n, 60n);
    reverts(send(w.svm, [repriceIx(w, pool)], w.attacker), "inverted crank above floor", E.RATCHET_FLOOR);
  });

  test("CompoundFees: claimed fees go back into the active range (>= 98%); stranding grief reverts", () => {
    const w = world(0);
    const { pool, res } = fundAndInit(w, { hw: 5 });
    ok(res, "init");
    w.setFees(10_000n, 30_000n);
    ok(send(w.svm, [compoundIx(w, pool)], w.attacker), "compound");
    const pos = positionState(w, pool);
    expect([pos.depX, pos.depY]).toEqual([1_010_000n, 2_030_000n]);
    expect(w.bal(pool.ataX)).toBe(0n);
    // Grief: Meteora (mock hook) deposits only half; the >= 98% post-condition reverts the whole tx.
    w.setFees(10_000n, 30_000n);
    w.setLbByte(816, 1);
    reverts(send(w.svm, [compoundIx(w, pool)], w.attacker), "compound partial fill", E.STRANDED);
    expect(positionState(w, pool).depX).toBe(1_010_000n);
  });

  test("Sealevel attack matrix: every spoof hard-reverts", () => {
    const w = world(0);
    const { pool, res, posKp } = fundAndInit(w, { hw: 5, maxStep: 5 });
    ok(res, "init");

    // Re-initialisation of the same pool (same LbPair + position) is refused.
    reverts(send(w.svm, [initIx(w, pool, DEFAULTS)], w.payer, [w.payer, posKp]), "re-init", E.ALREADY_INITIALIZED);
    // A pre-funded pool PDA (1 lamport dust) does not block a fresh init.
    {
      const posKp2 = Keypair.generate();
      const p2 = derive(w, posKp2.publicKey);
      w.svm.airdrop(addr(p2.pool), 1n as Lamports);
      ok(
        send(
          w.svm,
          [
            createAssociatedTokenAccountIdempotentInstruction(w.payer.publicKey, p2.ataX, p2.pool, w.mintX),
            createAssociatedTokenAccountIdempotentInstruction(w.payer.publicKey, p2.ataY, p2.pool, w.mintY),
            createMintToInstruction(w.mintX, p2.ataX, w.payer.publicKey, 1000n),
            initIx(w, p2, DEFAULTS),
          ],
          w.payer,
          [w.payer, posKp2],
        ),
        "init over dust",
      );
    }

    // Fake LbPair: identical bytes, owned by the attacker instead of Meteora.
    const fakeLb = Keypair.generate().publicKey;
    w.svm.setAccount({ address: addr(fakeLb), lamports: 10_000_000n as Lamports, data: new Uint8Array(accData(w.svm, w.lbPair)), programAddress: addr(w.attacker.publicKey), executable: false, space: 904n });
    {
      const posKp3 = Keypair.generate();
      const [p3] = PublicKey.findProgramAddressSync([Buffer.from("zappol"), fakeLb.toBuffer(), posKp3.publicKey.toBuffer()], POL_ID);
      const pool3 = { pool: p3, position: posKp3.publicKey, ataX: getAssociatedTokenAddressSync(w.mintX, p3, true), ataY: getAssociatedTokenAddressSync(w.mintY, p3, true) };
      reverts(send(w.svm, [initIx(w, pool3, DEFAULTS, { lbPair: fakeLb })], w.payer, [w.payer, posKp3]), "init on fake LbPair", E.INVALID_LB_PAIR);
    }
    reverts(send(w.svm, [observeIx(w, pool, fakeLb)], w.attacker), "observe fake LbPair", E.INVALID_LB_PAIR);

    // Make a reprice otherwise valid so each spoof is the only thing wrong.
    w.setActive(6);
    observeN(w, pool, 4);
    w.warp(1n, 60n);

    // Attacker-controlled accounts to substitute.
    const evilProg = Keypair.generate().publicKey;
    w.svm.addProgramFromFile(addr(evilProg), MOCK_SO);
    const atkX = getAssociatedTokenAddressSync(w.mintX, w.attacker.publicKey);
    const atkY = getAssociatedTokenAddressSync(w.mintY, w.attacker.publicKey);
    ok(
      send(
        w.svm,
        [
          createAssociatedTokenAccountIdempotentInstruction(w.attacker.publicKey, atkX, w.attacker.publicKey, w.mintX),
          createAssociatedTokenAccountIdempotentInstruction(w.attacker.publicKey, atkY, w.attacker.publicKey, w.mintY),
        ],
        w.attacker,
      ),
      "attacker ATAs",
    );
    const fakeMint = Keypair.generate();
    const fakePool = Keypair.generate().publicKey;
    w.svm.setAccount({ address: addr(fakePool), lamports: 10_000_000n as Lamports, data: new Uint8Array(accData(w.svm, pool.pool)), programAddress: addr(POL_ID), executable: false, space: 320n });
    const notMeteoraBin = Keypair.generate().publicKey;
    w.svm.setAccount({ address: addr(notMeteoraBin), lamports: 10_000_000n as Lamports, data: new Uint8Array(64), programAddress: addr(w.attacker.publicKey), executable: false, space: 64n });

    // A non-canonical token account whose authority is the pool PDA (anyone can create one).
    const decoy = Keypair.generate();
    ok(
      send(
        w.svm,
        [
          SystemProgram.createAccount({ fromPubkey: w.attacker.publicKey, newAccountPubkey: decoy.publicKey, lamports: Number(w.svm.minimumBalanceForRentExemption(BigInt(ACCOUNT_SIZE))), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
          createInitializeAccountInstruction(decoy.publicKey, w.mintX, pool.pool),
        ],
        w.attacker,
        [w.attacker, decoy],
      ),
      "decoy pool-owned token account",
    );

    const spoofs: [string, Overrides, number][] = [
      ["non-canonical pool-owned token account as ATA X", { ataX: decoy.publicKey }, E.INVALID_ATA],
      ["CPI target spoofed to attacker program", { meteora: evilProg }, E.INVALID_CPI_TARGET],
      ["event authority spoofed", { eventAuthority: w.attacker.publicKey }, E.INVALID_EVENT_AUTHORITY],
      ["reserve X swapped for attacker token account", { reserveX: atkX }, E.INVALID_RESERVE],
      ["reserve Y swapped for attacker token account", { reserveY: atkY }, E.INVALID_RESERVE],
      ["pool ATA X swapped for attacker token account", { ataX: atkX }, E.INVALID_ATA],
      ["pool ATA Y swapped for attacker token account", { ataY: atkY }, E.INVALID_ATA],
      ["mint swapped", { mintX: fakeMint.publicKey }, E.INVALID_MINT],
      ["token program spoofed", { tpX: evilProg }, E.INVALID_TOKEN_PROGRAM],
      ["copied pool state at a non-PDA address", { pool: fakePool }, E.INVALID_POOL],
      ["position swapped", { position: Keypair.generate().publicKey }, E.INVALID_POSITION],
    ];
    for (const [label, o, code] of spoofs) reverts(send(w.svm, [repriceIx(w, pool, o)], w.attacker), label, code);
    reverts(send(w.svm, [repriceIx(w, pool, {}, [notMeteoraBin])], w.attacker), "bin array not owned by Meteora", E.INVALID_BIN_ARRAY);
    // Meteora-owned, but a BinArray of another LbPair, or not a BinArray at all.
    const foreignBin = Keypair.generate().publicKey;
    const fb = Buffer.alloc(64);
    BIN_ARRAY_DISC.copy(fb, 0);
    Keypair.generate().publicKey.toBuffer().copy(fb, 24);
    w.svm.setAccount({ address: addr(foreignBin), lamports: 10_000_000n as Lamports, data: new Uint8Array(fb), programAddress: addr(METEORA), executable: false, space: 64n });
    reverts(send(w.svm, [repriceIx(w, pool, {}, [foreignBin])], w.attacker), "bin array of another LbPair", E.INVALID_BIN_ARRAY);
    const noDisc = Keypair.generate().publicKey;
    const nd = Buffer.alloc(64);
    w.lbPair.toBuffer().copy(nd, 24);
    w.svm.setAccount({ address: addr(noDisc), lamports: 10_000_000n as Lamports, data: new Uint8Array(nd), programAddress: addr(METEORA), executable: false, space: 64n });
    reverts(send(w.svm, [repriceIx(w, pool, {}, [noDisc])], w.attacker), "Meteora account that is not a BinArray", E.INVALID_BIN_ARRAY);
    reverts(send(w.svm, [repriceIx(w, pool, {}, [...w.binArrays, ...w.binArrays, w.binArrays[0]!])], w.attacker), "5 bin arrays (max 4)");

    // Gates.
    const fresh = world(0);
    const f = fundAndInit(fresh, { hw: 5, drift: 3, cooldown: 600, maxStep: 5 });
    ok(f.res, "init fresh");
    fresh.setActive(1);
    observeN(fresh, f.pool, 3);
    fresh.warp(0n, 700n);
    reverts(send(fresh.svm, [repriceIx(fresh, f.pool)], fresh.attacker), "drift below trigger", E.DRIFT_NOT_MET);
    fresh.setActive(6);
    observeN(fresh, f.pool, 4);
    ok(send(fresh.svm, [repriceIx(fresh, f.pool)], fresh.attacker), "valid reprice");
    fresh.setActive(12);
    observeN(fresh, f.pool, 4);
    reverts(send(fresh.svm, [repriceIx(fresh, f.pool)], fresh.attacker), "cooldown", E.COOLDOWN);

    // < 98% stranded-liquidity grief on reprice.
    w.setLbByte(816, 1);
    reverts(send(w.svm, [repriceIx(w, pool)], w.attacker), "partial redeploy grief", E.STRANDED);
    w.setLbByte(816, 0);
    ok(send(w.svm, [repriceIx(w, pool)], w.attacker), "honest reprice after all spoofs");

    // S1 in bytecode: nothing ever reached the attacker; pool tokens are only in the position (reserves) or ATAs.
    expect(w.bal(atkX)).toBe(0n);
    expect(w.bal(atkY)).toBe(0n);
    const pos = positionState(w, pool);
    expect(pos.depX + w.bal(pool.ataX)).toBe(1_000_000n);
    expect(pos.depY + w.bal(pool.ataY)).toBe(2_000_000n);
  });
});
