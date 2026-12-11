/**
 * ZAPPOL01 (autonomous LP, zero admin) crank helpers: instruction builders for Observe (Ix 1), CrankReprice
 * (Ix 2, with the roll block) and CompoundFees (Ix 3), and a compute budget sized from a simulation.
 *
 * Compute budget rule: NEVER hardcode a CU limit for a POL crank. A rolling CrankReprice on the real Meteora
 * binary needs 310k-350k CU on typical mainnet pairs and ~814k CU in the worst case (Token-2022, bitmap
 * extension, 4 bin arrays, half-width 34), so a fixed 350k fails exactly when the pool must move. Every crank
 * is simulated first and then sent with
 *   SetComputeUnitLimit           = min(1_400_000, ceil(simulated CU x 1.15))        (fallback 950_000)
 *   SetLoadedAccountsDataSizeLimit = min(64 MiB, ceil(simulated loaded bytes x 1.15)) (omitted if unknown)
 * The loaded-data size counts program accounts too (Meteora's program data alone is 2,229,821 bytes and
 * Token-2022's 1,382,061), so a POL crank loads ~2.4-3.9 MB: a fixed small value such as 131,072 makes every
 * crank fail with MaxLoadedAccountsDataSizeExceeded. Sizing it from the same simulation keeps it tight.
 *
 * ZAPPOL01 is staged, not deployed: pass the program id explicitly.
 */
import BN from "bn.js";
import { deriveBinArray, deriveBinArrayBitmapExtension, deriveEventAuthority } from "@meteora-ag/dlmm";
import {
  AddressLookupTableAccount,
  ComputeBudgetProgram,
  Connection,
  PublicKey,
  SystemProgram,
  SYSVAR_RENT_PUBKEY,
  TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
} from "@solana/web3.js";

export const POL_METEORA_PROGRAM_ID = new PublicKey("LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo");
export const POL_MEMO_PROGRAM_ID = new PublicKey("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
/** sha256 of the staged ZAPPOL01 v1.1 binary (tests/fixtures/zaplabs_pol.so). */
export const ZAPPOL01_STAGED_SHA256 = "4d30ecfd30177d5a40de1eadec4f44cdf2fa1109286ff4cd5c82bf3edee483c2";

export const POL_CU_MAX = 1_400_000;
export const POL_CU_FALLBACK = 950_000;
/** Headroom over the simulated value, in percent (x 1.15). */
export const POL_BUDGET_HEADROOM_PCT = 115;
export const POL_LOADED_DATA_MAX = 64 * 1024 * 1024;

const POSITION_HALF_WIDTH = 34;
const POSITION_WIDTH = 2 * POSITION_HALF_WIDTH + 1;
const BINS_PER_ARRAY = 70;
const MAX_BIN_ARRAYS = 4;

// ---------------------------------------------------------------------------------------------------------
// Compute budget
// ---------------------------------------------------------------------------------------------------------

/** What a simulation reports (RPC `simulateTransaction`: `unitsConsumed`, `loadedAccountsDataSize`). */
export interface PolSimulation {
  err: unknown;
  unitsConsumed: number | null;
  loadedAccountsDataSize: number | null;
  logs: string[] | null;
}

export interface PolComputeBudget {
  units: number;
  /** null: no SetLoadedAccountsDataSizeLimit (the runtime default, 64 MiB, applies). */
  loadedAccountsDataSize: number | null;
  source: "simulated" | "fallback";
}

const withHeadroom = (v: number) => Math.ceil((v * POL_BUDGET_HEADROOM_PCT) / 100);

/**
 * `units = min(1_400_000, ceil(sim x 1.15))`, or 950_000 when there is no usable simulation;
 * `loadedAccountsDataSize = min(64 MiB, ceil(sim x 1.15))`, or null when the RPC did not report it.
 */
export function polComputeBudget(sim: Pick<PolSimulation, "unitsConsumed" | "loadedAccountsDataSize"> | null): PolComputeBudget {
  const cu = sim?.unitsConsumed;
  const loaded = sim?.loadedAccountsDataSize;
  const usable = typeof cu === "number" && Number.isFinite(cu) && cu > 0;
  return {
    units: usable ? Math.min(POL_CU_MAX, withHeadroom(cu)) : POL_CU_FALLBACK,
    loadedAccountsDataSize:
      typeof loaded === "number" && Number.isFinite(loaded) && loaded > 0 ? Math.min(POL_LOADED_DATA_MAX, withHeadroom(loaded)) : null,
    source: usable ? "simulated" : "fallback",
  };
}

/** ComputeBudget instruction 4: SetLoadedAccountsDataSizeLimit(u32). web3.js 1.x has no helper for it. */
export function setLoadedAccountsDataSizeLimitIx(bytes: number): TransactionInstruction {
  if (!Number.isInteger(bytes) || bytes <= 0 || bytes > POL_LOADED_DATA_MAX) throw new Error(`invalid loaded-data limit ${bytes}`);
  const data = Buffer.alloc(5);
  data.writeUInt8(4, 0);
  data.writeUInt32LE(bytes, 1);
  return new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data });
}

export type PolSimulator = (tx: VersionedTransaction) => Promise<PolSimulation>;

/** Simulates through an RPC node (no signature check, the node's latest blockhash). */
export function rpcPolSimulator(connection: Connection): PolSimulator {
  return async (tx) => {
    const r = await connection.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "processed" });
    const v = r.value as typeof r.value & { loadedAccountsDataSize?: number };
    return { err: v.err, unitsConsumed: v.unitsConsumed ?? null, loadedAccountsDataSize: v.loadedAccountsDataSize ?? null, logs: v.logs ?? null };
  };
}

export class PolCrankSimulationError extends Error {
  constructor(
    readonly simErr: unknown,
    readonly logs: string[] | null,
  ) {
    super(`POL crank simulation failed: ${JSON.stringify(simErr)}`);
  }
}

export interface PolCrankTransaction {
  /** Unsigned; sign with the payer and send. */
  tx: VersionedTransaction;
  budget: PolComputeBudget;
  simulation: PolSimulation | null;
}

/**
 * Builds a POL crank transaction with its compute budget sized from a simulation. The simulation runs with
 * the 1.4M maximum and no loaded-data limit, so it measures instead of failing. A simulation that reports a
 * program error throws `PolCrankSimulationError` (the crank would fail on chain too, e.g. cooldown or drift
 * not met); a simulator that is unavailable (throws, or reports no CU) gives the 950_000 CU fallback.
 */
export async function buildPolCrankTransaction(params: {
  payer: PublicKey;
  instructions: TransactionInstruction[];
  recentBlockhash: string;
  priorityFeeMicroLamports: number;
  simulate: PolSimulator;
  lookupTables?: AddressLookupTableAccount[];
}): Promise<PolCrankTransaction> {
  const compile = (budgetIxs: TransactionInstruction[]) =>
    new VersionedTransaction(
      new TransactionMessage({
        payerKey: params.payer,
        recentBlockhash: params.recentBlockhash,
        instructions: [...budgetIxs, ComputeBudgetProgram.setComputeUnitPrice({ microLamports: params.priorityFeeMicroLamports }), ...params.instructions],
      }).compileToV0Message(params.lookupTables ?? []),
    );
  let simulation: PolSimulation | null = null;
  try {
    simulation = await params.simulate(compile([ComputeBudgetProgram.setComputeUnitLimit({ units: POL_CU_MAX })]));
  } catch {
    simulation = null;
  }
  if (simulation && simulation.err) throw new PolCrankSimulationError(simulation.err, simulation.logs);
  const budget = polComputeBudget(simulation);
  const budgetIxs = [ComputeBudgetProgram.setComputeUnitLimit({ units: budget.units })];
  if (budget.loadedAccountsDataSize !== null) budgetIxs.push(setLoadedAccountsDataSizeLimitIx(budget.loadedAccountsDataSize));
  return { tx: compile(budgetIxs), budget, simulation };
}

// ---------------------------------------------------------------------------------------------------------
// Pool state and instruction builders
// ---------------------------------------------------------------------------------------------------------

/** PolPoolPDA (320 bytes; layout documented in program-pol/src/lib.rs). */
export interface PolPoolState {
  lbPair: PublicKey;
  position: PublicKey;
  mintX: PublicKey;
  mintY: PublicKey;
  ataX: PublicKey;
  ataY: PublicKey;
  binHalfWidth: number;
  ewmaBinQ16: bigint;
  /** floor(ewma_bin_q16 / 2^16) */
  ewmaBin: number;
  obsCount: number;
  centerBin: number;
  lastRebalanceTs: bigint;
  cooldownSecs: number;
  genesisPosition: PublicKey;
  positionEpoch: number;
  rentVaultBump: number;
}

export function decodePolPool(data: Uint8Array): PolPoolState {
  const d = Buffer.from(data);
  if (d.length !== 320 || d.subarray(0, 8).toString("latin1") !== "ZAPPOL01") throw new Error("not a ZAPPOL01 pool account");
  const key = (o: number) => new PublicKey(d.subarray(o, o + 32));
  const q = d.readBigInt64LE(224);
  return {
    lbPair: key(8),
    position: key(40),
    mintX: key(72),
    mintY: key(104),
    ataX: key(136),
    ataY: key(168),
    binHalfWidth: d.readUInt8(201),
    cooldownSecs: d.readUInt32LE(204),
    ewmaBinQ16: q,
    ewmaBin: Number(q >> 16n),
    obsCount: d.readUInt32LE(240),
    centerBin: d.readInt32LE(244),
    lastRebalanceTs: d.readBigInt64LE(256),
    genesisPosition: key(280),
    positionEpoch: d.readUInt32LE(312),
    rentVaultBump: d.readUInt8(316),
  };
}

/** Lower and upper bin of a Meteora PositionV2 (offsets 7912 / 7916). */
export function positionEnvelope(data: Uint8Array): [number, number] {
  const d = Buffer.from(data);
  if (d.length < 7920) throw new Error("not a Meteora position");
  return [d.readInt32LE(7912), d.readInt32LE(7916)];
}

export const polBinArrayIndex = (bin: number) => Math.floor(bin / BINS_PER_ARRAY);

export function polRentVault(programId: PublicKey, pool: PublicKey): PublicKey {
  return PublicKey.findProgramAddressSync([Buffer.from("zappol_rent"), pool.toBuffer()], programId)[0];
}
export function polBase(programId: PublicKey, pool: PublicKey, epoch: number): PublicKey {
  const ep = Buffer.alloc(4);
  ep.writeUInt32LE(epoch);
  return PublicKey.findProgramAddressSync([Buffer.from("zappol_base"), pool.toBuffer(), ep], programId)[0];
}
/** Meteora's position PDA for (lb_pair, base, lower, width 69). */
export function polPositionPda(lbPair: PublicKey, base: PublicKey, lower: number): PublicKey {
  const lo = Buffer.alloc(4);
  lo.writeInt32LE(lower);
  const wd = Buffer.alloc(4);
  wd.writeInt32LE(POSITION_WIDTH);
  return PublicKey.findProgramAddressSync([Buffer.from("position"), lbPair.toBuffer(), base.toBuffer(), lo, wd], POL_METEORA_PROGRAM_ID)[0];
}

/** Everything a crank needs besides the pool: read from chain by `loadPolCrankContext`. */
export interface PolCrankContext {
  programId: PublicKey;
  pool: PublicKey;
  state: PolPoolState;
  /** Envelope of the current position. */
  envelope: [number, number];
  reserveX: PublicKey;
  reserveY: PublicKey;
  tokenProgramX: PublicKey;
  tokenProgramY: PublicKey;
  /** The BinArrayBitmapExtension PDA if the pair has one, else the Meteora id (Anchor's None). */
  bitmap: PublicKey;
}

export function polCommonAccounts(ctx: PolCrankContext, position: PublicKey) {
  const s = ctx.state;
  const m = (pubkey: PublicKey, isWritable: boolean) => ({ pubkey, isSigner: false, isWritable });
  return [
    m(ctx.pool, true),
    m(s.lbPair, true),
    m(position, true),
    m(ctx.bitmap, !ctx.bitmap.equals(POL_METEORA_PROGRAM_ID)),
    m(s.mintX, false),
    m(s.mintY, false),
    m(s.ataX, true),
    m(s.ataY, true),
    m(ctx.reserveX, true),
    m(ctx.reserveY, true),
    m(ctx.tokenProgramX, false),
    m(ctx.tokenProgramY, false),
    m(POL_MEMO_PROGRAM_ID, false),
    m(deriveEventAuthority(POL_METEORA_PROGRAM_ID)[0], false),
    m(POL_METEORA_PROGRAM_ID, false),
  ];
}

function binArrays(lbPair: PublicKey, ranges: [number, number][]): PublicKey[] {
  const idx = new Set<number>();
  for (const [lo, hi] of ranges) for (let i = polBinArrayIndex(lo); i <= polBinArrayIndex(hi); i++) idx.add(i);
  return [...idx].sort((a, b) => a - b).map((i) => deriveBinArray(lbPair, new BN(i), POL_METEORA_PROGRAM_ID)[0]);
}

/** Ix 1 Observe (permissionless): pool(w), lb_pair. */
export function buildPolObserveIx(programId: PublicKey, pool: PublicKey, lbPair: PublicKey): TransactionInstruction {
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: pool, isSigner: false, isWritable: true },
      { pubkey: lbPair, isSigner: false, isWritable: false },
    ],
    data: Buffer.from([1]),
  });
}

export interface PolRepricePlan {
  /** Target liquidity range `[e - hw, e + hw]`. */
  target: [number, number];
  /** True when the target does not fit the current position: the crank closes it and opens a new one. */
  roll: boolean;
  newPosition: PublicKey;
  newLower: number;
  base: PublicKey;
  binArrays: PublicKey[];
}

/** The plan ZAPPOL01's `plan_reprice` will compute, from the pool's public state (gates are checked on chain). */
export function planPolReprice(ctx: PolCrankContext): PolRepricePlan {
  const s = ctx.state;
  const hw = s.binHalfWidth;
  const target: [number, number] = [s.ewmaBin - hw, s.ewmaBin + hw];
  const [lo, hi] = ctx.envelope;
  const roll = !(target[0] >= lo && target[1] <= hi);
  const base = polBase(ctx.programId, ctx.pool, s.positionEpoch + 1);
  const newLower = s.ewmaBin - POSITION_HALF_WIDTH;
  const arrays = binArrays(s.lbPair, [ctx.envelope, target]);
  if (arrays.length > MAX_BIN_ARRAYS) throw new Error(`reprice needs ${arrays.length} bin arrays (max ${MAX_BIN_ARRAYS})`);
  return { target, roll, newPosition: polPositionPda(s.lbPair, base, newLower), newLower, base, binArrays: arrays };
}

/**
 * Ix 2 CrankReprice (permissionless): common block, roll block (rent vault, next epoch's base, next position,
 * system program, rent sysvar; always passed, used only when the plan rolls), then 1..=4 bin arrays covering
 * the current position and the target. The bin arrays must exist (Meteora `initialize_bin_array` is
 * permissionless; create any that are missing first).
 */
export function buildPolRepriceIx(ctx: PolCrankContext): { ix: TransactionInstruction; plan: PolRepricePlan } {
  const plan = planPolReprice(ctx);
  const m = (pubkey: PublicKey, isWritable: boolean) => ({ pubkey, isSigner: false, isWritable });
  const ix = new TransactionInstruction({
    programId: ctx.programId,
    keys: [
      ...polCommonAccounts(ctx, ctx.state.position),
      m(polRentVault(ctx.programId, ctx.pool), true),
      m(plan.base, false),
      m(plan.newPosition, true),
      m(SystemProgram.programId, false),
      m(SYSVAR_RENT_PUBKEY, false),
      ...plan.binArrays.map((b) => m(b, true)),
    ],
    data: Buffer.from([2]),
  });
  return { ix, plan };
}

/** Ix 3 CompoundFees (permissionless): common block, then the bin arrays of the current position. */
export function buildPolCompoundIx(ctx: PolCrankContext): TransactionInstruction {
  return new TransactionInstruction({
    programId: ctx.programId,
    keys: [...polCommonAccounts(ctx, ctx.state.position), ...binArrays(ctx.state.lbPair, [ctx.envelope]).map((pubkey) => ({ pubkey, isSigner: false, isWritable: true }))],
    data: Buffer.from([3]),
  });
}

/** Account reader: `Connection.getMultipleAccountsInfo` or any equivalent (e.g. a test VM). */
export type PolAccountReader = (keys: PublicKey[]) => Promise<({ owner: PublicKey; data: Uint8Array } | null)[]>;

export function connectionPolReader(connection: Connection): PolAccountReader {
  return async (keys) => (await connection.getMultipleAccountsInfo(keys, "confirmed")).map((a) => (a ? { owner: a.owner, data: a.data } : null));
}

/** Reads the pool, its LbPair, position, mints and bitmap extension, and assembles the crank context. */
export async function loadPolCrankContext(read: PolAccountReader, programId: PublicKey, pool: PublicKey): Promise<PolCrankContext> {
  const [poolAcc] = await read([pool]);
  if (!poolAcc || !poolAcc.owner.equals(programId)) throw new Error("pool account missing or not owned by ZAPPOL01");
  const state = decodePolPool(poolAcc.data);
  const ext = deriveBinArrayBitmapExtension(state.lbPair, POL_METEORA_PROGRAM_ID)[0];
  const [lb, pos, mx, my, extAcc] = await read([state.lbPair, state.position, state.mintX, state.mintY, ext]);
  if (!lb || !pos || !mx || !my) throw new Error("LbPair, position or mint missing");
  const l = Buffer.from(lb.data);
  return {
    programId,
    pool,
    state,
    envelope: positionEnvelope(pos.data),
    reserveX: new PublicKey(l.subarray(152, 184)),
    reserveY: new PublicKey(l.subarray(184, 216)),
    tokenProgramX: mx.owner,
    tokenProgramY: my.owner,
    bitmap: extAcc ? ext : POL_METEORA_PROGRAM_ID,
  };
}
