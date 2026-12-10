/**
 * ZapLabs Permissionless Crank SDK (`ZAPCRANK01` — `sBPFv3`)
 * Zero dependency on any ZapLabs backend or API: scans `VaultSpecPDA` (`ZAPCRK01`, 216B) accounts
 * directly on Solana RPC and submits rule-verified `Ix 1: PermissionlessCrank` transactions
 * (including `PositionV2` 69-bin envelope clamping, atomic `SPLIT_DUAL` for mixed `askShape != bidShape`,
 * anti-grief >=98% balance deployment, and `Ix 2: CloseVaultSpec` rent reclaim).
 */
import DLMM, { StrategyType } from "@meteora-ag/dlmm";
import {
  ASSOCIATED_TOKEN_PROGRAM_ID,
  TOKEN_2022_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";
import {
  AddressLookupTableAccount,
  ComputeBudgetProgram,
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
} from "@solana/web3.js";
import BN from "bn.js";
import bs58 from "bs58";
import {
  MAX_BIN_SLIPPAGE_ALLOWED,
  METEORA_DLMM_PROGRAM_ID,
  STATUS_OPEN,
  WSOL_MINT,
  ZAPLABS_PROTOCOL_ALT,
  ZAPLABS_VAULT_PROGRAM_ID,
  decodePositionVault,
  deriveConfigPda,
} from "./vault.js";

export const SPEC_PDA_DISC = Buffer.from("ZAPCRK01", "ascii");
export const SPEC_PDA_SIZE = 216;
export const LB_PAIR_DISC = Buffer.from([0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d]);
export const POSITION_V2_DISC = Buffer.from([117, 176, 212, 199, 245, 180, 133, 182]);

const DISC_ADD_LIQ_V1 = Buffer.from([7, 3, 150, 127, 148, 40, 61, 200]);
const DISC_ADD_LIQ_V2 = Buffer.from([3, 221, 149, 218, 111, 141, 118, 213]);
const DISC_REMOVE_RANGE_V1 = Buffer.from([26, 82, 102, 152, 240, 74, 105, 26]);
const DISC_REMOVE_RANGE_V2 = Buffer.from([204, 2, 195, 145, 53, 145, 145, 205]);
const DISC_REMOVE_ALL = Buffer.from([10, 51, 61, 35, 112, 105, 24, 85]);
const DISC_INIT_BIN_ARRAY = Buffer.from([35, 86, 19, 185, 78, 212, 75, 211]);
const DISC_INIT_BITMAP_EXT = Buffer.from([47, 157, 226, 180, 12, 240, 33, 71]);

function hasDisc(ix: TransactionInstruction, ...discs: Buffer[]): boolean {
  if (ix.data.length < 8) return false;
  const d = Buffer.from(ix.data.subarray(0, 8));
  return discs.some((target) => d.equals(target));
}

function rewriteAllowlistedSetupIx(
  ix: TransactionInstruction,
  vaultPda: PublicKey,
  cranker: PublicKey
): TransactionInstruction | null {
  // P2-H1 FIX (FAIL-CLOSED ALLOWLIST): ONLY permit Meteora bin-array/bitmap init & ATA creation!
  // Strictly drops SystemProgram.transfer (wrapSOL), TokenProgram.syncNative, TokenProgram.closeAccount
  // (unwrapSOL), and ComputeBudgetProgram so cranker SOL can NEVER be drained into the vault!
  if (
    ix.programId.equals(METEORA_DLMM_PROGRAM_ID) &&
    (hasDisc(ix, DISC_INIT_BIN_ARRAY) || hasDisc(ix, DISC_INIT_BITMAP_EXT))
  ) {
    return new TransactionInstruction({
      programId: ix.programId,
      keys: ix.keys.map((k) =>
        k.pubkey.equals(vaultPda)
          ? { pubkey: cranker, isSigner: true, isWritable: true }
          : k
      ),
      data: ix.data,
    });
  }
  if (ix.programId.equals(ASSOCIATED_TOKEN_PROGRAM_ID)) {
    if (ix.keys.length > 0 && ix.keys[0]!.pubkey.equals(vaultPda)) {
      return new TransactionInstruction({
        programId: ix.programId,
        keys: [
          { pubkey: cranker, isSigner: true, isWritable: true },
          ...ix.keys.slice(1),
        ],
        data: ix.data,
      });
    }
    return ix;
  }
  return null;
}

export interface DecodedVaultSpecPda {
  specPda: PublicKey;
  vaultPda: PublicKey;
  owner: PublicKey;
  lbPair: PublicKey;
  zapSpec48: Buffer;
  askMinOffset: number;
  askMaxOffset: number;
  askShape: number; // 0=NONE, 1=SPOT, 2=CURVE, 3=BID_ASK
  bidMinOffset: number;
  bidMaxOffset: number;
  bidShape: number;
  costFloorLocked: boolean;
  triggerDriftBins: number;
  cooldownSec: number;
  maxSlippageBps: number;
  costBasisBin: number;
  lastCenterBin: number;
  lastRebalanceTs: number;
  isTokenX: boolean;
  bump: number;
  rentPayer: PublicKey;
}

export interface CrankCandidate {
  spec: DecodedVaultSpecPda;
  positionPubkey: PublicKey;
  tokenMint: PublicKey;
  posLowerBinId: number;
  posUpperBinId: number;
  activeBinId: number;
  binStep: number;
  driftBins: number;
  elapsedSec: number;
  eligible: boolean;
  skipReason?: string;
}

export function deriveCrankSignerPda(crankProgramId: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([Buffer.from("crank_signer")], crankProgramId);
}

export function deriveVaultSpecPda(
  vaultPda: PublicKey,
  crankProgramId: PublicKey
): [PublicKey, number] {
  return PublicKey.findProgramAddressSync(
    [Buffer.from("spec"), vaultPda.toBuffer()],
    crankProgramId
  );
}

export function decodeVaultSpecAccount(
  specPda: PublicKey,
  data: Uint8Array
): DecodedVaultSpecPda | null {
  const b = Buffer.from(data);
  if (b.length < SPEC_PDA_SIZE || !b.subarray(0, 8).equals(SPEC_PDA_DISC)) {
    return null;
  }
  const zapSpec48 = Buffer.from(b.subarray(104, 152));
  return {
    specPda,
    vaultPda: new PublicKey(b.subarray(8, 40)),
    owner: new PublicKey(b.subarray(40, 72)),
    lbPair: new PublicKey(b.subarray(72, 104)),
    zapSpec48,
    askMinOffset: zapSpec48.readInt16LE(12),
    askMaxOffset: zapSpec48.readInt16LE(14),
    askShape: zapSpec48[16] ?? 0,
    bidMinOffset: zapSpec48.readInt16LE(17),
    bidMaxOffset: zapSpec48.readInt16LE(19),
    bidShape: zapSpec48[21] ?? 0,
    costFloorLocked: ((zapSpec48[22] ?? 0) & 1) !== 0,
    triggerDriftBins: b.readUInt16LE(152),
    cooldownSec: b.readUInt32LE(154),
    maxSlippageBps: b.readUInt16LE(158),
    costBasisBin: b.readInt32LE(160),
    lastCenterBin: b.readInt32LE(164),
    lastRebalanceTs: Number(b.readBigInt64LE(168)),
    isTokenX: b[176] === 1,
    bump: b[177] ?? 0,
    rentPayer: new PublicKey(b.subarray(184, 216)),
  };
}

/**
 * Computes exact deterministic `[minBinId, maxBinId]` matching `ZAPCRANK01` on-chain BPF verification,
 * including `cost_basis_bin` floor and `PositionV2` `[posLowerBinId, posUpperBinId]` 69-bin clamping.
 */
export function computeDeterministicCrankRange(params: {
  spec: DecodedVaultSpecPda;
  activeBinId: number;
  sideMode: 1 | 2 | 3;
  posLowerBinId?: number;
  posUpperBinId?: number;
}): { minBinId: number; maxBinId: number; shapeCode: number } | null {
  const { spec, activeBinId, sideMode } = params;
  const posLower = params.posLowerBinId ?? -2_147_483_648;
  const posUpper = params.posUpperBinId ?? 2_147_483_647;
  if (posLower > posUpper) return null;

  if (sideMode === 1) {
    if (spec.askShape === 0) return null;
    if (spec.isTokenX) {
      const rawMin = activeBinId + spec.askMinOffset;
      const rawMax = activeBinId + spec.askMaxOffset;
      const floorMin = spec.costFloorLocked ? Math.max(rawMin, spec.costBasisBin) : rawMin;
      if (floorMin > rawMax) return null;
      const minBin = Math.max(posLower, floorMin);
      const maxBin = Math.min(posUpper, rawMax);
      if (minBin > maxBin) return null;
      return { minBinId: minBin, maxBinId: maxBin, shapeCode: spec.askShape };
    }
    const rawMin = activeBinId - spec.askMaxOffset;
    const rawMax = activeBinId - spec.askMinOffset;
    const ceilMax = spec.costFloorLocked ? Math.min(rawMax, spec.costBasisBin) : rawMax;
    if (rawMin > ceilMax) return null;
    const minBin = Math.max(posLower, rawMin);
    const maxBin = Math.min(posUpper, ceilMax);
    if (minBin > maxBin) return null;
    return { minBinId: minBin, maxBinId: maxBin, shapeCode: spec.askShape };
  }

  if (sideMode === 2) {
    if (spec.bidShape === 0) return null;
    const rawMin = spec.isTokenX
      ? activeBinId + spec.bidMinOffset
      : activeBinId - spec.bidMaxOffset;
    const rawMax = spec.isTokenX
      ? activeBinId + spec.bidMaxOffset
      : activeBinId - spec.bidMinOffset;
    const minBin = Math.max(posLower, rawMin);
    const maxBin = Math.min(posUpper, rawMax);
    if (minBin > maxBin) return null;
    return { minBinId: minBin, maxBinId: maxBin, shapeCode: spec.bidShape };
  }

  if (spec.askShape === 0 || spec.bidShape === 0 || spec.askShape !== spec.bidShape) {
    return null;
  }
  if (spec.isTokenX) {
    const rawMin = activeBinId + spec.bidMinOffset;
    const rawMax = activeBinId + spec.askMaxOffset;
    const floorMin = spec.costFloorLocked ? Math.max(rawMin, spec.costBasisBin) : rawMin;
    if (floorMin > rawMax) return null;
    const minBin = Math.max(posLower, floorMin);
    const maxBin = Math.min(posUpper, rawMax);
    if (minBin > maxBin) return null;
    return { minBinId: minBin, maxBinId: maxBin, shapeCode: spec.askShape };
  }
  const rawMin = activeBinId - spec.askMaxOffset;
  const rawMax = activeBinId - spec.bidMinOffset;
  const ceilMax = spec.costFloorLocked ? Math.min(rawMax, spec.costBasisBin) : rawMax;
  if (rawMin > ceilMax) return null;
  const minBin = Math.max(posLower, rawMin);
  const maxBin = Math.min(posUpper, ceilMax);
  if (minBin > maxBin) return null;
  return { minBinId: minBin, maxBinId: maxBin, shapeCode: spec.askShape };
}

/** Ix 0: RegisterVaultSpec */
export function buildRegisterVaultSpecIx(params: {
  crankProgramId: PublicKey;
  payer: PublicKey;
  registrar: PublicKey;
  vaultPda: PublicKey;
  lbPair: PublicKey;
  zapSpec48: Buffer;
  triggerDriftBins: number;
  cooldownSec: number;
  maxSlippageBps: number;
  costBasisBin: number;
  initialCenterBin: number;
  vaultProgramId?: PublicKey;
}): TransactionInstruction {
  const vaultProg = params.vaultProgramId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const [zapposConfigPda] = deriveConfigPda(vaultProg);
  const [vaultSpecPda] = deriveVaultSpecPda(params.vaultPda, params.crankProgramId);
  const data = Buffer.alloc(1 + 64);
  data.writeUInt8(0, 0);
  params.zapSpec48.copy(data, 1);
  data.writeUInt16LE(params.triggerDriftBins, 49);
  data.writeUInt32LE(params.cooldownSec, 51);
  data.writeUInt16LE(params.maxSlippageBps, 55);
  data.writeInt32LE(params.costBasisBin, 57);
  data.writeInt32LE(params.initialCenterBin, 61);

  return new TransactionInstruction({
    programId: params.crankProgramId,
    keys: [
      { pubkey: params.payer, isSigner: true, isWritable: true },
      { pubkey: params.registrar, isSigner: true, isWritable: false },
      { pubkey: zapposConfigPda, isSigner: false, isWritable: false },
      { pubkey: params.vaultPda, isSigner: false, isWritable: false },
      { pubkey: params.lbPair, isSigner: false, isWritable: false },
      { pubkey: vaultSpecPda, isSigner: false, isWritable: true },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ],
    data,
  });
}

/** Ix 2: CloseVaultSpec (returns rent strictly to original `rentPayer`) */
export function buildCloseVaultSpecIx(params: {
  crankProgramId: PublicKey;
  caller: PublicKey;
  vaultPda: PublicKey;
  rentPayer: PublicKey;
}): TransactionInstruction {
  const [vaultSpecPda] = deriveVaultSpecPda(params.vaultPda, params.crankProgramId);
  return new TransactionInstruction({
    programId: params.crankProgramId,
    keys: [
      { pubkey: params.caller, isSigner: true, isWritable: false },
      { pubkey: vaultSpecPda, isSigner: false, isWritable: true },
      { pubkey: params.vaultPda, isSigner: false, isWritable: false },
      { pubkey: params.rentPayer, isSigner: false, isWritable: true },
    ],
    data: Buffer.from([2]),
  });
}

/** Ix 1: PermissionlessCrank (supports single-side 1/2, combined DUAL 3, and atomic SPLIT_DUAL 4) */
export function buildPermissionlessCrankIx(params: {
  crankProgramId: PublicKey;
  cranker: PublicKey;
  vaultPda: PublicKey;
  lbPair: PublicKey;
  sideMode: 1 | 2 | 3 | 4;
  removeIx?: TransactionInstruction | null;
  addIx: TransactionInstruction;
  add2Ix?: TransactionInstruction | null;
  vaultProgramId?: PublicKey;
}): TransactionInstruction {
  const vaultProg = params.vaultProgramId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const [vaultSpecPda] = deriveVaultSpecPda(params.vaultPda, params.crankProgramId);
  const [crankSigner] = deriveCrankSignerPda(params.crankProgramId);
  const [zapposConfigPda] = deriveConfigPda(vaultProg);

  const mapKey = (k: { pubkey: PublicKey; isWritable: boolean; isSigner: boolean }) => ({
    pubkey: k.pubkey,
    isWritable: k.isWritable,
    isSigner: k.pubkey.equals(params.vaultPda) ? false : k.isSigner,
  });

  const remKeys = (params.removeIx?.keys ?? []).map(mapKey);
  const add1Keys = params.addIx.keys.map(mapKey);
  const add2Keys = (params.add2Ix?.keys ?? []).map(mapKey);

  const remData = params.removeIx ? Buffer.from(params.removeIx.data) : Buffer.alloc(0);
  const add1Data = Buffer.from(params.addIx.data);
  const add2Data = params.add2Ix ? Buffer.from(params.add2Ix.data) : Buffer.alloc(0);

  const data = Buffer.alloc(1 + 9 + remData.length + add1Data.length + add2Data.length);
  data.writeUInt8(1, 0);
  data.writeUInt8(params.sideMode, 1);
  data.writeUInt8(remKeys.length, 2);
  data.writeUInt8(add1Keys.length, 3);
  data.writeUInt16LE(remData.length, 4);
  data.writeUInt16LE(add1Data.length, 6);
  data.writeUInt16LE(add2Data.length, 8);
  remData.copy(data, 10);
  add1Data.copy(data, 10 + remData.length);
  add2Data.copy(data, 10 + remData.length + add1Data.length);

  return new TransactionInstruction({
    programId: params.crankProgramId,
    keys: [
      { pubkey: params.cranker, isSigner: true, isWritable: true },
      { pubkey: vaultSpecPda, isSigner: false, isWritable: true },
      { pubkey: crankSigner, isSigner: false, isWritable: false },
      { pubkey: vaultProg, isSigner: false, isWritable: false },
      { pubkey: zapposConfigPda, isSigner: false, isWritable: false },
      { pubkey: params.vaultPda, isSigner: false, isWritable: true },
      { pubkey: params.lbPair, isSigner: false, isWritable: false },
      { pubkey: METEORA_DLMM_PROGRAM_ID, isSigner: false, isWritable: false },
      ...remKeys,
      ...add1Keys,
      ...add2Keys,
    ],
    data,
  });
}

/**
 * Scans all on-chain `ZAPCRK01` `VaultSpecPDA` accounts directly via Solana RPC (zero ZapLabs API!).
 */
export async function scanCrankableVaults(
  connection: Connection,
  crankProgramId: PublicKey
): Promise<CrankCandidate[]> {
  const accounts = await connection.getProgramAccounts(crankProgramId, {
    commitment: "confirmed",
    filters: [
      { dataSize: SPEC_PDA_SIZE },
      { memcmp: { offset: 0, bytes: bs58.encode(SPEC_PDA_DISC) } },
    ],
  });
  const specs = accounts
    .map((a) => decodeVaultSpecAccount(a.pubkey, a.account.data))
    .filter((s): s is DecodedVaultSpecPda => s !== null);
  if (specs.length === 0) return [];

  const nowSec = Math.floor(Date.now() / 1000);
  const out: CrankCandidate[] = [];

  for (let i = 0; i < specs.length; i += 50) {
    const chunk = specs.slice(i, i + 50);
    const [vaultAccs, lbAccs] = await Promise.all([
      connection.getMultipleAccountsInfo(
        chunk.map((s) => s.vaultPda),
        "confirmed"
      ),
      connection.getMultipleAccountsInfo(
        chunk.map((s) => s.lbPair),
        "confirmed"
      ),
    ]);

    const decodedVaults = vaultAccs.map((v) => (v ? decodePositionVault(v.data) : null));
    const posKeys = decodedVaults.map((v) => v?.position ?? PublicKey.default);
    const posAccs = await connection.getMultipleAccountsInfo(posKeys, "confirmed");

    for (let j = 0; j < chunk.length; j++) {
      const spec = chunk[j]!;
      const decodedVault = decodedVaults[j];
      const lpAcc = lbAccs[j];
      const posAcc = posAccs[j];
      if (!decodedVault || !lpAcc || lpAcc.data.length < 82) continue;

      const activeBinId = Buffer.from(lpAcc.data).readInt32LE(76);
      const binStep = Buffer.from(lpAcc.data).readUInt16LE(80);
      const driftBins = Math.abs(activeBinId - spec.lastCenterBin);
      const elapsedSec = Math.max(0, nowSec - spec.lastRebalanceTs);

      let posLowerBinId = 0;
      let posUpperBinId = -1;
      const validPos =
        posAcc &&
        posAcc.data.length >= 7944 &&
        Buffer.from(posAcc.data).subarray(0, 8).equals(POSITION_V2_DISC);
      if (validPos) {
        const pb = Buffer.from(posAcc.data);
        posLowerBinId = pb.readInt32LE(7912);
        posUpperBinId = pb.readInt32LE(7916);
      }

      let skipReason: string | undefined;
      if (decodedVault.status !== STATUS_OPEN) skipReason = "vault closed";
      else if (decodedVault.ownerLocked) skipReason = "owner_locked=1 (sovereign)";
      else if (!validPos) skipReason = "PositionV2 missing";
      else if (driftBins < spec.triggerDriftBins)
        skipReason = `drift ${driftBins} < ${spec.triggerDriftBins}`;
      else if (elapsedSec < spec.cooldownSec)
        skipReason = `cooldown ${elapsedSec}s < ${spec.cooldownSec}s`;

      out.push({
        spec,
        positionPubkey: decodedVault.position,
        tokenMint: decodedVault.tokenMint,
        posLowerBinId,
        posUpperBinId,
        activeBinId,
        binStep,
        driftBins,
        elapsedSec,
        eligible: !skipReason,
        skipReason,
      });
    }
  }
  return out;
}

function shapeCodeToMeteoraStrategy(code: number): StrategyType {
  if (code === 2) return StrategyType.Curve;
  if (code === 3) return StrategyType.BidAsk;
  return StrategyType.Spot;
}

function clampAddIxSlippageAndActiveId(
  ix: TransactionInstruction,
  activeBinId: number,
  maxAllowedSlipBins: number
): TransactionInstruction {
  const buf = Buffer.from(ix.data);
  if (buf.length >= 41) {
    // Anchor ix active_id strictly to live LbPair.active_id & prevent IEEE-754 ceil +1 overshoot!
    buf.writeInt32LE(activeBinId, 24);
    const curSlip = buf.readInt32LE(28);
    if (curSlip < 0 || curSlip > maxAllowedSlipBins) {
      buf.writeInt32LE(Math.max(1, maxAllowedSlipBins), 28);
    }
  }
  return new TransactionInstruction({
    programId: ix.programId,
    keys: ix.keys,
    data: buf,
  });
}

/**
 * Executes a permissionless rule-verified rebalance transaction for an eligible `CrankCandidate`.
 */
export async function executePermissionlessCrank(params: {
  connection: Connection;
  cranker: Keypair;
  crankProgramId: PublicKey;
  candidate: CrankCandidate;
  altAddress?: PublicKey;
  dryRun?: boolean;
}): Promise<{
  signature: string | null;
  vaultPda: string;
  sideMode: 1 | 2 | 3 | 4;
  minBinId: number;
  maxBinId: number;
  byteLength: number;
}> {
  const { connection, cranker, crankProgramId, candidate } = params;
  const dlmm = await DLMM.create(connection, candidate.spec.lbPair);
  const posState = await dlmm.getPosition(candidate.positionPubkey);
  const activeBinId = dlmm.lbPair.activeId;
  const posLower = posState.positionData.lowerBinId;
  const posUpper = posState.positionData.upperBinId;

  const mintInfo = await connection.getAccountInfo(candidate.tokenMint, "confirmed");
  const tokProg =
    mintInfo && mintInfo.owner.equals(TOKEN_2022_PROGRAM_ID)
      ? TOKEN_2022_PROGRAM_ID
      : TOKEN_PROGRAM_ID;
  const vaultTokAta = getAssociatedTokenAddressSync(
    candidate.tokenMint,
    candidate.spec.vaultPda,
    true,
    tokProg
  );
  const vaultWsolAta = getAssociatedTokenAddressSync(
    WSOL_MINT,
    candidate.spec.vaultPda,
    true,
    TOKEN_PROGRAM_ID
  );

  // Sum existing position + ATA balances to determine deployable side(s)
  const posX = BigInt(posState.positionData.totalXAmount.toString());
  const posY = BigInt(posState.positionData.totalYAmount.toString());
  const posTok = candidate.spec.isTokenX ? posX : posY;
  const posSol = candidate.spec.isTokenX ? posY : posX;

  const [tokAcc, wsolAcc] = await connection.getMultipleAccountsInfo(
    [vaultTokAta, vaultWsolAta],
    "confirmed"
  );
  const ataTok = tokAcc && tokAcc.data.length >= 72 ? Buffer.from(tokAcc.data).readBigUInt64LE(64) : 0n;
  const ataWsol = wsolAcc && wsolAcc.data.length >= 72 ? Buffer.from(wsolAcc.data).readBigUInt64LE(64) : 0n;

  const totalTok = posTok + ataTok;
  const totalSol = posSol + ataWsol;

  const askRange = computeDeterministicCrankRange({
    spec: candidate.spec,
    activeBinId,
    sideMode: 1,
    posLowerBinId: posLower,
    posUpperBinId: posUpper,
  });
  const bidRange = computeDeterministicCrankRange({
    spec: candidate.spec,
    activeBinId,
    sideMode: 2,
    posLowerBinId: posLower,
    posUpperBinId: posUpper,
  });
  const dualRange = computeDeterministicCrankRange({
    spec: candidate.spec,
    activeBinId,
    sideMode: 3,
    posLowerBinId: posLower,
    posUpperBinId: posUpper,
  });

  let sideMode: 1 | 2 | 3 | 4;
  // M-2 FIX: Only choose combined DUAL (sideMode=3) when dualRange actually straddles activeBinId!
  const dualStraddlesActive =
    dualRange !== null &&
    dualRange.minBinId <= activeBinId &&
    dualRange.maxBinId >= activeBinId;
  if (totalTok > 0n && totalSol > 0n && askRange && bidRange) {
    sideMode = dualStraddlesActive ? 3 : 4;
  } else if (totalTok > 0n && askRange) {
    sideMode = 1;
  } else if (totalSol > 0n && bidRange) {
    sideMode = 2;
  } else {
    throw new Error(
      `No deployable ZAPSPEC1 range inside PositionV2 [${posLower}..${posUpper}] at activeBin=${activeBinId}`
    );
  }

  // Build RemoveLiquidity instruction (H-3 FIX: on single-sided rebalances, NEVER remove opposite-side bins
  // even when cost_floor_locked or envelope clamping temporarily sets the opposite range to null!)
  let removeIx: TransactionInstruction | null = null;
  const setupIxs: TransactionInstruction[] = [];
  const seenSetupKeys = new Set<string>();
  const pushSetupIx = (ix: TransactionInstruction) => {
    const rewritten = rewriteAllowlistedSetupIx(ix, candidate.spec.vaultPda, cranker.publicKey);
    if (!rewritten) return;
    const key = `${rewritten.programId.toBase58()}:${Buffer.from(rewritten.data).toString("hex")}:${rewritten.keys.map((k) => k.pubkey.toBase58()).join(",")}`;
    if (!seenSetupKeys.has(key)) {
      seenSetupKeys.add(key);
      setupIxs.push(rewritten);
    }
  };

  let remFrom = posLower;
  let remTo = posUpper;
  let shouldRemove = posX > 0n || posY > 0n;

  if (sideMode === 1 && posSol > 0n) {
    if (candidate.spec.isTokenX) {
      remFrom = Math.max(posLower, activeBinId + 1);
      remTo = posUpper;
    } else {
      remFrom = posLower;
      remTo = Math.min(posUpper, activeBinId - 1);
    }
    shouldRemove = posTok > 0n && remFrom <= remTo;
  } else if (sideMode === 2 && posTok > 0n) {
    if (candidate.spec.isTokenX) {
      remFrom = posLower;
      remTo = Math.min(posUpper, activeBinId - 1);
    } else {
      remFrom = Math.max(posLower, activeBinId + 1);
      remTo = posUpper;
    }
    shouldRemove = posSol > 0n && remFrom <= remTo;
  }

  if (shouldRemove) {
    const remTxs = await dlmm.removeLiquidity({
      position: candidate.positionPubkey,
      user: candidate.spec.vaultPda,
      fromBinId: remFrom,
      toBinId: remTo,
      bps: new BN(10_000),
      shouldClaimAndClose: false,
      skipUnwrapSOL: true,
    });
    const list = Array.isArray(remTxs) ? remTxs : [remTxs];
    for (const tx of list) {
      for (const ix of tx.instructions) {
        if (
          !removeIx &&
          ix.programId.equals(METEORA_DLMM_PROGRAM_ID) &&
          hasDisc(ix, DISC_REMOVE_RANGE_V1, DISC_REMOVE_RANGE_V2, DISC_REMOVE_ALL)
        ) {
          removeIx = ix;
        } else if (!ix.programId.equals(METEORA_DLMM_PROGRAM_ID)) {
          pushSetupIx(ix);
        }
      }
    }
  }

  // L-1 FIX: Deploy 99.85% for balances >= 50 (or 100% for dust < 50 where BPF min_required_deploy === avail)
  const depTok = totalTok >= 50n ? (totalTok * 9985n) / 10_000n : totalTok;
  const depSol = totalSol >= 50n ? (totalSol * 9985n) / 10_000n : totalSol;
  // M-4 FIX: Cap maxSlipBins to ZAPPOS01's MAX_BIN_SLIPPAGE_ALLOWED (100)
  const maxSlipBins = Math.min(
    MAX_BIN_SLIPPAGE_ALLOWED,
    Math.max(1, Math.ceil(candidate.spec.maxSlippageBps / Math.max(1, candidate.binStep)))
  );
  const slippagePct = Math.max(0.01, (maxSlipBins * candidate.binStep) / 100 - 0.001);

  const buildAdd = async (
    t: { minBinId: number; maxBinId: number; shapeCode: number },
    tokAmt: bigint,
    solAmt: bigint
  ): Promise<TransactionInstruction> => {
    const totalXAmount = new BN((candidate.spec.isTokenX ? tokAmt : solAmt).toString());
    const totalYAmount = new BN((candidate.spec.isTokenX ? solAmt : tokAmt).toString());
    const addTx = await dlmm.addLiquidityByStrategy({
      positionPubKey: candidate.positionPubkey,
      totalXAmount,
      totalYAmount,
      strategy: {
        minBinId: t.minBinId,
        maxBinId: t.maxBinId,
        strategyType: shapeCodeToMeteoraStrategy(t.shapeCode),
      },
      user: candidate.spec.vaultPda,
      slippage: slippagePct,
    });
    // M-3 FIX: Match AddLiquidity strictly by discriminator; collect initialize_bin_array / ATA setup ixs!
    let raw: TransactionInstruction | null = null;
    for (const ix of addTx.instructions) {
      if (
        !raw &&
        ix.programId.equals(METEORA_DLMM_PROGRAM_ID) &&
        hasDisc(ix, DISC_ADD_LIQ_V1, DISC_ADD_LIQ_V2)
      ) {
        raw = ix;
      } else {
        pushSetupIx(ix);
      }
    }
    if (!raw) throw new Error("Meteora SDK produced no AddLiquidityByStrategy instruction");
    return clampAddIxSlippageAndActiveId(raw, activeBinId, maxSlipBins);
  };

  let addIx: TransactionInstruction;
  let add2Ix: TransactionInstruction | null = null;
  let outMinBin: number;
  let outMaxBin: number;

  if (sideMode === 4) {
    addIx = await buildAdd(askRange!, depTok, 0n);
    add2Ix = await buildAdd(bidRange!, 0n, depSol);
    outMinBin = Math.min(askRange!.minBinId, bidRange!.minBinId);
    outMaxBin = Math.max(askRange!.maxBinId, bidRange!.maxBinId);
  } else if (sideMode === 3) {
    addIx = await buildAdd(dualRange!, depTok, depSol);
    outMinBin = dualRange!.minBinId;
    outMaxBin = dualRange!.maxBinId;
  } else if (sideMode === 1) {
    addIx = await buildAdd(askRange!, depTok, 0n);
    outMinBin = askRange!.minBinId;
    outMaxBin = askRange!.maxBinId;
  } else {
    addIx = await buildAdd(bidRange!, 0n, depSol);
    outMinBin = bidRange!.minBinId;
    outMaxBin = bidRange!.maxBinId;
  }

  const crankIx = buildPermissionlessCrankIx({
    crankProgramId,
    cranker: cranker.publicKey,
    vaultPda: candidate.spec.vaultPda,
    lbPair: candidate.spec.lbPair,
    sideMode,
    removeIx,
    addIx,
    add2Ix,
  });

  const altPk = params.altAddress ?? ZAPLABS_PROTOCOL_ALT;
  const altLookup = await connection.getAddressLookupTable(altPk).catch(() => null);
  const alts: AddressLookupTableAccount[] = altLookup?.value ? [altLookup.value] : [];

  const { blockhash, lastValidBlockHeight } = await connection.getLatestBlockhash("confirmed");
  const msgV0 = new TransactionMessage({
    payerKey: cranker.publicKey,
    recentBlockhash: blockhash,
    instructions: [
      ComputeBudgetProgram.setComputeUnitLimit({ units: sideMode === 4 ? 600_000 : 450_000 }),
      ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 15_000 }),
      ...setupIxs,
      crankIx,
    ],
  }).compileToV0Message(alts);

  const vtx = new VersionedTransaction(msgV0);
  vtx.sign([cranker]);
  const serialized = vtx.serialize();

  if (params.dryRun) {
    return {
      signature: null,
      vaultPda: candidate.spec.vaultPda.toBase58(),
      sideMode,
      minBinId: outMinBin,
      maxBinId: outMaxBin,
      byteLength: serialized.length,
    };
  }

  const sig = await connection.sendRawTransaction(serialized, {
    skipPreflight: false,
    preflightCommitment: "confirmed",
    maxRetries: 3,
  });
  await connection.confirmTransaction(
    { signature: sig, blockhash, lastValidBlockHeight },
    "confirmed"
  );

  return {
    signature: sig,
    vaultPda: candidate.spec.vaultPda.toBase58(),
    sideMode,
    minBinId: outMinBin,
    maxBinId: outMaxBin,
    byteLength: serialized.length,
  };
}
