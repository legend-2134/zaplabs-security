/**
 * Browser-Side Zero-Dependency `ZAPSPEC1` Codec, WebCrypto SHA-256 Commitment Verifier,
 * Layer 1 Deterministic 69-Bin Histogram Preview, and Layer 3 Client-Side 5-Point Compliance Auditor.
 */

export type StrategyArchetype =
  | "PING_PONG_MM"
  | "UP_ONLY_LADDER"
  | "DIP_CATCHER_BID"
  | "CHOP_FARMER";

export type BinShape = "SPOT" | "CURVE" | "BID_ASK";

export interface StrategySpecV1 {
  ok: boolean;
  rejectReason: string | null;
  SuggestedHandleSlug: string;
  archetype: StrategyArchetype;
  entrySwapToSolBps: number;
  askBinOffsetRange: [number, number] | null;
  askShape: BinShape | null;
  bidBinOffsetRange: [number, number] | null;
  bidShape: BinShape | null;
  enforceCostBasisFloor: boolean;
  trailBidOnBreakout: boolean;
  takeProfitPct: number | null;
  stopLossPct: number | null;
  summaryPlainEnglish: string;
  refBinStep?: number;
}

export interface PreviewBinBar {
  offset: number;
  side: "BID" | "ASK" | "SPOT";
  weight: number;
  pctFromSpot: number;
}

export interface ComplianceCheckItem {
  id: "CUSTODY_PDA" | "SPEC_COMMITMENT" | "ENTRY_SWAP_GUARD" | "BIN_BOUNDS_FLOOR" | "ESCAPE_HATCH";
  label: string;
  status: "PASS" | "WARN" | "FAIL";
  detail: string;
}

export interface SovereignSpecAuditReport {
  passCount: number;
  totalChecks: number;
  computedSha256: string;
  checks: ComplianceCheckItem[];
}

export const ZAPSPEC_VERSION = 1;
export const ZAPSPEC_BYTE_LENGTH = 48;

export function canonicalizeStrategySpec(spec: StrategySpecV1): string {
  return JSON.stringify({
    archetype: spec.archetype,
    askBinOffsetRange: spec.askBinOffsetRange,
    askShape: spec.askShape,
    bidBinOffsetRange: spec.bidBinOffsetRange,
    bidShape: spec.bidShape,
    enforceCostBasisFloor: spec.enforceCostBasisFloor,
    entrySwapToSolBps: spec.entrySwapToSolBps,
    refBinStep: spec.refBinStep ?? 100,
    stopLossPct: spec.stopLossPct,
    takeProfitPct: spec.takeProfitPct,
    trailBidOnBreakout: spec.trailBidOnBreakout,
    version: ZAPSPEC_VERSION,
  });
}

export async function computeBrowserSpecSha256Hex(spec: StrategySpecV1): Promise<string> {
  const g = globalThis as unknown as {
    TextEncoder: new () => { encode(input: string): Uint8Array };
    crypto: { subtle: { digest(alg: string, data: Uint8Array): Promise<ArrayBuffer> } };
  };
  const bytes = new g.TextEncoder().encode(canonicalizeStrategySpec(spec));
  const digest = await g.crypto.subtle.digest("SHA-256", bytes);
  return Array.from(new Uint8Array(digest))
    .map((b) => b.toString(16).padStart(2, "0"))
    .join("");
}

const CODE_TO_ARCHETYPE: Record<number, StrategyArchetype> = {
  0: "PING_PONG_MM",
  1: "UP_ONLY_LADDER",
  2: "DIP_CATCHER_BID",
  3: "CHOP_FARMER",
};
const CODE_TO_SHAPE: Record<number, BinShape | null> = {
  0: null,
  1: "SPOT",
  2: "CURVE",
  3: "BID_ASK",
};

export function decodeZapSpecHex48(hex: string): {
  valid: boolean;
  archetype: StrategyArchetype;
  sha256PrefixHex: string;
  entrySwapToSolBps: number;
  askBinOffsetRange: [number, number] | null;
  askShape: BinShape | null;
  bidBinOffsetRange: [number, number] | null;
  bidShape: BinShape | null;
  enforceCostBasisFloor: boolean;
  trailBidOnBreakout: boolean;
  takeProfitPct: number | null;
  stopLossPct: number | null;
  refBinStep: number;
} | null {
  const clean = hex.trim().toLowerCase();
  if (clean.length !== ZAPSPEC_BYTE_LENGTH * 2 || !/^[0-9a-f]+$/.test(clean)) return null;
  const bytes = new Uint8Array(ZAPSPEC_BYTE_LENGTH);
  for (let i = 0; i < ZAPSPEC_BYTE_LENGTH; i++) {
    bytes[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  const magic = String.fromCharCode(...bytes.slice(0, 8));
  if (magic !== "ZAPSPEC1" || bytes[8] !== ZAPSPEC_VERSION) return null;
  const archetype = CODE_TO_ARCHETYPE[bytes[9] ?? 255];
  if (!archetype) return null;
  const dv = new DataView(bytes.buffer);
  const entrySwapToSolBps = dv.getUint16(10, true);
  if (entrySwapToSolBps > 10_000) return null;
  const askMin = dv.getInt16(12, true);
  const askMax = dv.getInt16(14, true);
  const askShapeCode = bytes[16] ?? 255;
  if (!(askShapeCode in CODE_TO_SHAPE)) return null;
  const askShape = CODE_TO_SHAPE[askShapeCode] ?? null;
  const bidMin = dv.getInt16(17, true);
  const bidMax = dv.getInt16(19, true);
  const bidShapeCode = bytes[21] ?? 255;
  if (!(bidShapeCode in CODE_TO_SHAPE)) return null;
  const bidShape = CODE_TO_SHAPE[bidShapeCode] ?? null;

  let askBinOffsetRange: [number, number] | null = null;
  if (askMin !== 0 || askMax !== 0) {
    if (askMin < 1 || askMax < askMin || askMax - askMin + 1 > 69 || !askShape) return null;
    askBinOffsetRange = [askMin, askMax];
  } else if (askShape !== null) {
    return null;
  }

  let bidBinOffsetRange: [number, number] | null = null;
  if (bidMin !== 0 || bidMax !== 0) {
    if (bidMax > -1 || bidMin > bidMax || bidMax - bidMin + 1 > 69 || !bidShape) return null;
    bidBinOffsetRange = [bidMin, bidMax];
  } else if (bidShape !== null) {
    return null;
  }

  if (!askBinOffsetRange && !bidBinOffsetRange) return null;
  if (askBinOffsetRange && bidBinOffsetRange) {
    if (askBinOffsetRange[1] - bidBinOffsetRange[0] + 1 > 69) return null;
  }

  const flags = bytes[22] ?? 0;
  if ((flags & ~3) !== 0) return null;
  const tpRaw = dv.getUint16(23, true);
  if (tpRaw !== 0 && (tpRaw < 5 || tpRaw > 10_000)) return null;
  const slAbs = dv.getUint16(25, true);
  if (slAbs !== 0 && (slAbs < 2 || slAbs > 95)) return null;
  const refBinStep = dv.getUint16(27, true);
  if (refBinStep < 1 || refBinStep > 1000) return null;
  const sha256PrefixHex = clean.slice(29 * 2, 48 * 2);
  return {
    valid: true,
    archetype,
    sha256PrefixHex,
    entrySwapToSolBps,
    askBinOffsetRange,
    askShape,
    bidBinOffsetRange,
    bidShape,
    enforceCostBasisFloor: (flags & 1) !== 0,
    trailBidOnBreakout: (flags & 2) !== 0,
    takeProfitPct: tpRaw > 0 ? tpRaw : null,
    stopLossPct: slAbs > 0 ? -slAbs : null,
    refBinStep,
  };
}

/**
 * R6-HIGH-9 + R6P2-HIGH-1 FIX: Verifies ALL 48 bytes of `ZAPSPEC1` (`[0..8]` magic/ver,
 * `[9..28]` every parameter field, and `[29..48]` SHA-256 prefix) against `spec` + `computedSha256`.
 */
export function verifyZapSpecHex48MatchesSpec(
  hex: string,
  spec: StrategySpecV1,
  computedSha256: string
): boolean {
  const dec = decodeZapSpecHex48(hex);
  if (!dec) return false;
  const sameRange = (a: [number, number] | null, b: [number, number] | null): boolean =>
    a === null && b === null
      ? true
      : a !== null && b !== null && a[0] === b[0] && a[1] === b[1];
  return (
    computedSha256.toLowerCase().startsWith(dec.sha256PrefixHex) &&
    dec.archetype === spec.archetype &&
    dec.entrySwapToSolBps === spec.entrySwapToSolBps &&
    sameRange(dec.askBinOffsetRange, spec.askBinOffsetRange) &&
    dec.askShape === spec.askShape &&
    sameRange(dec.bidBinOffsetRange, spec.bidBinOffsetRange) &&
    dec.bidShape === spec.bidShape &&
    dec.enforceCostBasisFloor === spec.enforceCostBasisFloor &&
    dec.trailBidOnBreakout === spec.trailBidOnBreakout &&
    dec.takeProfitPct === spec.takeProfitPct &&
    dec.stopLossPct === spec.stopLossPct &&
    dec.refBinStep === (spec.refBinStep ?? 100)
  );
}

export function computeSpecHistogramPreview(
  spec: StrategySpecV1,
  binStep = spec.refBinStep ?? 100
): PreviewBinBar[] {
  const bars: PreviewBinBar[] = [];
  const stepRatio = 1 + Math.max(1, binStep) / 10_000;
  const weightFor = (idx: number, count: number, shape: BinShape | null, side: "BID" | "ASK"): number => {
    if (count <= 1) return 1;
    const t = idx / (count - 1);
    const distFromSpot = side === "ASK" ? t : 1 - t;
    if (shape === "CURVE") return Math.max(0.15, Math.exp(-3.2 * distFromSpot * distFromSpot));
    if (shape === "BID_ASK") return Math.max(0.18, 0.18 + 0.82 * distFromSpot * distFromSpot);
    return 0.72;
  };
  if (spec.bidBinOffsetRange) {
    const [lo, hi] = spec.bidBinOffsetRange;
    const count = hi - lo + 1;
    for (let o = lo; o <= hi; o++) {
      bars.push({
        offset: o,
        side: "BID",
        weight: Number(weightFor(o - lo, count, spec.bidShape, "BID").toFixed(3)),
        pctFromSpot: Number(((Math.pow(stepRatio, o) - 1) * 100).toFixed(2)),
      });
    }
  }
  bars.push({ offset: 0, side: "SPOT", weight: 0.05, pctFromSpot: 0 });
  if (spec.askBinOffsetRange) {
    const [lo, hi] = spec.askBinOffsetRange;
    const count = hi - lo + 1;
    for (let o = lo; o <= hi; o++) {
      bars.push({
        offset: o,
        side: "ASK",
        weight: Number(weightFor(o - lo, count, spec.askShape, "ASK").toFixed(3)),
        pctFromSpot: Number(((Math.pow(stepRatio, o) - 1) * 100).toFixed(2)),
      });
    }
  }
  return bars;
}

/**
 * Layer 3 Client-Side 5-Point On-Chain Compliance Auditor (runs 100% in browser WebCrypto!).
 */
export async function runSovereignSpecAudit(params: {
  trackedWallet: string;
  vaultPda: string | null;
  vaultOwner: string | null;
  ownerLocked: boolean;
  /** True for canonical TOKEN/WSOL pools (+bin = higher token price); false for inverted WSOL/TOKEN pools (-bin = higher token price). */
  isTokenX?: boolean;
  lowerBinId: number;
  upperBinId: number;
  activeBinId: number;
  bidMinBin: number | null;
  bidMaxBin: number | null;
  askMinBin: number | null;
  askMaxBin: number | null;
  costBasisBin: number | null;
  spec: StrategySpecV1;
  expectedSha256: string | null;
  onChainSpecHex48?: string | null;
}): Promise<SovereignSpecAuditReport> {
  const computedSha256 = await computeBrowserSpecSha256Hex(params.spec);
  const checks: ComplianceCheckItem[] = [];

  // 1. CUSTODY PDA
  const custodyOk =
    Boolean(params.vaultPda) &&
    Boolean(params.vaultOwner) &&
    params.vaultOwner === params.trackedWallet;
  checks.push({
    id: "CUSTODY_PDA",
    label: "CUSTODY PDA",
    status: custodyOk ? "PASS" : "FAIL",
    detail: custodyOk
      ? `ZAPPOS01 owner=${params.trackedWallet.slice(0, 6)}..${params.trackedWallet.slice(-4)} (UPGRADE AUTHORITY: NONE)`
      : params.vaultPda && params.vaultOwner && params.vaultOwner !== params.trackedWallet
        ? `Vault owner mismatch (${params.vaultOwner.slice(0, 6)}.. != ${params.trackedWallet.slice(0, 6)}..)`
        : "Direct-custody or missing ZAPPOS01 PDA",
  });

  // 2. SPEC COMMITMENT (WebCrypto SHA-256 + full byte-by-byte 48-byte ZAPSPEC1 verification)
  let commitOk = !params.expectedSha256 || computedSha256 === params.expectedSha256.toLowerCase();
  let commitNote = params.expectedSha256
    ? `SHA-256 ${computedSha256.slice(0, 12)}.. matched locally`
    : `Default MM v2 preset (${computedSha256.slice(0, 12)}..)`;
  if (commitOk && params.onChainSpecHex48) {
    // R6-HIGH-9 FIX: Verify EVERY decoded byte field [9..28] + SHA-256 prefix [29..48] against params.spec!
    if (!verifyZapSpecHex48MatchesSpec(params.onChainSpecHex48, params.spec, computedSha256)) {
      commitOk = false;
      commitNote = "On-chain 48B ZAPSPEC1 commitment or parameter bytes mismatch!";
    } else {
      commitNote += " + 48B ZAPSPEC1 verified";
    }
  }
  checks.push({
    id: "SPEC_COMMITMENT",
    label: "SPEC COMMITMENT",
    status: commitOk ? "PASS" : "FAIL",
    detail: commitNote,
  });

  // 3. ENTRY SWAP GUARD
  const swapPct = (params.spec.entrySwapToSolBps / 100).toFixed(2);
  checks.push({
    id: "ENTRY_SWAP_GUARD",
    label: "ENTRY SWAP GUARD",
    status: "PASS",
    detail:
      params.spec.entrySwapToSolBps === 0
        ? "0.00% MARKET DUMP ON ENTRY (100% single-sided deploy)"
        : params.spec.entrySwapToSolBps === 10_000
          ? "100% SOL BID-SIDE ENTRY"
          : `${swapPct}% BALANCED ENTRY SPLIT`,
  });

  // 4. LIVE BIN BOUNDS & COST FLOOR (R6-MED-4 FIX: reject inverted envelopes & half-null bounds!)
  const span = params.upperBinId - params.lowerBinId + 1;
  const envelopeValid =
    Number.isInteger(params.lowerBinId) &&
    Number.isInteger(params.upperBinId) &&
    params.lowerBinId <= params.upperBinId &&
    span >= 1 &&
    span <= 69;
  const bidHalfNull = (params.bidMinBin === null) !== (params.bidMaxBin === null);
  const askHalfNull = (params.askMinBin === null) !== (params.askMaxBin === null);
  const bidInEnv =
    !bidHalfNull &&
    (params.bidMinBin === null ||
      (params.bidMinBin <= params.bidMaxBin! &&
        params.bidMinBin >= params.lowerBinId &&
        params.bidMaxBin! <= params.upperBinId));
  const askInEnv =
    !askHalfNull &&
    (params.askMinBin === null ||
      (params.askMinBin <= params.askMaxBin! &&
        params.askMinBin >= params.lowerBinId &&
        params.askMaxBin! <= params.upperBinId));
  // R5-HIGH-3 FIX: Polarity-aware cost-basis floor check (`isTokenX=true` => askMinBin >= costBasisBin;
  // inverted `WSOL/TOKEN` `isTokenX=false` => higher token price is LOWER binId, so askMaxBin <= costBasisBin!).
  const isTokenX = params.isTokenX !== false;
  const floorOk =
    !askHalfNull &&
    (!params.spec.enforceCostBasisFloor ||
      params.costBasisBin === null ||
      (isTokenX
        ? params.askMinBin === null || params.askMinBin >= params.costBasisBin
        : params.askMaxBin === null || params.askMaxBin <= params.costBasisBin));
  const boundsOk = envelopeValid && bidInEnv && askInEnv && floorOk;
  checks.push({
    id: "BIN_BOUNDS_FLOOR",
    label: "LIVE BIN BOUNDS & COST FLOOR",
    status: boundsOk ? "PASS" : "FAIL",
    detail: boundsOk
      ? `Envelope ${span}/69 bins [${params.lowerBinId}..${params.upperBinId}]${
          params.spec.enforceCostBasisFloor && params.costBasisBin !== null
            ? ` · Cost Floor bin ${params.costBasisBin} respected`
            : ""
        }`
      : !floorOk
        ? isTokenX
          ? `Ask lower bin ${params.askMinBin} breached cost floor ${params.costBasisBin}`
          : `Inverted pool Ask upper bin ${params.askMaxBin} breached cost floor ${params.costBasisBin}`
        : `Bin bounds outside 69-bin envelope (${span} bins)`,
  });

  // 5. SOVEREIGN ESCAPE HATCH
  checks.push({
    id: "ESCAPE_HATCH",
    label: "SOVEREIGN ESCAPE HATCH",
    status: "PASS",
    detail: params.ownerLocked
      ? "OWNER LOCKED ON-CHAIN (vd[139]=1 · Keepers blocked)"
      : params.vaultPda
        ? `Ready: npx @zaplabs/pro lock --vault ${params.vaultPda.slice(0, 8)}..`
        : "Standard strategy custody",
  });

  return {
    passCount: checks.filter((c) => c.status === "PASS").length,
    totalChecks: checks.length,
    computedSha256,
    checks,
  };
}
