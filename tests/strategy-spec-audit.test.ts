/**
 * Standalone Verification: 48-byte ZAPSPEC1 Commitment Codec & 5-Point Sovereign Compliance Auditor
 */
import { describe, expect, test } from "bun:test";
import { Keypair } from "@solana/web3.js";
import {
  computeBrowserSpecSha256Hex,
  decodeZapSpecHex48,
  runSovereignSpecAudit,
  verifyZapSpecHex48MatchesSpec,
  type StrategySpecV1,
} from "../packages/pro/src/strategySpec";

const SAMPLE_MM_SPEC: StrategySpecV1 = {
  ok: true,
  rejectReason: null,
  archetype: "PING_PONG_MM",
  entrySwapToSolBps: 0,
  askBinOffsetRange: [1, 17],
  askShape: "BID_ASK",
  bidBinOffsetRange: [-22, -20],
  bidShape: "BID_ASK",
  enforceCostBasisFloor: true,
  trailBidOnBreakout: true,
  takeProfitPct: 18,
  stopLossPct: null,
  summaryPlainEnglish: "Hold tokens on entry, ladder sells +1..+17, stack SOL bid wall at -22..-20, lock cost basis floor.",
  SuggestedHandleSlug: "nova",
  refBinStep: 100,
};

function encodeSpecHex48(spec: StrategySpecV1, sha256Hex: string): string {
  const buf = new Uint8Array(48);
  const view = new DataView(buf.buffer);
  const magic = new TextEncoder().encode("ZAPSPEC1");
  buf.set(magic, 0);
  buf[8] = 1;
  buf[9] = spec.archetype === "PING_PONG_MM" ? 0 : spec.archetype === "UP_ONLY_LADDER" ? 1 : spec.archetype === "DIP_CATCHER_BID" ? 2 : 3;
  view.setUint16(10, spec.entrySwapToSolBps, true);
  view.setInt16(12, spec.askBinOffsetRange?.[0] ?? 0, true);
  view.setInt16(14, spec.askBinOffsetRange?.[1] ?? 0, true);
  buf[16] = spec.askShape === "SPOT" ? 1 : spec.askShape === "CURVE" ? 2 : spec.askShape === "BID_ASK" ? 3 : 0;
  view.setInt16(17, spec.bidBinOffsetRange?.[0] ?? 0, true);
  view.setInt16(19, spec.bidBinOffsetRange?.[1] ?? 0, true);
  buf[21] = spec.bidShape === "SPOT" ? 1 : spec.bidShape === "CURVE" ? 2 : spec.bidShape === "BID_ASK" ? 3 : 0;
  buf[22] = (spec.enforceCostBasisFloor ? 1 : 0) | (spec.trailBidOnBreakout ? 2 : 0);
  view.setUint16(23, spec.takeProfitPct ?? 0, true);
  view.setUint16(25, spec.stopLossPct ? Math.abs(spec.stopLossPct) : 0, true);
  view.setUint16(27, spec.refBinStep ?? 100, true);
  for (let i = 0; i < 19; i++) {
    buf[29 + i] = parseInt(sha256Hex.slice(i * 2, i * 2 + 2), 16);
  }
  return Array.from(buf, (b) => b.toString(16).padStart(2, "0")).join("");
}

describe("48-Byte ZAPSPEC1 Commitment & 5-Point Sovereign Compliance Auditor", () => {
  test("verifies all 5 on-chain compliance checks and detects tampered ZAPSPEC1 or cost-basis breaches", async () => {
    const owner = Keypair.generate().publicKey.toBase58();
    const vaultPda = Keypair.generate().publicKey.toBase58();
    const sha256 = await computeBrowserSpecSha256Hex(SAMPLE_MM_SPEC);
    const hex48 = encodeSpecHex48(SAMPLE_MM_SPEC, sha256);

    expect(decodeZapSpecHex48(hex48)).not.toBeNull();
    expect(verifyZapSpecHex48MatchesSpec(hex48, SAMPLE_MM_SPEC, sha256)).toBe(true);

    const passReport = await runSovereignSpecAudit({
      trackedWallet: owner,
      vaultPda,
      vaultOwner: owner,
      ownerLocked: false,
      isTokenX: true,
      lowerBinId: -1022,
      upperBinId: -983,
      activeBinId: -1000,
      bidMinBin: -1022,
      bidMaxBin: -1020,
      askMinBin: -999,
      askMaxBin: -983,
      costBasisBin: -1000,
      spec: SAMPLE_MM_SPEC,
      expectedSha256: sha256,
      onChainSpecHex48: hex48,
    });
    expect(passReport.passCount).toBe(5);
    expect(passReport.totalChecks).toBe(5);

    // Tampered cost-basis floor (askMinBin < costBasisBin) MUST FAIL check 4
    const breachReport = await runSovereignSpecAudit({
      trackedWallet: owner,
      vaultPda,
      vaultOwner: owner,
      ownerLocked: false,
      isTokenX: true,
      lowerBinId: -1022,
      upperBinId: -983,
      activeBinId: -1000,
      bidMinBin: null,
      bidMaxBin: null,
      askMinBin: -1005,
      askMaxBin: -983,
      costBasisBin: -1000,
      spec: SAMPLE_MM_SPEC,
      expectedSha256: sha256,
      onChainSpecHex48: hex48,
    });
    expect(breachReport.passCount).toBe(4);
    expect(breachReport.checks.find((c) => c.id === "BIN_BOUNDS_FLOOR")?.status).toBe("FAIL");

    // Tampered vault owner MUST FAIL check 1
    const custodyFail = await runSovereignSpecAudit({
      trackedWallet: owner,
      vaultPda,
      vaultOwner: Keypair.generate().publicKey.toBase58(),
      ownerLocked: false,
      isTokenX: true,
      lowerBinId: -1022,
      upperBinId: -983,
      activeBinId: -1000,
      bidMinBin: null,
      bidMaxBin: null,
      askMinBin: -999,
      askMaxBin: -983,
      costBasisBin: -1000,
      spec: SAMPLE_MM_SPEC,
      expectedSha256: sha256,
      onChainSpecHex48: hex48,
    });
    expect(custodyFail.checks.find((c) => c.id === "CUSTODY_PDA")?.status).toBe("FAIL");
  });
});
