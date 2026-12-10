/**
 * Example Sovereign Pro Market-Making Strategy (~30 lines)
 *
 * Run locally with ZERO trust in ZapLabs servers:
 *   bun run packages/pro/src/cli.ts run \
 *     --rpc "$SOLANA_RPC_URL" \
 *     --keypair <PATH_TO_KEYPAIR_JSON> \
 *     --vault <YOUR_VAULT_PDA> \
 *     --strategy-file packages/pro/examples/custom-ping-pong.ts \
 *     --interval-ms 15000 --dry-run
 */
import type { ProMarketSnapshot, ProQuoteAction, ProStrategyFn } from "../src/sdk";

const WALL_HALF_WIDTH = 6; // 6 bins each side around activeBinId
const DRIFT_TRIGGER_BINS = 3; // Re-center only if activeBin drifts >= 3 bins from wall edge

const customPingPong: ProStrategyFn = (ctx: ProMarketSnapshot): ProQuoteAction | null => {
  const { vault } = ctx;
  const { activeBinId, lowerBinId, upperBinId, isTokenX } = vault;

  // Stay strictly inside our existing 69-bin PositionV2 envelope (0 rent churn)
  if (activeBinId <= lowerBinId + 1 || activeBinId >= upperBinId - 1) {
    return null;
  }

  const hasSol = vault.posSolLamports + vault.ataSolLamports >= 10_000_000n; // >= 0.01 SOL
  const hasTok = vault.posTokenRaw + vault.ataTokenRaw > 0n;

  const targetBid: [number, number] | null = hasSol
    ? isTokenX
      ? [Math.max(lowerBinId, activeBinId - WALL_HALF_WIDTH), Math.max(lowerBinId, activeBinId - 1)]
      : [Math.min(upperBinId, activeBinId + 1), Math.min(upperBinId, activeBinId + WALL_HALF_WIDTH)]
    : null;

  const targetAsk: [number, number] | null = hasTok
    ? isTokenX
      ? [Math.min(upperBinId, activeBinId + 1), Math.min(upperBinId, activeBinId + WALL_HALF_WIDTH)]
      : [Math.max(lowerBinId, activeBinId - WALL_HALF_WIDTH), Math.max(lowerBinId, activeBinId - 1)]
    : null;

  // R3-MED-4 FIX: Inspect the inner edge closest to activeBinId on BOTH canonical & inverted pools!
  // isTokenX=true: bid inner edge = bidBins[1], ask inner edge = askBins[0]
  // isTokenX=false: bid inner edge = bidBins[0], ask inner edge = askBins[1]
  const curBidEdge = vault.bidBins ? (isTokenX ? vault.bidBins[1] : vault.bidBins[0]) : null;
  const tgtBidEdge = targetBid ? (isTokenX ? targetBid[1] : targetBid[0]) : null;
  const curAskEdge = vault.askBins ? (isTokenX ? vault.askBins[0] : vault.askBins[1]) : null;
  const tgtAskEdge = targetAsk ? (isTokenX ? targetAsk[0] : targetAsk[1]) : null;

  const bidDrifted =
    targetBid !== null &&
    (curBidEdge === null || tgtBidEdge === null || Math.abs(curBidEdge - tgtBidEdge) >= DRIFT_TRIGGER_BINS);
  const askDrifted =
    targetAsk !== null &&
    (curAskEdge === null || tgtAskEdge === null || Math.abs(curAskEdge - tgtAskEdge) >= DRIFT_TRIGGER_BINS);

  if (!bidDrifted && !askDrifted) {
    return null;
  }

  return {
    bidBins: targetBid,
    askBins: targetAsk,
    shape: "spot",
    maxBinSlippage: 2,
    reason: `Re-center ping-pong collar around activeBin=${activeBinId}`,
  };
};

export default customPingPong;
