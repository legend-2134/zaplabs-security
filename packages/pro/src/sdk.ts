/**
 * ZapLabs Sovereign Pro SDK (`@zaplabs/pro`)
 *
 * 100% standalone, zero-trust direct on-chain SDK for live immutable Pinocchio v1.2
 * (`BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`) + Meteora DLMM.
 *
 * - Zero ZapLabs server / SQLite / private `.env` dependency
 * - All instructions signed directly by `owner` (`0%` protocol fee enforced on-chain!)
 * - Supports Flow B direct open (`--lock`), instant `SetVaultLock(1)` keeper lockout,
 *   atomic <=1232B in-place v0 requoting, custom `ProStrategyFn` runner, and frozen-ATA-safe exits.
 */
import nodeModule from "module";
import type DlmmDefault from "@meteora-ag/dlmm";
import type { StrategyType as StrategyTypeEnum } from "@meteora-ag/dlmm";

// Load @meteora-ag/dlmm via CJS require so Node.js v20/22 ESM avoids upstream @coral-xyz/anchor
// directory-import ESM resolution bugs while remaining 100% compatible with Bun and TypeScript.
const _require = nodeModule.createRequire(import.meta.url);
const _dlmmMod = _require("@meteora-ag/dlmm") as {
  default?: typeof DlmmDefault;
  StrategyType: typeof StrategyTypeEnum;
} & typeof DlmmDefault;
const DLMM: typeof DlmmDefault = _dlmmMod.default ?? _dlmmMod;
const StrategyType = _dlmmMod.StrategyType;
import {
  TOKEN_2022_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  createAssociatedTokenAccountIdempotentInstruction,
  createSyncNativeInstruction,
  createTransferCheckedInstruction,
  getAccount,
  getAssociatedTokenAddressSync,
  getMint,
} from "@solana/spl-token";
import {
  AddressLookupTableAccount,
  ComputeBudgetProgram,
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";
import BN from "bn.js";
import bs58 from "bs58";
import {
  MAX_BIN_SLIPPAGE_ALLOWED,
  MAX_SINGLE_POSITION_BINS,
  METEORA_DLMM_PROGRAM_ID,
  POS_VAULT_DISC,
  POS_VAULT_SIZE,
  STATUS_OPEN,
  WSOL_MINT,
  ZAPLABS_PROTOCOL_ALT,
  ZAPLABS_VAULT_PROGRAM_ID,
  buildCloseVaultTokenAccountIx,
  buildInitPositionVaultIx,
  buildSetVaultLockIx,
  buildSettleSolToOwnerIx,
  buildSweepTokenToOwnerIx,
  decodeConfigTreasury,
  decodePositionVault,
  dedupeInstructions,
  deriveConfigPda,
  derivePositionVaultPda,
  readPositionV2TotalLiquidityShares,
  translateMeteoraInstructionsForOwnerVault,
  type DecodedPositionVault,
} from "./vault.js";

export type ProShapeName = "spot" | "curve" | "bid-ask";

export interface ProVaultStatus {
  vaultPda: string;
  positionPubkey: string;
  poolAddress: string;
  tokenMint: string;
  tokenDecimals?: number;
  owner: string;
  strategyCode: number;
  lockState: "SOVEREIGN_LOCKED" | "KEEPER_UNLOCKED";
  ownerLocked: boolean;
  isTokenX: boolean;
  binStep: number;
  activeBinId: number;
  lowerBinId: number;
  upperBinId: number;
  posTokenRaw: bigint;
  posSolLamports: bigint;
  ataTokenRaw: bigint;
  ataSolLamports: bigint;
  pendingFeeTokenRaw: bigint;
  pendingFeeSolLamports: bigint;
  bidBins: [number, number] | null;
  askBins: [number, number] | null;
}

export interface ProMarketSnapshot {
  vault: ProVaultStatus;
  timestampMs: number;
  activePriceSolPerToken: number;
}

export interface ProQuoteAction {
  bidBins?: [number, number] | null;
  askBins?: [number, number] | null;
  shape?: ProShapeName;
  maxBinSlippage?: number;
  reason?: string;
}

export type ProStrategyFn = (
  ctx: ProMarketSnapshot
) => Promise<ProQuoteAction | null> | ProQuoteAction | null;

export interface RequoteValidationInput {
  lowerBinId: number;
  upperBinId: number;
  activeBinId: number;
  isTokenX: boolean;
  bidBins?: [number, number] | null;
  askBins?: [number, number] | null;
  maxBinSlippage: number;
}

export interface ValidatedRequotePlan {
  xRange: [number, number] | null;
  yRange: [number, number] | null;
  bidBins: [number, number] | null;
  askBins: [number, number] | null;
  maxBinSlippage: number;
}

const DEFAULT_CU_LIMIT = 400_000;
const DEFAULT_CU_PRICE_MICRO_LAMPORTS = 50_000;
const MAX_V0_TX_BYTES = 1232;
const WITHDRAW_HAIRCUT_BPS = 15n; // 0.15% rounding haircut strictly on `posRaw` only (never `ataRaw`)
const PREFLIGHT_LAG_BACKOFFS_MS = [600, 1200, 2000];

export function isTransientPreflightAccountLag(err: unknown): boolean {
  const msg = err instanceof Error ? err.message : String(err);
  return /Provided owner is not allowed|AccountNotFound|could not find account|InvalidAccountData|IllegalOwner/i.test(
    msg
  );
}

/**
 * R3-MED-2 FIX: Computes human-scaled SOL per 1 UI token from Meteora activeBinId, binStep,
 * pool X/Y orientation, and token decimals (accounting for WSOL=9 decimals).
 */
export function computeActivePriceSolPerToken(params: {
  activeBinId: number;
  binStep: number;
  isTokenX: boolean;
  tokenDecimals?: number;
}): number {
  const rawPrice = Math.pow(1 + Math.max(1, params.binStep) / 10_000, params.activeBinId);
  const lamportsPerRawToken = params.isTokenX ? rawPrice : 1 / Math.max(1e-18, rawPrice);
  const decimals = params.tokenDecimals ?? 6;
  return lamportsPerRawToken * Math.pow(10, decimals - 9);
}

export function toStrategyType(shape: ProShapeName = "spot"): StrategyTypeEnum {
  if (shape === "curve") return StrategyType.Curve;
  if (shape === "bid-ask") return StrategyType.BidAsk;
  return StrategyType.Spot;
}

export function computeBinSpanForPct(pct: number, binStep: number, maxBins = 68): number {
  const step = Math.max(1, binStep) / 10_000;
  const raw = Math.ceil(Math.log(1 + Math.max(0.01, pct)) / Math.log(1 + step));
  return Math.max(1, Math.min(maxBins, raw));
}

/**
 * Applies the 15 bps withdrawal rounding haircut STRICTLY to `posRaw` (Meteora PositionV2 shares),
 * NEVER to already-settled `ataRaw` balances sitting in the vault's ATAs!
 */
export function computeHaircutAmounts(params: {
  posTokenRaw: bigint;
  posSolLamports: bigint;
  ataTokenRaw: bigint;
  ataSolLamports: bigint;
}): { deployTokenRaw: bigint; deploySolLamports: bigint } {
  const safePosTok = (params.posTokenRaw * (10_000n - WITHDRAW_HAIRCUT_BPS)) / 10_000n;
  const safePosSol = (params.posSolLamports * (10_000n - WITHDRAW_HAIRCUT_BPS)) / 10_000n;
  return {
    deployTokenRaw: safePosTok + params.ataTokenRaw,
    deploySolLamports: safePosSol + params.ataSolLamports,
  };
}

/**
 * Strictly validates an in-place requote plan against the 69-bin `PositionV2` envelope,
 * `isTokenX` orientation, and `[0..100]` slippage bounds before touching RPC or signing.
 */
export function validateInPlaceRequotePlan(input: RequoteValidationInput): ValidatedRequotePlan {
  const { lowerBinId, upperBinId, activeBinId, isTokenX, bidBins, askBins, maxBinSlippage } = input;
  // R3-HIGH-6 FIX: Reject NaN/float/reversed envelope bounds BEFORE any `<` or `>` comparisons!
  if (
    !Number.isInteger(lowerBinId) ||
    !Number.isInteger(upperBinId) ||
    !Number.isInteger(activeBinId) ||
    lowerBinId > upperBinId
  ) {
    throw new Error(
      `Invalid position envelope or activeBinId: lower=${lowerBinId}, upper=${upperBinId}, active=${activeBinId}`
    );
  }
  if (upperBinId - lowerBinId + 1 > MAX_SINGLE_POSITION_BINS) {
    throw new Error(
      `Position envelope [${lowerBinId}..${upperBinId}] exceeds Meteora max ${MAX_SINGLE_POSITION_BINS} bins`
    );
  }
  if (!Number.isInteger(maxBinSlippage) || maxBinSlippage < 0 || maxBinSlippage > MAX_BIN_SLIPPAGE_ALLOWED) {
    throw new Error(
      `Invalid maxBinSlippage=${maxBinSlippage}: must be integer in [0..${MAX_BIN_SLIPPAGE_ALLOWED}]`
    );
  }
  if (!bidBins && !askBins) {
    throw new Error("Requote requires at least one of --bid-bins or --ask-bins");
  }

  const checkRange = (label: string, r: [number, number]) => {
    const [lo, hi] = r;
    if (!Number.isInteger(lo) || !Number.isInteger(hi) || lo > hi) {
      throw new Error(`Invalid ${label} range [${lo}..${hi}]`);
    }
    if (lo < lowerBinId || hi > upperBinId) {
      throw new Error(
        `${label} range [${lo}..${hi}] falls outside PositionV2 envelope [${lowerBinId}..${upperBinId}]`
      );
    }
  };

  if (bidBins) {
    checkRange("bidBins", bidBins);
    // Bid = SOL side. When isTokenX=true, SOL lives in bins <= activeBinId; when isTokenX=false, SOL lives in bins >= activeBinId.
    if (isTokenX && bidBins[1] > activeBinId) {
      throw new Error(
        `Orientation violation (isTokenX=true): bidBins upper ${bidBins[1]} > activeBinId ${activeBinId}`
      );
    }
    if (!isTokenX && bidBins[0] < activeBinId) {
      throw new Error(
        `Orientation violation (isTokenX=false): bidBins lower ${bidBins[0]} < activeBinId ${activeBinId}`
      );
    }
  }

  if (askBins) {
    checkRange("askBins", askBins);
    // Ask = token side. When isTokenX=true, token lives in bins >= activeBinId; when isTokenX=false, token lives in bins <= activeBinId.
    if (isTokenX && askBins[0] < activeBinId) {
      throw new Error(
        `Orientation violation (isTokenX=true): askBins lower ${askBins[0]} < activeBinId ${activeBinId}`
      );
    }
    if (!isTokenX && askBins[1] > activeBinId) {
      throw new Error(
        `Orientation violation (isTokenX=false): askBins upper ${askBins[1]} > activeBinId ${activeBinId}`
      );
    }
  }

  // R3-HIGH-6 FIX: Reject overlapping bidBins and askBins (including bidMax === askMin === activeBinId)
  if (bidBins && askBins) {
    if (isTokenX && bidBins[1] >= askBins[0]) {
      throw new Error(
        `Overlapping bidBins [${bidBins[0]}..${bidBins[1]}] and askBins [${askBins[0]}..${askBins[1]}] (isTokenX=true requires bidMax < askMin)`
      );
    }
    if (!isTokenX && askBins[1] >= bidBins[0]) {
      throw new Error(
        `Overlapping askBins [${askBins[0]}..${askBins[1]}] and bidBins [${bidBins[0]}..${bidBins[1]}] (isTokenX=false requires askMax < bidMin)`
      );
    }
  }

  return {
    xRange: isTokenX ? (askBins ?? null) : (bidBins ?? null),
    yRange: isTokenX ? (bidBins ?? null) : (askBins ?? null),
    bidBins: bidBins ?? null,
    askBins: askBins ?? null,
    maxBinSlippage,
  };
}

/**
 * Pure single-tick executor for autonomous `ProStrategyFn` loops (directly testable offline).
 */
export async function runProStrategyTick(params: {
  snapshot: ProMarketSnapshot;
  strategyFn: ProStrategyFn;
  executeRequote: (action: ProQuoteAction) => Promise<{ signature: string; byteLength: number }>;
  dryRun?: boolean;
}): Promise<{
  acted: boolean;
  action: ProQuoteAction | null;
  signature?: string;
  byteLength?: number;
}> {
  const action = await params.strategyFn(params.snapshot);
  if (!action || (!action.bidBins && !action.askBins)) {
    return { acted: false, action: null };
  }
  // Always validate the strategy's proposed bins BEFORE calling RPC or dry-run reporting
  validateInPlaceRequotePlan({
    lowerBinId: params.snapshot.vault.lowerBinId,
    upperBinId: params.snapshot.vault.upperBinId,
    activeBinId: params.snapshot.vault.activeBinId,
    isTokenX: params.snapshot.vault.isTokenX,
    bidBins: action.bidBins,
    askBins: action.askBins,
    maxBinSlippage: action.maxBinSlippage ?? 2,
  });

  // R3-HIGH-6 FIX: Reject strategy actions whose requested side(s) have 0 deployable inventory
  // so a buggy ProStrategyFn can NEVER remove 100% liquidity and leave the position empty!
  const { deployTokenRaw, deploySolLamports } = computeHaircutAmounts({
    posTokenRaw: params.snapshot.vault.posTokenRaw,
    posSolLamports: params.snapshot.vault.posSolLamports,
    ataTokenRaw: params.snapshot.vault.ataTokenRaw,
    ataSolLamports: params.snapshot.vault.ataSolLamports,
  });
  const canDeployBid = Boolean(action.bidBins) && deploySolLamports > 0n;
  const canDeployAsk = Boolean(action.askBins) && deployTokenRaw > 0n;
  if (!canDeployBid && !canDeployAsk) {
    throw new Error(
      `Refusing requote: zero deployable inventory for requested side(s) (bidBins=${Boolean(
        action.bidBins
      )} sol=${deploySolLamports.toString()}, askBins=${Boolean(
        action.askBins
      )} tok=${deployTokenRaw.toString()})`
    );
  }

  if (params.dryRun) {
    return { acted: true, action, signature: "DRY_RUN_REQUOTE" };
  }
  const res = await params.executeRequote(action);
  return { acted: true, action, signature: res.signature, byteLength: res.byteLength };
}

export class ZapLabsProClient {
  public readonly connection: Connection;
  public readonly ownerKeypair: Keypair | null;
  public readonly programId: PublicKey;
  public readonly priorityFeeMicroLamports: number;

  constructor(params: {
    rpcUrl: string;
    ownerKeypair?: Keypair | null;
    programId?: PublicKey;
    priorityFeeMicroLamports?: number;
  }) {
    this.connection = new Connection(params.rpcUrl, "confirmed");
    this.ownerKeypair = params.ownerKeypair ?? null;
    this.programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
    this.priorityFeeMicroLamports =
      params.priorityFeeMicroLamports ?? DEFAULT_CU_PRICE_MICRO_LAMPORTS;
  }

  private requireOwner(): Keypair {
    if (!this.ownerKeypair) {
      throw new Error("Owner keypair is required for signing transactions (pass --keypair or SOLANA_KEYPAIR)");
    }
    return this.ownerKeypair;
  }

  private prependComputeBudget(tx: Transaction, cuLimit = DEFAULT_CU_LIMIT): void {
    tx.instructions.unshift(
      ComputeBudgetProgram.setComputeUnitPrice({ microLamports: this.priorityFeeMicroLamports }),
      ComputeBudgetProgram.setComputeUnitLimit({ units: cuLimit })
    );
  }

  private async resolveTreasury(): Promise<PublicKey> {
    const [configPda] = deriveConfigPda(this.programId);
    const info = await this.connection.getAccountInfo(configPda, "confirmed");
    const treasury = info ? decodeConfigTreasury(info.data) : null;
    if (!treasury) {
      throw new Error(`Unable to read on-chain ZapLabs Config PDA ${configPda.toBase58()}`);
    }
    return treasury;
  }

  private async resolveTokenProgramId(mint: PublicKey): Promise<PublicKey> {
    const info = await this.connection.getAccountInfo(mint, "confirmed");
    if (!info) throw new Error(`Token mint not found on-chain: ${mint.toBase58()}`);
    // R3-MED-5 FIX: Strictly require SPL Token or Token-2022 program ownership (reject arbitrary accounts)
    if (info.owner.equals(TOKEN_2022_PROGRAM_ID)) return TOKEN_2022_PROGRAM_ID;
    if (info.owner.equals(TOKEN_PROGRAM_ID)) return TOKEN_PROGRAM_ID;
    throw new Error(
      `Account ${mint.toBase58()} is not an SPL Token or Token-2022 mint (owner=${info.owner.toBase58()})`
    );
  }

  private async waitForAccountOwner(
    pubkey: PublicKey,
    expectedOwner: PublicKey,
    timeoutMs = 4_000
  ): Promise<boolean> {
    const deadline = Date.now() + timeoutMs;
    while (Date.now() < deadline) {
      const info = await this.connection.getAccountInfo(pubkey, "confirmed").catch(() => null);
      if (info && info.owner.equals(expectedOwner)) return true;
      await new Promise((r) => setTimeout(r, 350));
    }
    return false;
  }

  private async loadAlt(altAddress?: PublicKey | null): Promise<AddressLookupTableAccount[]> {
    const target = altAddress === undefined ? ZAPLABS_PROTOCOL_ALT : altAddress;
    if (!target) return [];
    const altRes = await this.connection.getAddressLookupTable(target).catch(() => null);
    return altRes?.value ? [altRes.value] : [];
  }

  private async sendV0WithLagRetry(params: {
    instructions: TransactionInstruction[];
    signers: Keypair[];
    alts: AddressLookupTableAccount[];
    cuLimit: number;
    label: string;
  }): Promise<{ signature: string; byteLength: number }> {
    const payer = this.requireOwner();
    let lastErr: unknown;
    for (let attempt = 0; attempt <= PREFLIGHT_LAG_BACKOFFS_MS.length; attempt++) {
      try {
        const { blockhash, lastValidBlockHeight } = await this.connection.getLatestBlockhash("confirmed");
        const v0Msg = new TransactionMessage({
          payerKey: payer.publicKey,
          recentBlockhash: blockhash,
          instructions: [
            ComputeBudgetProgram.setComputeUnitPrice({
              microLamports: this.priorityFeeMicroLamports,
            }),
            ComputeBudgetProgram.setComputeUnitLimit({ units: params.cuLimit }),
            ...params.instructions,
          ],
        }).compileToV0Message(params.alts);
        const v0Tx = new VersionedTransaction(v0Msg);
        v0Tx.sign(params.signers);
        const byteLength = v0Tx.serialize().length;
        if (byteLength > MAX_V0_TX_BYTES) {
          throw new Error(
            `${params.label} v0 tx is ${byteLength}B (> ${MAX_V0_TX_BYTES}B limit). Pass --alt <lookupTablePubkey> or narrower bins.`
          );
        }
        const sim = await this.connection.simulateTransaction(v0Tx, { commitment: "confirmed" });
        if (sim.value.err) {
          throw new Error(`${params.label} simulation failed: ${JSON.stringify(sim.value.err)}`);
        }
        const signature = await this.connection.sendRawTransaction(v0Tx.serialize(), {
          skipPreflight: false,
          preflightCommitment: "confirmed",
          maxRetries: 3,
        });
        await this.connection.confirmTransaction(
          { signature, blockhash, lastValidBlockHeight },
          "confirmed"
        );
        return { signature, byteLength };
      } catch (err) {
        lastErr = err;
        const waitMs = PREFLIGHT_LAG_BACKOFFS_MS[attempt];
        if (waitMs !== undefined && isTransientPreflightAccountLag(err)) {
          await new Promise((r) => setTimeout(r, waitMs));
          continue;
        }
        throw err;
      }
    }
    throw lastErr instanceof Error ? lastErr : new Error(String(lastErr));
  }

  private async loadVaultOrThrow(vaultPda: PublicKey): Promise<DecodedPositionVault> {
    const info = await this.connection.getAccountInfo(vaultPda, "confirmed");
    if (!info || !info.owner.equals(this.programId)) {
      throw new Error(`PositionVault PDA not found or wrong owner: ${vaultPda.toBase58()}`);
    }
    const decoded = decodePositionVault(info.data);
    if (!decoded) {
      throw new Error(`Invalid ZAPPOS01 PositionVault data at ${vaultPda.toBase58()}`);
    }
    return decoded;
  }

  private async discoverBestSolPool(tokenMint: PublicKey): Promise<PublicKey> {
    const url = `https://dlmm-api.meteora.ag/pair/all_by_groups?search_term=${encodeURIComponent(
      tokenMint.toBase58()
    )}&limit=20`;
    const res = await fetch(url, { signal: AbortSignal.timeout(8_000) });
    if (!res.ok) {
      throw new Error(`Meteora API HTTP ${res.status} — pass --pool <lbPair> explicitly`);
    }
    const json = (await res.json()) as {
      groups?: Array<{
        pairs?: Array<{
          address: string;
          mint_x: string;
          mint_y: string;
          liquidity?: string;
          fees_24h?: number;
        }>;
      }>;
    };
    const mintStr = tokenMint.toBase58();
    const wsolStr = WSOL_MINT.toBase58();
    const candidates = (json.groups ?? [])
      .flatMap((g) => g.pairs ?? [])
      .filter(
        (p) =>
          (p.mint_x === mintStr && p.mint_y === wsolStr) ||
          (p.mint_y === mintStr && p.mint_x === wsolStr)
      )
      .sort((a, b) => Number(b.liquidity ?? 0) - Number(a.liquidity ?? 0));

    if (candidates.length === 0) {
      throw new Error(`No graduated Meteora DLMM SOL pool found for ${mintStr} — pass --pool <lbPair>`);
    }
    return new PublicKey(candidates[0]!.address);
  }

  /**
   * 1. `status`: Scans live `BFsp8HhY...` (`ZAPPOS01`, `memcmp(8, wallet)`) directly on-chain.
   */
  public async status(wallet?: PublicKey): Promise<ProVaultStatus[]> {
    const targetOwner = wallet ?? this.requireOwner().publicKey;
    const rawVaults = await this.connection.getProgramAccounts(this.programId, {
      commitment: "confirmed",
      filters: [
        { dataSize: POS_VAULT_SIZE },
        // R3-CRIT-1 FIX: Solana RPC memcmp.bytes MUST be base58-encoded (raw ASCII "ZAPPOS01" contains illegal '0'!)
        { memcmp: { offset: 0, bytes: bs58.encode(POS_VAULT_DISC) } },
        { memcmp: { offset: 8, bytes: targetOwner.toBase58() } },
      ],
    });

    const out: ProVaultStatus[] = [];
    for (const item of rawVaults) {
      const v = decodePositionVault(item.account.data);
      if (!v || v.status !== STATUS_OPEN) continue;

      const dlmm = await DLMM.create(this.connection, v.lbPair);
      const activeBin = await dlmm.getActiveBin();
      const tokenProgramId = await this.resolveTokenProgramId(v.tokenMint);
      const mintInfo = await getMint(this.connection, v.tokenMint, "confirmed", tokenProgramId).catch(
        () => null
      );
      const isTokenX = dlmm.lbPair.tokenXMint.equals(v.tokenMint);
      const binStep = Number(dlmm.lbPair.binStep);

      const vaultTokenAta = getAssociatedTokenAddressSync(v.tokenMint, item.pubkey, true, tokenProgramId);
      const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, item.pubkey, true, TOKEN_PROGRAM_ID);
      const [posObj, tokAcc, wsolAcc] = await Promise.all([
        dlmm.getPosition(v.position).catch(() => null),
        getAccount(this.connection, vaultTokenAta, "confirmed", tokenProgramId).catch(() => null),
        getAccount(this.connection, vaultWsolAta, "confirmed", TOKEN_PROGRAM_ID).catch(() => null),
      ]);
      if (!posObj) continue;

      let posX = 0n;
      let posY = 0n;
      let bidMin: number | null = null;
      let bidMax: number | null = null;
      let askMin: number | null = null;
      let askMax: number | null = null;

      for (const bd of posObj.positionData.positionBinData) {
        const bx = BigInt(bd.positionXAmount || "0");
        const by = BigInt(bd.positionYAmount || "0");
        posX += bx;
        posY += by;
        const tokAmt = isTokenX ? bx : by;
        const solAmt = isTokenX ? by : bx;
        if (solAmt > 0n) {
          if (bidMin === null || bd.binId < bidMin) bidMin = bd.binId;
          if (bidMax === null || bd.binId > bidMax) bidMax = bd.binId;
        }
        if (tokAmt > 0n) {
          if (askMin === null || bd.binId < askMin) askMin = bd.binId;
          if (askMax === null || bd.binId > askMax) askMax = bd.binId;
        }
      }

      const feeX = BigInt(posObj.positionData.feeX?.toString() ?? "0");
      const feeY = BigInt(posObj.positionData.feeY?.toString() ?? "0");

      out.push({
        vaultPda: item.pubkey.toBase58(),
        positionPubkey: v.position.toBase58(),
        poolAddress: v.lbPair.toBase58(),
        tokenMint: v.tokenMint.toBase58(),
        tokenDecimals: mintInfo?.decimals ?? 6,
        owner: v.owner.toBase58(),
        strategyCode: v.strategyCode,
        lockState: v.ownerLocked ? "SOVEREIGN_LOCKED" : "KEEPER_UNLOCKED",
        ownerLocked: v.ownerLocked,
        isTokenX,
        binStep,
        activeBinId: activeBin.binId,
        lowerBinId: posObj.positionData.lowerBinId,
        upperBinId: posObj.positionData.upperBinId,
        posTokenRaw: isTokenX ? posX : posY,
        posSolLamports: isTokenX ? posY : posX,
        ataTokenRaw: tokAcc?.amount ?? 0n,
        ataSolLamports: wsolAcc?.amount ?? 0n,
        pendingFeeTokenRaw: isTokenX ? feeX : feeY,
        pendingFeeSolLamports: isTokenX ? feeY : feeX,
        bidBins: bidMin !== null && bidMax !== null ? [bidMin, bidMax] : null,
        askBins: askMin !== null && askMax !== null ? [askMin, askMax] : null,
      });
    }
    return out;
  }

  /**
   * 2. `open`: Flow B 100% Zero-Trust Direct On-Chain Open signed by `owner` (`0%` fee).
   */
  public async open(params: {
    mint: PublicKey;
    pool?: PublicKey;
    amountTokens: string | "ALL";
    solLamports?: bigint;
    strategy?: ProShapeName;
    lowerPct?: number;
    upperPct?: number;
    lowerBin?: number;
    upperBin?: number;
    lock?: boolean;
    altAddress?: PublicKey | null;
    dryRun?: boolean;
  }): Promise<{
    vaultPda: string;
    positionPubkey: string;
    poolAddress: string;
    lowerBinId: number;
    upperBinId: number;
    activeBinId: number;
    ownerLocked: boolean;
    signatures: string[];
  }> {
    const owner = this.requireOwner();
    const lockVault = params.lock ?? true;
    const poolPk = params.pool ?? (await this.discoverBestSolPool(params.mint));
    const tokenProgramId = await this.resolveTokenProgramId(params.mint);
    const mintInfo = await getMint(this.connection, params.mint, "confirmed", tokenProgramId);
    const dlmm = await DLMM.create(this.connection, poolPk);
    const activeBin = await dlmm.getActiveBin();
    const isTokenX = dlmm.lbPair.tokenXMint.equals(params.mint);
    const binStep = Number(dlmm.lbPair.binStep);

    // Resolve owner's token deposit amount
    const ownerTokenAta = getAssociatedTokenAddressSync(
      params.mint,
      owner.publicKey,
      true,
      tokenProgramId
    );
    let tokenRaw = 0n;
    if (params.amountTokens.toUpperCase() === "ALL") {
      const acc = await getAccount(this.connection, ownerTokenAta, "confirmed", tokenProgramId);
      tokenRaw = acc.amount;
    } else {
      const uiVal = Number(params.amountTokens);
      if (!Number.isFinite(uiVal) || uiVal < 0) {
        throw new Error(`Invalid --amount value: ${params.amountTokens}`);
      }
      tokenRaw = BigInt(Math.floor(uiVal * 10 ** mintInfo.decimals));
    }
    const solLamports = params.solLamports ?? 0n;
    if (solLamports < 0n) {
      throw new Error(`Invalid solLamports (${solLamports.toString()}): must be >= 0`);
    }
    if (tokenRaw === 0n && solLamports === 0n) {
      throw new Error("Must deposit > 0 tokens or > 0 SOL");
    }

    // Compute exact 69-bin PositionV2 envelope
    let lowerBinId: number;
    let upperBinId: number;
    if (params.lowerBin !== undefined && params.upperBin !== undefined) {
      lowerBinId = params.lowerBin;
      upperBinId = params.upperBin;
    } else {
      const downBins =
        params.lowerPct !== undefined
          ? computeBinSpanForPct(Math.abs(params.lowerPct) / 100, binStep, 34)
          : 34;
      const upBins =
        params.upperPct !== undefined
          ? computeBinSpanForPct(Math.abs(params.upperPct) / 100, binStep, 34)
          : 34;
      lowerBinId = activeBin.binId - downBins;
      upperBinId = activeBin.binId + upBins;
    }
    if (upperBinId - lowerBinId + 1 > MAX_SINGLE_POSITION_BINS) {
      upperBinId = lowerBinId + MAX_SINGLE_POSITION_BINS - 1;
    }

    const positionKp = Keypair.generate();
    const [vaultPda] = derivePositionVaultPda(owner.publicKey, positionKp.publicKey, this.programId);

    if (params.dryRun) {
      return {
        vaultPda: vaultPda.toBase58(),
        positionPubkey: positionKp.publicKey.toBase58(),
        poolAddress: poolPk.toBase58(),
        lowerBinId,
        upperBinId,
        activeBinId: activeBin.binId,
        ownerLocked: lockVault,
        signatures: ["DRY_RUN_OPEN"],
      };
    }

    const vaultTokenAta = getAssociatedTokenAddressSync(
      params.mint,
      vaultPda,
      true,
      tokenProgramId
    );
    const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPda, true, TOKEN_PROGRAM_ID);

    // Tx 1: InitPositionVault (Ix 2) + vault ATAs + fund vault ATAs from owner + SetVaultLock(1)
    const initTx = new Transaction();
    initTx.add(
      buildInitPositionVaultIx({
        programId: this.programId,
        payer: owner.publicKey,
        owner: owner.publicKey,
        position: positionKp.publicKey,
        lbPair: poolPk,
        tokenMint: params.mint,
        strategyCode: 3, // MM
      })
    );
    initTx.add(
      createAssociatedTokenAccountIdempotentInstruction(
        owner.publicKey,
        vaultTokenAta,
        vaultPda,
        params.mint,
        tokenProgramId
      ),
      createAssociatedTokenAccountIdempotentInstruction(
        owner.publicKey,
        vaultWsolAta,
        vaultPda,
        WSOL_MINT,
        TOKEN_PROGRAM_ID
      )
    );
    if (tokenRaw > 0n) {
      initTx.add(
        createTransferCheckedInstruction(
          ownerTokenAta,
          params.mint,
          vaultTokenAta,
          owner.publicKey,
          tokenRaw,
          mintInfo.decimals,
          [],
          tokenProgramId
        )
      );
    }
    if (solLamports > 0n) {
      initTx.add(
        SystemProgram.transfer({
          fromPubkey: owner.publicKey,
          toPubkey: vaultWsolAta,
          lamports: solLamports,
        }),
        createSyncNativeInstruction(vaultWsolAta, TOKEN_PROGRAM_ID)
      );
    }
    if (lockVault) {
      initTx.add(
        buildSetVaultLockIx({
          programId: this.programId,
          owner: owner.publicKey,
          position: positionKp.publicKey,
          locked: true,
        })
      );
    }
    this.prependComputeBudget(initTx, 250_000);
    const sig1 = await sendAndConfirmTransaction(this.connection, initTx, [owner], {
      commitment: "confirmed",
      maxRetries: 3,
    });

    // R3-HIGH-5 + R4-HIGH-2 FIX: Enforce `waitForAccountOwner` visibility of the new vault PDA,
    // read ACTUAL post-transfer `vaultTokenAta` balance (Token-2022 TransferFeeConfig safe!),
    // and surface exact recovery command if Tx 2 ever fails after Tx 1 funded the vault.
    const vaultVisible = await this.waitForAccountOwner(vaultPda, this.programId, 6_000);
    if (!vaultVisible) {
      throw new Error(
        `Timed out waiting for RPC visibility of PositionVault ${vaultPda.toBase58()} after Tx 1 (${sig1}). If PositionV2 was not created, recover 100% of funds at 0% fee via: zaplabs-pro close --vault ${vaultPda.toBase58()}`
      );
    }
    let actualDepositTokenRaw = tokenRaw;
    if (tokenRaw > 0n) {
      const fundedVaultTokAcc = await getAccount(
        this.connection,
        vaultTokenAta,
        "confirmed",
        tokenProgramId
      ).catch(() => null);
      if (fundedVaultTokAcc && fundedVaultTokAcc.amount < actualDepositTokenRaw) {
        actualDepositTokenRaw = fundedVaultTokAcc.amount;
      }
    }

    // Tx 2: Meteora initializePositionAndAddLiquidityByStrategy wrapped in Pinocchio Ix 3 (v0 + Protocol ALT!)
    const signatures = [sig1];
    try {
      const totalXAmount = new BN((isTokenX ? actualDepositTokenRaw : solLamports).toString());
      const totalYAmount = new BN((isTokenX ? solLamports : actualDepositTokenRaw).toString());
      const meteoraTx = await dlmm.initializePositionAndAddLiquidityByStrategy({
        positionPubKey: positionKp.publicKey,
        user: vaultPda,
        totalXAmount,
        totalYAmount,
        strategy: {
          minBinId: lowerBinId,
          maxBinId: upperBinId,
          strategyType: toStrategyType(params.strategy ?? "spot"),
        },
        slippage: 2,
      });

      // R3-CRIT-3 + R4-HIGH-2 FIX: Strip ONLY Meteora SDK's redundant vaultPda->vaultWsolAta wrap & SyncNative
      const { setupInstructions, vaultCpiInstructions } = translateMeteoraInstructionsForOwnerVault({
        programId: this.programId,
        owner: owner.publicKey,
        position: positionKp.publicKey,
        vaultPda,
        instructions: meteoraTx.instructions,
        skipVaultWsolWrap: solLamports > 0n,
      });

      if (setupInstructions.length > 0) {
        const setupTx = new Transaction().add(...setupInstructions);
        this.prependComputeBudget(setupTx, 300_000);
        signatures.push(
          await sendAndConfirmTransaction(this.connection, setupTx, [owner], {
            commitment: "confirmed",
            maxRetries: 3,
          })
        );
      }

      // R3-CRIT-4 + R3-HIGH-5 FIX: Compile openTx as v0 with Protocol ALT + lag retries
      const alts = await this.loadAlt(params.altAddress);
      const openRes = await this.sendV0WithLagRetry({
        instructions: vaultCpiInstructions,
        signers: [owner, positionKp],
        alts,
        cuLimit: 500_000,
        label: "Open vault position",
      });
      signatures.push(openRes.signature);
    } catch (tx2Err) {
      const msg = tx2Err instanceof Error ? tx2Err.message : String(tx2Err);
      throw new Error(
        `Open Tx 2 failed after Vault PDA ${vaultPda.toBase58()} was funded in Tx 1 (${sig1}): ${msg}. Recover 100% of tokens + SOL at 0% fee via: zaplabs-pro close --vault ${vaultPda.toBase58()}`
      );
    }

    return {
      vaultPda: vaultPda.toBase58(),
      positionPubkey: positionKp.publicKey.toBase58(),
      poolAddress: poolPk.toBase58(),
      lowerBinId,
      upperBinId,
      activeBinId: activeBin.binId,
      ownerLocked: lockVault,
      signatures,
    };
  }

  /**
   * 3. `lock` / `unlock`: Sets `vd[139]` (`SetVaultLock`, Ix 7) signed strictly by `owner`.
   */
  public async setLock(params: {
    vault: PublicKey | "ALL";
    locked: boolean;
    dryRun?: boolean;
  }): Promise<Array<{ vaultPda: string; locked: boolean; signature: string }>> {
    const owner = this.requireOwner();
    const targets: Array<{ vaultPda: PublicKey; position: PublicKey }> = [];

    if (params.vault === "ALL") {
      const list = await this.status(owner.publicKey);
      for (const item of list) {
        targets.push({
          vaultPda: new PublicKey(item.vaultPda),
          position: new PublicKey(item.positionPubkey),
        });
      }
    } else {
      const v = await this.loadVaultOrThrow(params.vault);
      if (!v.owner.equals(owner.publicKey)) {
        throw new Error(`Vault ${params.vault.toBase58()} is owned by ${v.owner.toBase58()}, not ${owner.publicKey.toBase58()}`);
      }
      targets.push({ vaultPda: params.vault, position: v.position });
    }

    const results: Array<{ vaultPda: string; locked: boolean; signature: string }> = [];
    for (const t of targets) {
      if (params.dryRun) {
        results.push({ vaultPda: t.vaultPda.toBase58(), locked: params.locked, signature: "DRY_RUN_LOCK" });
        continue;
      }
      const tx = new Transaction().add(
        buildSetVaultLockIx({
          programId: this.programId,
          owner: owner.publicKey,
          position: t.position,
          locked: params.locked,
        })
      );
      this.prependComputeBudget(tx, 60_000);
      const sig = await sendAndConfirmTransaction(this.connection, tx, [owner], {
        commitment: "confirmed",
        maxRetries: 3,
      });
      results.push({ vaultPda: t.vaultPda.toBase58(), locked: params.locked, signature: sig });
    }
    return results;
  }

  /**
   * 4. `requote`: Single atomic in-place v0 rebalance (`<= 1232B`, `shouldClaimAndClose: false`,
   *    `skipUnwrapSOL: true`, 15 bps haircut on `posRaw` only, zero swaps, zero rent churn).
   */
  public async requote(params: {
    vaultPda: PublicKey;
    bidBins?: [number, number] | null;
    askBins?: [number, number] | null;
    shape?: ProShapeName;
    maxBinSlippage?: number;
    altAddress?: PublicKey | null;
    dryRun?: boolean;
  }): Promise<{
    signature: string;
    byteLength: number;
    plan: ValidatedRequotePlan;
    deployTokenRaw: bigint;
    deploySolLamports: bigint;
  }> {
    const owner = this.requireOwner();
    const v = await this.loadVaultOrThrow(params.vaultPda);
    if (!v.owner.equals(owner.publicKey)) {
      throw new Error(`Vault ${params.vaultPda.toBase58()} owner mismatch`);
    }

    const dlmm = await DLMM.create(this.connection, v.lbPair);
    const [activeBin, posObj] = await Promise.all([
      dlmm.getActiveBin(),
      dlmm.getPosition(v.position),
    ]);
    const isTokenX = dlmm.lbPair.tokenXMint.equals(v.tokenMint);
    const tokenProgramId = await this.resolveTokenProgramId(v.tokenMint);

    const plan = validateInPlaceRequotePlan({
      lowerBinId: posObj.positionData.lowerBinId,
      upperBinId: posObj.positionData.upperBinId,
      activeBinId: activeBin.binId,
      isTokenX,
      bidBins: params.bidBins,
      askBins: params.askBins,
      maxBinSlippage: params.maxBinSlippage ?? 2,
    });

    const vaultTokenAta = getAssociatedTokenAddressSync(
      v.tokenMint,
      params.vaultPda,
      true,
      tokenProgramId
    );
    const vaultWsolAta = getAssociatedTokenAddressSync(
      WSOL_MINT,
      params.vaultPda,
      true,
      TOKEN_PROGRAM_ID
    );
    const [tokAcc, wsolAcc] = await Promise.all([
      getAccount(this.connection, vaultTokenAta, "confirmed", tokenProgramId).catch(() => null),
      getAccount(this.connection, vaultWsolAta, "confirmed", TOKEN_PROGRAM_ID).catch(() => null),
    ]);

    let posX = 0n;
    let posY = 0n;
    for (const bd of posObj.positionData.positionBinData) {
      posX += BigInt(bd.positionXAmount || "0");
      posY += BigInt(bd.positionYAmount || "0");
    }
    const { deployTokenRaw, deploySolLamports } = computeHaircutAmounts({
      posTokenRaw: isTokenX ? posX : posY,
      posSolLamports: isTokenX ? posY : posX,
      ataTokenRaw: tokAcc?.amount ?? 0n,
      ataSolLamports: wsolAcc?.amount ?? 0n,
    });

    // Build atomic v0 instructions: removeLiquidity(shouldClaimAndClose:false, skipUnwrapSOL:true) + addLiquidityByStrategy
    // R3-CRIT-4 FIX: Collect deduplicated setupInstructions (ATA / BinArray init) alongside CPI ixs!
    const rawSetupIxs: TransactionInstruction[] = [];
    const allCpiIxs: TransactionInstruction[] = [];
    const removeTxs = await dlmm.removeLiquidity({
      user: params.vaultPda,
      position: v.position,
      fromBinId: posObj.positionData.lowerBinId,
      toBinId: posObj.positionData.upperBinId,
      bps: new BN(10_000),
      shouldClaimAndClose: false,
      skipUnwrapSOL: true,
    });
    for (const rtx of removeTxs) {
      const tr = translateMeteoraInstructionsForOwnerVault({
        programId: this.programId,
        owner: owner.publicKey,
        position: v.position,
        vaultPda: params.vaultPda,
        instructions: rtx.instructions,
      });
      rawSetupIxs.push(...tr.setupInstructions);
      allCpiIxs.push(...tr.vaultCpiInstructions);
    }

    const strategyType = toStrategyType(params.shape ?? "spot");
    let addIxCount = 0;
    const addSide = async (range: [number, number], xRaw: bigint, yRaw: bigint) => {
      if (xRaw <= 0n && yRaw <= 0n) return;
      const addTx = await dlmm.addLiquidityByStrategy({
        positionPubKey: v.position,
        user: params.vaultPda,
        totalXAmount: new BN(xRaw.toString()),
        totalYAmount: new BN(yRaw.toString()),
        strategy: {
          minBinId: range[0],
          maxBinId: range[1],
          strategyType,
        },
        slippage: plan.maxBinSlippage,
      });
      const tr = translateMeteoraInstructionsForOwnerVault({
        programId: this.programId,
        owner: owner.publicKey,
        position: v.position,
        vaultPda: params.vaultPda,
        instructions: addTx.instructions,
        skipVaultWsolWrap: true, // Vault WSOL is already inside vaultWsolAta from removeLiquidity!
      });
      rawSetupIxs.push(...tr.setupInstructions);
      allCpiIxs.push(...tr.vaultCpiInstructions);
      addIxCount += tr.vaultCpiInstructions.length;
    };

    if (plan.xRange) {
      const xAmt = isTokenX ? deployTokenRaw : deploySolLamports;
      await addSide(plan.xRange, xAmt, 0n);
    }
    if (plan.yRange) {
      const yAmt = isTokenX ? deploySolLamports : deployTokenRaw;
      await addSide(plan.yRange, 0n, yAmt);
    }

    // R3-HIGH-6 FIX: NEVER broadcast removeLiquidity alone if zero addLiquidity instructions were produced!
    if (addIxCount === 0) {
      throw new Error(
        `Refusing requote: zero addLiquidity instructions generated (deployTokenRaw=${deployTokenRaw.toString()}, deploySolLamports=${deploySolLamports.toString()}). Aborting before touching liquidity.`
      );
    }

    const setupIxs = dedupeInstructions(rawSetupIxs);
    // R3-CRIT-4 FIX: Default to mainnet ZapLabs Protocol ALT (`2R3bVDe2...UaKM`)!
    const alts = await this.loadAlt(params.altAddress);

    const buildV0 = async (ixs: TransactionInstruction[]) => {
      const { blockhash, lastValidBlockHeight } = await this.connection.getLatestBlockhash("confirmed");
      const v0Msg = new TransactionMessage({
        payerKey: owner.publicKey,
        recentBlockhash: blockhash,
        instructions: [
          ComputeBudgetProgram.setComputeUnitPrice({ microLamports: this.priorityFeeMicroLamports }),
          ComputeBudgetProgram.setComputeUnitLimit({ units: 650_000 }),
          ...ixs,
        ],
      }).compileToV0Message(alts);
      const v0Tx = new VersionedTransaction(v0Msg);
      v0Tx.sign([owner]);
      return { v0Tx, blockhash, lastValidBlockHeight, byteLength: v0Tx.serialize().length };
    };

    // Pack setup + CPI atomically if <= 1232B; split setup to a pre-tx only if combined exceeds 1232B!
    let splitSetupNeeded = false;
    let built = await buildV0([...setupIxs, ...allCpiIxs]);
    if (setupIxs.length > 0 && built.byteLength > MAX_V0_TX_BYTES) {
      splitSetupNeeded = true;
      built = await buildV0(allCpiIxs);
    }
    if (built.byteLength > MAX_V0_TX_BYTES) {
      throw new Error(
        `Atomic in-place v0 requote is ${built.byteLength}B (> ${MAX_V0_TX_BYTES}B limit). Pass --alt <lookupTablePubkey> or single-sided bins.`
      );
    }

    if (params.dryRun) {
      return {
        signature: "DRY_RUN_REQUOTE",
        byteLength: built.byteLength,
        plan,
        deployTokenRaw,
        deploySolLamports,
      };
    }

    if (splitSetupNeeded && setupIxs.length > 0) {
      const setupTx = new Transaction().add(...setupIxs);
      this.prependComputeBudget(setupTx, 300_000);
      await sendAndConfirmTransaction(this.connection, setupTx, [owner], {
        commitment: "confirmed",
        maxRetries: 3,
      });
      // R4-HIGH-2 FIX: Use sendV0WithLagRetry after split setupTx so Helius 1-slot read-after-write lag
      // on newly created ATAs / BinArrays retries cleanly instead of failing simulation!
      const res = await this.sendV0WithLagRetry({
        instructions: allCpiIxs,
        signers: [owner],
        alts,
        cuLimit: 650_000,
        label: "Atomic requote",
      });
      return {
        signature: res.signature,
        byteLength: res.byteLength,
        plan,
        deployTokenRaw,
        deploySolLamports,
      };
    }

    const sim = await this.connection.simulateTransaction(built.v0Tx, { commitment: "confirmed" });
    if (sim.value.err) {
      throw new Error(`Atomic requote simulation failed: ${JSON.stringify(sim.value.err)}`);
    }

    const signature = await this.connection.sendRawTransaction(built.v0Tx.serialize(), {
      skipPreflight: false,
      preflightCommitment: "confirmed",
      maxRetries: 3,
    });
    await this.connection.confirmTransaction(
      { signature, blockhash: built.blockhash, lastValidBlockHeight: built.lastValidBlockHeight },
      "confirmed"
    );

    return { signature, byteLength: built.byteLength, plan, deployTokenRaw, deploySolLamports };
  }

  /**
   * 5. `claim`: Owner-signed fee + reward harvest (`0%` fee!) with frozen-ATA SOL-only fallback.
   */
  public async claim(params: {
    vaultPda: PublicKey;
    dryRun?: boolean;
  }): Promise<{ signatures: string[]; frozenFallbackUsed: boolean }> {
    const owner = this.requireOwner();
    const v = await this.loadVaultOrThrow(params.vaultPda);
    if (!v.owner.equals(owner.publicKey)) {
      throw new Error(`Vault ${params.vaultPda.toBase58()} owner mismatch`);
    }
    if (params.dryRun) {
      return { signatures: ["DRY_RUN_CLAIM"], frozenFallbackUsed: false };
    }

    const treasury = await this.resolveTreasury();
    const tokenProgramId = await this.resolveTokenProgramId(v.tokenMint);
    const mintInfo = await getMint(this.connection, v.tokenMint, "confirmed", tokenProgramId);
    const dlmm = await DLMM.create(this.connection, v.lbPair);
    const posObj = await dlmm.getPosition(v.position);

    let claimTxs: Transaction[] = [];
    try {
      claimTxs = await dlmm.claimAllRewardsByPosition({ owner: params.vaultPda, position: posObj });
    } catch {
      claimTxs = await dlmm.claimSwapFee({ owner: params.vaultPda, position: posObj }).catch(() => []);
    }

    const signatures: string[] = [];
    for (const rawTx of claimTxs) {
      const tr = translateMeteoraInstructionsForOwnerVault({
        programId: this.programId,
        owner: owner.publicKey,
        position: v.position,
        vaultPda: params.vaultPda,
        instructions: rawTx.instructions,
      });
      const tx = new Transaction().add(...tr.setupInstructions, ...tr.vaultCpiInstructions);
      if (tx.instructions.length > 0) {
        this.prependComputeBudget(tx, 350_000);
        signatures.push(
          await sendAndConfirmTransaction(this.connection, tx, [owner], {
            commitment: "confirmed",
            maxRetries: 3,
          })
        );
      }
    }

    const settleRes = await this.settleVaultToOwner({
      owner,
      vaultPda: params.vaultPda,
      vault: v,
      treasury,
      tokenProgramId,
      tokenDecimals: mintInfo.decimals,
      closeVault: false,
    });
    signatures.push(...settleRes.signatures);
    return { signatures, frozenFallbackUsed: settleRes.frozenFallbackUsed };
  }

  /**
   * 6. `close`: Owner-signed 100% exit (`0%` fee!).
   *    Includes Round-1 empty-position fee claim before `closePositionIfEmpty` AND
   *    Round-2 `R2-HIGH-3` frozen-ATA SOL-settlement isolation!
   */
  public async close(params: {
    vaultPda: PublicKey;
    dryRun?: boolean;
  }): Promise<{ signatures: string[]; frozenFallbackUsed: boolean }> {
    const owner = this.requireOwner();
    const v = await this.loadVaultOrThrow(params.vaultPda);
    if (!v.owner.equals(owner.publicKey)) {
      throw new Error(`Vault ${params.vaultPda.toBase58()} owner mismatch`);
    }
    if (params.dryRun) {
      return { signatures: ["DRY_RUN_CLOSE"], frozenFallbackUsed: false };
    }

    const treasury = await this.resolveTreasury();
    const tokenProgramId = await this.resolveTokenProgramId(v.tokenMint);
    const mintInfo = await getMint(this.connection, v.tokenMint, "confirmed", tokenProgramId);
    const signatures: string[] = [];

    const posInfo = await this.connection.getAccountInfo(v.position, "confirmed");
    if (posInfo) {
      const dlmm = await DLMM.create(this.connection, v.lbPair);
      const posObj = await dlmm.getPosition(v.position);
      const isEmpty = readPositionV2TotalLiquidityShares(posInfo.data) === 0n;
      let rawTxs: Transaction[];
      if (isEmpty) {
        // R1-HIGH-3: Always drain pending fees/rewards BEFORE closePositionIfEmpty!
        let claimTxs: Transaction[] = [];
        try {
          claimTxs = await dlmm.claimAllRewardsByPosition({ owner: params.vaultPda, position: posObj });
        } catch {
          claimTxs = await dlmm.claimSwapFee({ owner: params.vaultPda, position: posObj }).catch(() => []);
        }
        const closeTx = await dlmm.closePositionIfEmpty({ owner: params.vaultPda, position: posObj });
        rawTxs = [...claimTxs, closeTx];
      } else {
        rawTxs = await dlmm.removeLiquidity({
          user: params.vaultPda,
          position: v.position,
          fromBinId: posObj.positionData.lowerBinId,
          toBinId: posObj.positionData.upperBinId,
          bps: new BN(10_000),
          shouldClaimAndClose: true,
          skipUnwrapSOL: false,
        });
      }

      for (const rawTx of rawTxs) {
        const tr = translateMeteoraInstructionsForOwnerVault({
          programId: this.programId,
          owner: owner.publicKey,
          position: v.position,
          vaultPda: params.vaultPda,
          instructions: rawTx.instructions,
        });
        const tx = new Transaction().add(...tr.setupInstructions, ...tr.vaultCpiInstructions);
        if (tx.instructions.length > 0) {
          this.prependComputeBudget(tx, 450_000);
          signatures.push(
            await sendAndConfirmTransaction(this.connection, tx, [owner], {
              commitment: "confirmed",
              maxRetries: 3,
            })
          );
        }
      }
    }

    const settleRes = await this.settleVaultToOwner({
      owner,
      vaultPda: params.vaultPda,
      vault: v,
      treasury,
      tokenProgramId,
      tokenDecimals: mintInfo.decimals,
      closeVault: true,
    });
    signatures.push(...settleRes.signatures);
    return { signatures, frozenFallbackUsed: settleRes.frozenFallbackUsed };
  }

  /**
   * Shared frozen-ATA-safe settlement helper (`R2-HIGH-3`):
   * Checks `isFrozen` on both `vaultTokenAta` and `ownerTokenAta` AND catches `Account is frozen`
   * to retry SOL-only `closeWsolAta + SettleSolToOwner` so a hostile mint can NEVER trap owner's SOL!
   */
  private async settleVaultToOwner(params: {
    owner: Keypair;
    vaultPda: PublicKey;
    vault: DecodedPositionVault;
    treasury: PublicKey;
    tokenProgramId: PublicKey;
    tokenDecimals: number;
    closeVault: boolean;
  }): Promise<{ signatures: string[]; frozenFallbackUsed: boolean }> {
    const { owner, vaultPda, vault, treasury, tokenProgramId, tokenDecimals, closeVault } = params;
    const vaultTokenAta = getAssociatedTokenAddressSync(
      vault.tokenMint,
      vaultPda,
      true,
      tokenProgramId
    );
    const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPda, true, TOKEN_PROGRAM_ID);
    const ownerTokenAta = getAssociatedTokenAddressSync(
      vault.tokenMint,
      owner.publicKey,
      true,
      tokenProgramId
    );

    const [wsolInfo, tokenInfo, vaultInfo] = await Promise.all([
      this.connection.getAccountInfo(vaultWsolAta, "confirmed"),
      this.connection.getAccountInfo(vaultTokenAta, "confirmed"),
      this.connection.getAccountInfo(vaultPda, "confirmed"),
    ]);

    const settleTx = new Transaction();
    if (wsolInfo) {
      settleTx.add(
        buildCloseVaultTokenAccountIx({
          programId: this.programId,
          owner: owner.publicKey,
          position: vault.position,
          vaultAta: vaultWsolAta,
          lamportDest: vaultPda,
          tokenProgramId: TOKEN_PROGRAM_ID,
        })
      );
    }

    let tokenAtaFrozen = false;
    let tokensSweptRaw = 0n;
    if (tokenInfo) {
      const vaultTokAcc = await getAccount(
        this.connection,
        vaultTokenAta,
        "confirmed",
        tokenProgramId
      ).catch(() => null);
      tokensSweptRaw = vaultTokAcc?.amount ?? 0n;
      if (vaultTokAcc?.isFrozen) tokenAtaFrozen = true;
      if (!tokenAtaFrozen && tokensSweptRaw > 0n) {
        const ownerTokAcc = await getAccount(
          this.connection,
          ownerTokenAta,
          "confirmed",
          tokenProgramId
        ).catch(() => null);
        if (ownerTokAcc?.isFrozen) tokenAtaFrozen = true;
      }

      if (!tokenAtaFrozen) {
        if (tokensSweptRaw > 0n) {
          settleTx.add(
            createAssociatedTokenAccountIdempotentInstruction(
              owner.publicKey,
              ownerTokenAta,
              owner.publicKey,
              vault.tokenMint,
              tokenProgramId
            ),
            buildSweepTokenToOwnerIx({
              programId: this.programId,
              owner: owner.publicKey,
              position: vault.position,
              vaultAta: vaultTokenAta,
              ownerAta: ownerTokenAta,
              tokenMint: vault.tokenMint,
              tokenProgramId,
              decimals: tokenDecimals,
              amountRaw: 0n,
            })
          );
        }
        if (closeVault) {
          settleTx.add(
            buildCloseVaultTokenAccountIx({
              programId: this.programId,
              owner: owner.publicKey,
              position: vault.position,
              vaultAta: vaultTokenAta,
              lamportDest: owner.publicKey,
              tokenProgramId,
            })
          );
        }
      }
    }

    if (vaultInfo) {
      settleTx.add(
        buildSettleSolToOwnerIx({
          programId: this.programId,
          owner: owner.publicKey,
          position: vault.position,
          treasury,
          closeVault: closeVault && !tokenAtaFrozen,
          includePositionCheck: closeVault,
        })
      );
    }

    if (settleTx.instructions.length === 0) {
      return { signatures: [], frozenFallbackUsed: tokenAtaFrozen };
    }

    this.prependComputeBudget(settleTx, 250_000);
    try {
      const sig = await sendAndConfirmTransaction(this.connection, settleTx, [owner], {
        commitment: "confirmed",
        maxRetries: 3,
      });
      return { signatures: [sig], frozenFallbackUsed: tokenAtaFrozen };
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      if (vaultInfo && !tokenAtaFrozen && /account is frozen|custom program error: 0x11/i.test(msg)) {
        const solOnlyTx = new Transaction();
        if (wsolInfo) {
          solOnlyTx.add(
            buildCloseVaultTokenAccountIx({
              programId: this.programId,
              owner: owner.publicKey,
              position: vault.position,
              vaultAta: vaultWsolAta,
              lamportDest: vaultPda,
              tokenProgramId: TOKEN_PROGRAM_ID,
            })
          );
        }
        solOnlyTx.add(
          buildSettleSolToOwnerIx({
            programId: this.programId,
            owner: owner.publicKey,
            position: vault.position,
            treasury,
            closeVault: false,
            includePositionCheck: closeVault,
          })
        );
        this.prependComputeBudget(solOnlyTx, 200_000);
        const sig = await sendAndConfirmTransaction(this.connection, solOnlyTx, [owner], {
          commitment: "confirmed",
          maxRetries: 3,
        });
        return { signatures: [sig], frozenFallbackUsed: true };
      }
      throw err;
    }
  }
}
