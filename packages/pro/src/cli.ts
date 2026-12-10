#!/usr/bin/env node
/**
 * ZapLabs Sovereign Pro CLI (`zaplabs-pro`)
 * Standalone zero-trust CLI for direct owner-signed Pinocchio v1.2 vaults (`BFsp8HhY...`).
 * Works natively under both Node.js (`dist/cli.js`) and Bun (`src/cli.ts`).
 */
import { linkSync, readFileSync, statSync, unlinkSync, writeFileSync } from "fs";
import { tmpdir } from "os";
import { join, resolve } from "path";
import { pathToFileURL } from "url";
import { PublicKey } from "@solana/web3.js";
import { assertNotRawSecretArg, loadKeypairFromFile } from "./keypair.js";
import {
  ZapLabsProClient,
  computeActivePriceSolPerToken,
  runProStrategyTick,
  type ProShapeName,
  type ProStrategyFn,
} from "./sdk.js";
import { executePermissionlessCrank, scanCrankableVaults } from "./crank.js";
import { Connection } from "@solana/web3.js";

function parseBinRange(raw: string): [number, number] {
  const m = raw.trim().match(/^(-?\d+)\.\.(-?\d+)$/);
  if (!m) {
    throw new Error(`Invalid bin range "${raw}" (expected format: -660..-640)`);
  }
  return [Number(m[1]), Number(m[2])];
}

function parseFiniteNumber(label: string, raw: string, opts?: { min?: number; int?: boolean }): number {
  const n = Number(raw);
  if (!Number.isFinite(n)) {
    throw new Error(`Invalid ${label}="${raw}": must be a finite number`);
  }
  if (opts?.int && !Number.isInteger(n)) {
    throw new Error(`Invalid ${label}="${raw}": must be an integer`);
  }
  if (opts?.min !== undefined && n < opts.min) {
    throw new Error(`Invalid ${label}="${raw}": must be >= ${opts.min}`);
  }
  return n;
}

function parseFlags(argv: string[]): { cmd: string; flags: Record<string, string | boolean> } {
  // R3-HIGH-8 FIX: Screen ALL CLI arguments for accidentally pasted raw private keys!
  for (const token of argv) {
    assertNotRawSecretArg(token);
  }
  const cmd = argv[0] ?? "help";
  const flags: Record<string, string | boolean> = {};
  for (let i = 1; i < argv.length; i++) {
    const token = argv[i]!;
    if (!token.startsWith("--")) continue;
    const eq = token.indexOf("=");
    if (eq > 0) {
      const k = token.slice(2, eq);
      const v = token.slice(eq + 1);
      flags[k] = v;
    } else {
      const k = token.slice(2);
      const next = argv[i + 1];
      if (next !== undefined && !next.startsWith("--")) {
        flags[k] = next;
        i++;
      } else {
        flags[k] = true;
      }
    }
  }
  return { cmd, flags };
}

/**
 * R3-HIGH-8 + R4-HIGH-1 FIX: Atomic POSIX hardlink PID lockfile guard (`writeFileSync(tmp)` + `linkSync(tmp, lockPath)`).
 * Eliminates the 0-byte `open("wx")` -> `write(pid)` race window where a concurrent startup could read an empty file
 * and unlink the winner's live lockfile! Also guards `< 2s` old lockfiles from premature reclamation.
 */
export function acquireVaultRunLock(vaultPda: string): () => void {
  const lockPath = join(tmpdir(), `zaplabs-pro-run-${vaultPda}.lock`);
  const tryAtomicLink = (): boolean => {
    const tmpPath = `${lockPath}.tmp.${process.pid}.${Date.now()}.${Math.random().toString(36).slice(2, 8)}`;
    writeFileSync(tmpPath, `${process.pid}\n`, { mode: 0o600 });
    try {
      linkSync(tmpPath, lockPath);
      return true;
    } catch (err) {
      const code = (err as { code?: string })?.code;
      if (code === "EEXIST") return false;
      throw err;
    } finally {
      try {
        unlinkSync(tmpPath);
      } catch {}
    }
  };

  if (!tryAtomicLink()) {
    let existingPid = NaN;
    let lockAgeMs = Infinity;
    try {
      const st = statSync(lockPath);
      lockAgeMs = Date.now() - st.mtimeMs;
      existingPid = Number(readFileSync(lockPath, "utf8").trim());
    } catch {
      existingPid = NaN;
    }
    let alive = false;
    if (Number.isInteger(existingPid) && existingPid > 0) {
      try {
        process.kill(existingPid, 0);
        alive = true;
      } catch {
        alive = false;
      }
    }
    if (alive || lockAgeMs < 2_000) {
      throw new Error(
        `Another zaplabs-pro runner (${
          alive ? `PID ${existingPid}` : "starting up"
        }) is already active on vault ${vaultPda} (${lockPath}). Stop it before launching a second instance.`
      );
    }
    // Stale lockfile from crashed/SIGKILLed process (>2s old & PID dead) — reclaim cleanly
    try {
      unlinkSync(lockPath);
    } catch {}
    if (!tryAtomicLink()) {
      throw new Error(`Concurrent lock contention on vault ${vaultPda} (${lockPath})`);
    }
  }

  let released = false;
  return () => {
    if (released) return;
    released = true;
    try {
      // Only unlink if we still own the lockfile
      const curPid = Number(readFileSync(lockPath, "utf8").trim());
      if (curPid === process.pid) {
        unlinkSync(lockPath);
      }
    } catch {}
  };
}

/**
 * R4-MED-1 FIX: Cleanly loads a user strategy file across `.mjs`, `.js`, `.cjs`, and `.ts`
 * under both Bun and Node.js v22+, unwrapping CJS default objects (`module.exports = { strategy }`)
 * and emitting actionable guidance if Node is invoked on raw `.ts` without `--experimental-strip-types`.
 */
export async function loadStrategyModule(filePath: string): Promise<ProStrategyFn> {
  const absPath = resolve(filePath);
  const modUrl = pathToFileURL(absPath).href;
  let mod: unknown;
  try {
    mod = await import(modUrl);
  } catch (err) {
    const code = (err as { code?: string })?.code;
    const msg = err instanceof Error ? err.message : String(err);
    if (absPath.endsWith(".ts") && (code === "ERR_UNKNOWN_FILE_EXTENSION" || /Unknown file extension/i.test(msg))) {
      throw new Error(
        `Node.js cannot import TypeScript strategy "${filePath}" without type stripping. Either pass a .mjs/.cjs strategy file (e.g. examples/custom-ping-pong.mjs), run with \`node --experimental-strip-types\`, or run with Bun.`
      );
    }
    throw err;
  }

  const m = mod as {
    strategy?: unknown;
    default?: unknown;
  };
  const nestedDefault =
    m.default && typeof m.default === "object"
      ? (m.default as { strategy?: unknown; default?: unknown })
      : null;

  const candidate =
    typeof m.strategy === "function"
      ? m.strategy
      : typeof m.default === "function"
        ? m.default
        : typeof nestedDefault?.strategy === "function"
          ? nestedDefault.strategy
          : typeof nestedDefault?.default === "function"
            ? nestedDefault.default
            : null;

  if (!candidate) {
    throw new Error(
      `Strategy file ${filePath} must export a default function or named \`strategy\` function`
    );
  }
  return candidate as ProStrategyFn;
}

function printHelp(): void {
  console.log(`ZapLabs Sovereign Pro CLI (@zaplabs/pro) — Pinocchio v1.2 (BFsp8HhY...)

GLOBAL FLAGS:
  --rpc <url>                 Solana RPC URL (or SOLANA_RPC_URL)
  --keypair <path>            Path to chmod-600 keypair file (or SOLANA_KEYPAIR; NEVER raw keys)
  --allow-insecure-perms      Override 0600 keypair permission check (not recommended)
  --dry-run                   Build & validate plan without broadcasting

COMMANDS:
  status [--wallet <pubkey>]
      Scan BFsp8HhY... on-chain & print live bins, Bid/Ask walls, fees, and lock state.

  open --mint <CA> --amount <tokens|ALL> [--sol <sol>] [--pool <lbPair>]
       [--strategy spot|curve|bid-ask] [--lower-pct 25 --upper-pct 25]
       [--lower-bin <id> --upper-bin <id>] [--alt <pubkey>] [--lock] [--no-lock]
      Flow B direct on-chain open (0% fee, default --lock true -> SetVaultLock(1)).

  lock --vault <vaultPda|ALL>
  unlock --vault <vaultPda>
      Toggle owner_locked (vd[139]) on-chain to lock out or re-enable ZapLabs keepers.

  requote --vault <vaultPda> [--bid-bins <lo..hi>] [--ask-bins <lo..hi>]
          [--shape spot|curve|bid-ask] [--max-bin-slippage 2] [--alt <pubkey>]
      Atomic <=1232B in-place v0 rebalance inside existing 69-bin PositionV2 envelope.

  run --vault <vaultPda> --strategy-file <path.ts> [--interval-ms 15000] [--alt <pubkey>]
      Autonomous local strategy runner loop calling your exported ProStrategyFn.

  claim --vault <vaultPda>
  close --vault <vaultPda>
      Owner-signed 0% fee harvest or full close with frozen-ATA SOL-settlement isolation.

  crank --program <ZAPCRANK01_ID> [--watch] [--interval-ms 5000] [--alt <pubkey>]
      Permissionless rule-verified cranker (zero ZapLabs API): scans on-chain VaultSpecPDAs
      and submits ZAPCRANK01 rebalance txs whenever drift & cooldown thresholds are met.
`);
}

async function main(): Promise<void> {
  const { cmd, flags } = parseFlags(process.argv.slice(2));
  if (cmd === "help" || cmd === "--help" || cmd === "-h") {
    printHelp();
    return;
  }

  const rpcUrl =
    (typeof flags.rpc === "string" ? flags.rpc : process.env.SOLANA_RPC_URL) ??
    "https://api.mainnet-beta.solana.com";
  const keypairPath =
    typeof flags.keypair === "string" ? flags.keypair : process.env.SOLANA_KEYPAIR;
  const allowInsecurePerms = Boolean(flags["allow-insecure-perms"]);
  const dryRun = Boolean(flags["dry-run"]);

  const ownerKeypair = keypairPath
    ? loadKeypairFromFile(keypairPath, { allowInsecurePerms })
    : null;
  const client = new ZapLabsProClient({ rpcUrl, ownerKeypair });

  if (cmd === "status") {
    const wallet =
      typeof flags.wallet === "string" ? new PublicKey(flags.wallet) : undefined;
    const vaults = await client.status(wallet);
    if (vaults.length === 0) {
      console.log("No open ZapLabs Pinocchio v1.2 vaults found for wallet.");
      return;
    }
    for (const v of vaults) {
      console.log(
        [
          `Vault ${v.vaultPda} [${v.lockState}]`,
          `  Position : ${v.positionPubkey} | Pool: ${v.poolAddress} (binStep=${v.binStep})`,
          `  Mint     : ${v.tokenMint} (isTokenX=${v.isTokenX}, decimals=${v.tokenDecimals ?? 6})`,
          `  Envelope : [${v.lowerBinId}..${v.upperBinId}] | activeBin=${v.activeBinId}`,
          `  Bid Wall : ${v.bidBins ? `[${v.bidBins[0]}..${v.bidBins[1]}]` : "none"} | SOL=${(
            Number(v.posSolLamports + v.ataSolLamports) / 1e9
          ).toFixed(4)}`,
          `  Ask Wall : ${v.askBins ? `[${v.askBins[0]}..${v.askBins[1]}]` : "none"} | TokenRaw=${(
            v.posTokenRaw + v.ataTokenRaw
          ).toString()}`,
          `  Pending  : ${(Number(v.pendingFeeSolLamports) / 1e9).toFixed(6)} SOL + ${v.pendingFeeTokenRaw.toString()} raw`,
        ].join("\n")
      );
    }
    return;
  }

  if (cmd === "open") {
    if (typeof flags.mint !== "string") throw new Error("--mint <CA> is required");
    const amountTokens = typeof flags.amount === "string" ? flags.amount : "0";
    const solLamports =
      typeof flags.sol === "string"
        ? BigInt(Math.round(parseFiniteNumber("--sol", flags.sol, { min: 0 }) * 1e9))
        : 0n;
    const res = await client.open({
      mint: new PublicKey(flags.mint),
      pool: typeof flags.pool === "string" ? new PublicKey(flags.pool) : undefined,
      amountTokens,
      solLamports,
      strategy: (typeof flags.strategy === "string" ? flags.strategy : "spot") as ProShapeName,
      lowerPct:
        typeof flags["lower-pct"] === "string"
          ? parseFiniteNumber("--lower-pct", flags["lower-pct"], { min: 0 })
          : undefined,
      upperPct:
        typeof flags["upper-pct"] === "string"
          ? parseFiniteNumber("--upper-pct", flags["upper-pct"], { min: 0 })
          : undefined,
      lowerBin:
        typeof flags["lower-bin"] === "string"
          ? parseFiniteNumber("--lower-bin", flags["lower-bin"], { int: true })
          : undefined,
      upperBin:
        typeof flags["upper-bin"] === "string"
          ? parseFiniteNumber("--upper-bin", flags["upper-bin"], { int: true })
          : undefined,
      altAddress: typeof flags.alt === "string" ? new PublicKey(flags.alt) : undefined,
      lock: flags["no-lock"] ? false : true,
      dryRun,
    });
    console.log(JSON.stringify(res, null, 2));
    return;
  }

  if (cmd === "lock" || cmd === "unlock") {
    if (typeof flags.vault !== "string") throw new Error("--vault <vaultPda|ALL> is required");
    const vaultArg =
      flags.vault.toUpperCase() === "ALL" ? ("ALL" as const) : new PublicKey(flags.vault);
    if (cmd === "unlock" && vaultArg === "ALL") {
      throw new Error("unlock requires an explicit --vault <vaultPda>");
    }
    const res = await client.setLock({ vault: vaultArg, locked: cmd === "lock", dryRun });
    console.log(JSON.stringify(res, null, 2));
    return;
  }

  if (cmd === "requote") {
    if (typeof flags.vault !== "string") throw new Error("--vault <vaultPda> is required");
    const res = await client.requote({
      vaultPda: new PublicKey(flags.vault),
      bidBins: typeof flags["bid-bins"] === "string" ? parseBinRange(flags["bid-bins"]) : undefined,
      askBins: typeof flags["ask-bins"] === "string" ? parseBinRange(flags["ask-bins"]) : undefined,
      shape: (typeof flags.shape === "string" ? flags.shape : "spot") as ProShapeName,
      maxBinSlippage:
        typeof flags["max-bin-slippage"] === "string"
          ? parseFiniteNumber("--max-bin-slippage", flags["max-bin-slippage"], { min: 0, int: true })
          : 2,
      altAddress: typeof flags.alt === "string" ? new PublicKey(flags.alt) : undefined,
      dryRun,
    });
    console.log(
      JSON.stringify(
        {
          ...res,
          deployTokenRaw: res.deployTokenRaw.toString(),
          deploySolLamports: res.deploySolLamports.toString(),
        },
        null,
        2
      )
    );
    return;
  }

  if (cmd === "run") {
    if (typeof flags.vault !== "string") throw new Error("--vault <vaultPda> is required");
    if (typeof flags["strategy-file"] !== "string") {
      throw new Error("--strategy-file <path.ts> is required");
    }
    const vaultPda = new PublicKey(flags.vault);
    const vaultPdaStr = vaultPda.toBase58();
    const intervalMs =
      typeof flags["interval-ms"] === "string"
        ? parseFiniteNumber("--interval-ms", flags["interval-ms"], { min: 2_000 })
        : 15_000;
    const altAddress = typeof flags.alt === "string" ? new PublicKey(flags.alt) : undefined;
    const strategyFn = await loadStrategyModule(flags["strategy-file"]);

    const releaseLock = acquireVaultRunLock(vaultPdaStr);
    let stopping = false;
    const onSignal = () => {
      stopping = true;
    };
    process.on("SIGINT", onSignal);
    process.on("SIGTERM", onSignal);

    console.log(
      `[zaplabs-pro] Starting sovereign runner on vault ${vaultPdaStr} (interval=${intervalMs}ms, dryRun=${dryRun})`
    );
    try {
      while (!stopping) {
        try {
          const list = await client.status();
          const vault = list.find((v) => v.vaultPda === vaultPdaStr);
          if (!vault) {
            console.warn(`[zaplabs-pro] Vault ${vaultPdaStr} not open on-chain — exiting loop`);
            break;
          }
          const activePriceSolPerToken = computeActivePriceSolPerToken({
            activeBinId: vault.activeBinId,
            binStep: vault.binStep,
            isTokenX: vault.isTokenX,
            tokenDecimals: vault.tokenDecimals,
          });
          const tickRes = await runProStrategyTick({
            snapshot: { vault, timestampMs: Date.now(), activePriceSolPerToken },
            strategyFn,
            dryRun,
            executeRequote: (action) =>
              client.requote({
                vaultPda,
                bidBins: action.bidBins,
                askBins: action.askBins,
                shape: action.shape,
                maxBinSlippage: action.maxBinSlippage,
                altAddress,
                dryRun,
              }),
          });
          if (tickRes.acted) {
            console.log(
              `[zaplabs-pro] Requoted (${tickRes.action?.reason ?? "strategy"}): sig=${tickRes.signature} bytes=${tickRes.byteLength ?? 0}`
            );
          }
        } catch (err) {
          console.error(
            `[zaplabs-pro] Tick error:`,
            err instanceof Error ? err.message : String(err)
          );
        }
        if (!stopping) {
          await new Promise((r) => setTimeout(r, intervalMs));
        }
      }
    } finally {
      process.off("SIGINT", onSignal);
      process.off("SIGTERM", onSignal);
      releaseLock();
    }
    return;
  }

  if (cmd === "claim") {
    if (typeof flags.vault !== "string") throw new Error("--vault <vaultPda> is required");
    const res = await client.claim({ vaultPda: new PublicKey(flags.vault), dryRun });
    console.log(JSON.stringify(res, null, 2));
    return;
  }

  if (cmd === "close") {
    if (typeof flags.vault !== "string") throw new Error("--vault <vaultPda> is required");
    const res = await client.close({ vaultPda: new PublicKey(flags.vault), dryRun });
    console.log(JSON.stringify(res, null, 2));
    return;
  }

  if (cmd === "crank") {
    const programRaw =
      (typeof flags.program === "string" ? flags.program : process.env.ZAPCRANK_PROGRAM_ID) ?? "";
    if (!programRaw.trim()) {
      throw new Error("--program <ZAPCRANK01_PROGRAM_ID> (or ZAPCRANK_PROGRAM_ID env) is required");
    }
    if (!ownerKeypair) {
      throw new Error("--keypair <path> (or SOLANA_KEYPAIR env) is required to submit crank transactions");
    }
    const crankProgramId = new PublicKey(programRaw.trim());
    const watch = Boolean(flags.watch);
    const intervalMs =
      typeof flags["interval-ms"] === "string"
        ? parseFiniteNumber("interval-ms", flags["interval-ms"], { min: 1_000, int: true })
        : 5_000;
    const altAddress = typeof flags.alt === "string" ? new PublicKey(flags.alt) : undefined;
    const conn = new Connection(rpcUrl, "confirmed");

    let stopping = false;
    const onSignal = () => {
      stopping = true;
    };
    process.on("SIGINT", onSignal);
    process.on("SIGTERM", onSignal);

    try {
      do {
        const candidates = await scanCrankableVaults(conn, crankProgramId);
        const eligible = candidates.filter((c) => c.eligible);
        console.log(
          `[zaplabs-pro crank] Scanned ${candidates.length} VaultSpecPDA(s), ${eligible.length} eligible for permissionless rebalance`
        );
        for (const cand of eligible) {
          try {
            const res = await executePermissionlessCrank({
              connection: conn,
              cranker: ownerKeypair,
              crankProgramId,
              candidate: cand,
              altAddress,
              dryRun,
            });
            console.log(
              `[zaplabs-pro crank] ${dryRun ? "DRY-RUN" : "CRANKED"} vault=${res.vaultPda} side=${res.sideMode} bins=[${res.minBinId}..${res.maxBinId}] bytes=${res.byteLength} sig=${res.signature ?? "dry-run"}`
            );
          } catch (err) {
            console.error(
              `[zaplabs-pro crank] Failed on vault ${cand.spec.vaultPda.toBase58()}:`,
              err instanceof Error ? err.message : String(err)
            );
          }
        }
        if (watch && !stopping) {
          await new Promise((r) => setTimeout(r, intervalMs));
        }
      } while (watch && !stopping);
    } finally {
      process.off("SIGINT", onSignal);
      process.off("SIGTERM", onSignal);
    }
    return;
  }

  throw new Error(`Unknown command "${cmd}". Run \`zaplabs-pro help\`.`);
}

// Execute when invoked directly under either Bun or Node.js
const isDirectRun =
  (typeof process !== "undefined" &&
    process.argv[1] &&
    import.meta.url === pathToFileURL(resolve(process.argv[1])).href) ||
  Boolean((import.meta as unknown as { main?: boolean }).main);

if (isDirectRun) {
  main().catch((err) => {
    console.error(`[zaplabs-pro] Error:`, err instanceof Error ? err.message : String(err));
    process.exit(1);
  });
}
