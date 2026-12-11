# `@zaplabs/pro` — ZapLabs Sovereign Pro SDK & CLI

100% standalone, zero-trust TypeScript SDK & CLI for live immutable ZapLabs Pinocchio v1.2 (`BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`).

## Security Properties
- **Zero Server Trust:** Connects directly to your own Solana RPC using your local `chmod 600` keypair file (`--keypair` / `SOLANA_KEYPAIR`). Never accepts raw private keys on CLI argv.
- **0% On-Chain Fee for Owners:** `SettleSolToOwner` (`Ix 4`) enforces `0%` fee whenever `caller == owner`.
- **On-Chain Keeper Lockout (`SetVaultLock(1)`):** Sets `PositionVault[139] = 1`, cryptographically blocking all ZapLabs keepers while keeping live Bid/Ask wall telemetry visible on `zaplabs.io/track`.
- **Frozen-ATA SOL Isolation:** `claim` and `close` pre-check `isFrozen` and fall back to SOL-only settlement so a hostile mint's `freezeAuthority` can never trap your SOL.

## Quick Start
```bash
# 1. Open directly on-chain with sovereign lock enabled (0% fee, auto-appears on zaplabs.io/track)
bun run packages/pro/src/cli.ts open --rpc "$SOLANA_RPC_URL" --keypair <PATH_TO_KEYPAIR_JSON> \
  --mint <TOKEN_CA> --amount ALL --lock

# 2. Or lock out ZapLabs keepers on an existing @zapmm / @zaplp vault
bun run packages/pro/src/cli.ts lock --rpc "$SOLANA_RPC_URL" --keypair <PATH_TO_KEYPAIR_JSON> \
  --vault <VAULT_PDA>

# 3. Run your own custom market-making loop locally
bun run packages/pro/src/cli.ts run --rpc "$SOLANA_RPC_URL" --keypair <PATH_TO_KEYPAIR_JSON> \
  --vault <VAULT_PDA> --strategy-file packages/pro/examples/custom-ping-pong.ts --interval-ms 15000
```

## ZAPPOL01 crank (autonomous LP, staged)
`ZAPPOL01` (autonomous LP, zero admin) is staged and not deployed, so pass its program id explicitly. Its three permissionless instructions are built from on-chain state:

| Instruction | Builder |
| --- | --- |
| Observe | `buildPolObserveIx` |
| CrankReprice (including the position roll) | `buildPolRepriceIx` |
| CompoundFees | `buildPolCompoundIx` |

```ts
import { buildPolCrankTransaction, buildPolRepriceIx, connectionPolReader, loadPolCrankContext, rpcPolSimulator } from "@zaplabs/pro";

const ctx = await loadPolCrankContext(connectionPolReader(connection), POL_PROGRAM_ID, poolPda);
const { ix } = buildPolRepriceIx(ctx);
const { tx, budget } = await buildPolCrankTransaction({
  payer: cranker.publicKey,
  instructions: [ix],
  recentBlockhash: (await connection.getLatestBlockhash()).blockhash,
  priorityFeeMicroLamports: 50_000,
  simulate: rpcPolSimulator(connection),
});
tx.sign([cranker]);
await connection.sendTransaction(tx);
```

**Never hardcode a compute-unit limit for a POL crank.** `buildPolCrankTransaction` first simulates with the 1.4M maximum and no loaded-data limit, then sets two limits from the result:
- `SetComputeUnitLimit = min(1_400_000, ceil(simulated CU × 1.15))`. If the simulation is unavailable, it falls back to `950_000`.
- `SetLoadedAccountsDataSizeLimit = min(64 MiB, ceil(simulated loadedAccountsDataSize × 1.15))`. This one is left out if the RPC does not report the size.

If the simulation reports a program error (for example, cooldown or drift not met), it throws `PolCrankSimulationError` and sends nothing.

Measured on the real Meteora binary:

| Crank | CU | Loaded data |
| --- | --- | --- |
| Rolling reprice, cloned mainnet SOL-USDC | ~314k | ~2.42 MB |
| Rolling reprice, USDe-USDG (Token-2022) | ~342–349k | n/a |
| Worst case: Token-2022, bitmap extension, 4 bin arrays, half-width 34 | ~810–814k | ~3.05 MB |

A fixed 350k limit would therefore fail on exactly the cranks that matter. The loaded-data size counts program accounts too: Meteora's program data alone is 2.23 MB and Token-2022's is 1.38 MB. A small fixed value such as `131_072` would make every POL crank fail with `MaxLoadedAccountsDataSizeExceeded`.

`buildPolRepriceIx` needs the bin arrays covering the current position and the target to exist. Meteora's `initialize_bin_array` is permissionless, so create any missing ones first. Wire size of the worst case: 1,014 B legacy, 1,024 B v0 without a lookup table and 399 B with a static per-pool lookup table, all under the 1,232-byte limit.
