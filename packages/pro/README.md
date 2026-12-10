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
