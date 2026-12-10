# ZapLabs Permissionless Rule-Verified Crank (`ZAPCRANK01` — `sBPFv3`)

Decentralized, zero-whitelist rebalance verifier compiled strictly for **`sBPFv3` (`--arch v3`, `Flags: 0x3`)** on top of immutable `ZAPPOS01` (`BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`).

## Mainnet Deployment
- **Program ID:** `DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL`
- **ProgramData:** `G3GD57pcSDKbHXRuLxBXrntg6VgqUy355fyUErAj8s2R`
- **Deploy Slot:** `479960187`
- **Deploy Tx:** `3bkgpKiuoDEb2iNBMWRtqjdEfqUMy5poywgQULGjNyAPBnLsGqHdkfnrnSksvVL8nwNFU5MxCQx3pKG3dcRudwpp`
- **Derived `crank_signer` PDA (`ZAPPOS01 Config.keeper_2` target):** `F92vCGwjxJRvnqZnbxShTyHd2CnWRuD6VTDQpwk5aoqU` (bump `255`)
- **Upgrade Authority Status:** Temporary upgrade authority (`G2doa6eXEGmRBz3ghjZWay7oLGfi6h9qeVNY95Z19Hqq`) retained during the 48h `keeper_2` timelock soak window, scheduled for permanent `--final` authority burn after Monday's live mainnet crank verification. Core custody programs `ZAPPOS01` (`BFsp8HhY...`) and `ZAPING01` (`8T4Rf94k...`) remain permanently **`Upgrade Authority: none`**.

## Architecture & Security Invariants
- **`VaultSpecPDA = PDA(["spec", vault_pda], ZAPCRANK01)`** (`216` bytes, magic `ZAPCRK01`) stores the immutable 48-byte `ZAPSPEC1` commitment, `trigger_drift_bins`, `cooldown_sec`, `max_slippage_bps`, `cost_basis_bin`, `last_center_bin`, `last_rebalance_ts`, `is_token_x`, and `rent_payer`.
- **`Ix 0: RegisterVaultSpec`** — One-time immutable spec binding (pre-funded PDA DoS safe via `Transfer + Allocate + Assign`), signed by `vault.owner` or an authorized `ZAPPOS01` keeper (only when `owner_locked == 0`).
- **`Ix 1: PermissionlessCrank`** — **Zero caller whitelist.** Any Solana wallet can crank rebalances; BPF mathematically enforces:
  1. `PositionV2` 69-bin envelope `[lower_bin_id, upper_bin_id]` clamping + `cost_basis_bin` floor protection (canonical & inverted pool polarity).
  2. Drift threshold (`|active_id - last_center_bin| >= trigger_drift_bins`), cooldown (`now - last_rebalance_ts >= cooldown_sec`), exact live `ix_active_id == active_id`, `max_active_bin_slippage <= min(100, ceil(max_slippage_bps / bin_step))`, and strictly `ImBalanced` (`6..=8`) `StrategyType` shapes.
  3. Zero un-removed `PositionV2.liquidity_shares` remaining on active side(s) (blocks `remove=0` / `bps=1` and dust-on-empty-side cooldown-hijack DoS).
  4. Zero cross-side token injection (`ASK`/`BID`/`SPLIT_DUAL`), unconditional opposite-side stranding protection, and **post-Add canonical vault ATA delta verification (`>= 98%` actually deployed into Meteora)**.
- **`Ix 2: CloseVaultSpec`** — Zeroes account data and returns 100% of rent strictly to `rent_payer` once `vault_pda` is closed on-chain (permissionless GC, dust-lamport immune, same-tx compatible with `SettleSolToOwner(close_vault=1)`) or voluntarily opted out by `vault.owner`.

## Build (`sBPFv3`)
```bash
cd program-crank
cargo build-sbf --arch v3
readelf -h target/deploy/zaplabs_crank.so | grep Flags
# Expected: Flags: 0x3, CPU Version: 3
```
