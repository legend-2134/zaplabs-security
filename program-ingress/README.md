# ZapLabs Keyless Swap Ingress Sidecar (`ZAPING01` — `sBPFv3`)

Ultra-lean Pinocchio (`0.8`) sidecar compiled strictly for **`sBPFv3` (`--arch v3`, `Flags: 0x3`, SIMD-0500 compliant)** so even 50/50 strategies (`entrySwapToSolBps > 0`) achieve **0.000s hot-key custody**:

- **Mainnet Program ID:** `8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE`
- **Upgrade Authority:** **`none`** (permanently renounced via `--final` at Slot `479930467`, tx `58s933MA8k7wwTRnRuuWUCVr2fnzdjFhUXw9T3Bj2g9xzdMU2cvhLyFZQgeCnD12eoxCGduqXAX1skrTRj1VjUBb`)
- **On-Chain `Config` PDA (`["ing_cfg"]`):** `3C8fAiaRqW99K2dkFrHzRszdcaUmn6h3fxVKjhqbvUdq`
- **Verified `sBPFv3` Binary SHA-256 (`28,240` bytes):** `eff357aeff9740d7209d2f7f148cb1c898f63586851cf48bdb694c47b96fdda2`

## On-Chain Guarantees
1. User sends SPL / Token-2022 directly into `IngressPDA = PDA(["ingress", ownerWallet, specSha256])` (zero private keys exist).
2. `Ix 1: RefundToOwner` strictly enforces `owner_ata.owner == owner` via `TransferChecked` (Token-2022 safe) — even a compromised keeper can only refund back to the depositor.
3. `Ix 2: SwapAndDepositToVault`:
   - Verifies `vault_pda` is an initialized `ZAPPOS01` PDA owned by `BFsp8HhY...` for `(owner, position, lb_pair, token_mint)`.
   - Verifies `lb_pair` is owned by `METEORA_DLMM_PROGRAM_ID`, pairs `{token_mint, WSOL}`, and its WSOL reserve holds `>= 1.0 SOL` (anti-fake-pool).
   - Executes Jupiter CPI signed by `IngressPDA`, computes exact fair WSOL value directly from `lb_pair.active_id` and `lb_pair.bin_step` in overflow-safe normalized Q64 fixed-point math, and enforces `delta_wsol >= max(keeper_min_wsol_out, floor(fair_wsol * 93 / 100))` on-chain so even a compromised keeper passing `min_wsol_out = 1` cannot sandwich-steal user funds.
   - Sweeps remaining tokens strictly into `vault_token_ata` (owned by `vault_pda`) via `TransferChecked`.

## Rebuild (`sBPFv3`)
```bash
cd program-ingress
cargo build-sbf --arch v3
readelf -h target/deploy/zaplabs_ingress.so | grep Flags
# Expected: Flags: 0x3, CPU Version: 3
```
