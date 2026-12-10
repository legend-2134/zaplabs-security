# ZapLabs — Public Security & On-Chain Verification

This repository contains the exact immutable Solana on-chain program source (`program/src/lib.rs`), compiled mainnet BPF bytecode verification instructions, the zero-trust Sovereign CLI & 48-byte strategy auditor (`packages/pro/`), standalone `LiteSVM` exploit-reversion proofs (`tests/`), and the complete security audit disclosure ledger (`audits/SECURITY_AUDIT_REPORT.md`) for **ZapLabs** ([zaplabs.io](https://zaplabs.io)).

---

## Immutable Mainnet Anchors

| Component | Mainnet Address / Value |
|---|---|
| **Pinocchio v1.2 Vault Program ID** | `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws` |
| **Upgrade Authority** | **`none`** (permanently renounced via `--final` at Slot `478250053`) |
| **Verified Binary SHA-256 (`44,120` bytes)** | `cbb99ca84486440ca19bb0ca0573457a1138b892fe62413b946ca698d9dfd851` |
| **sBPFv3 Swap Ingress Sidecar (`ZAPING01`)** | `8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE` (`Flags: 0x3`, `28,240` bytes, SHA-256 `eff357aeff9740d7209d2f7f148cb1c898f63586851cf48bdb694c47b96fdda2`) |
| **`ZAPING01` Upgrade Authority** | **`none`** (permanently renounced via `--final` at Slot `479930467`, tx `58s933MA8k7wwTRnRuuWUCVr2fnzdjFhUXw9T3Bj2g9xzdMU2cvhLyFZQgeCnD12eoxCGduqXAX1skrTRj1VjUBb`) |
| **`ZAPING01` `Config` PDA (`["ing_cfg"]`)** | `3C8fAiaRqW99K2dkFrHzRszdcaUmn6h3fxVKjhqbvUdq` |
| **On-Chain `Config` PDA (`["cfg"]`)** | `9SQR22rk728iuWGdteeGsoFCSa51jQcYCGti9Z82zS8d` |
| **Pending 48h Timelock PDA (`["cfg_pending"]`)** | `CB4RqnRR9juhWCaXAD9jzccFXzfNKCeSMinVUCjEtQKY` |
| **Cold Protocol Treasury** | `2uXh3Urq31whgR8Qx9MNk5X8KbHkghZsJL6MGHBcZkxg` *(strictly isolated from all hot signers; 48h on-chain timelock queued via tx `3WigJyhx3yGf23TcjKt3MF2U9KxGy2MnwQhBsRNgQerRBU4ZLNEeNuVDz7RT73HcyLUq8F92y9yHe3Rw84SaFx65`, unlocks `2026-12-12T18:45:02Z`)* |
| **Live App & Strategy Forge** | [https://zaplabs.io/forge](https://zaplabs.io/forge) · [https://zaplabs.io/track](https://zaplabs.io/track) |

---

## 1. Verify On-Chain Immutability & Bytecode Hash

Anyone can independently verify that mainnet program `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws` has **no upgrade authority** and matches the compiled `.so` binary in this repository byte-for-byte:

```bash
# 1. Confirm Upgrade Authority is permanently `none` for BOTH immutable programs
solana program show BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws --url mainnet-beta
solana program show 8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE --url mainnet-beta

# 2. Dump the live mainnet BPF executables and compare SHA-256 against tests/fixtures/
solana program dump BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws /tmp/mainnet_vault.so --url mainnet-beta
head -c 44120 /tmp/mainnet_vault.so | sha256sum
sha256sum tests/fixtures/pump_zap_vault.so
# Expected: cbb99ca84486440ca19bb0ca0573457a1138b892fe62413b946ca698d9dfd851

solana program dump 8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE /tmp/mainnet_ingress.so --url mainnet-beta
head -c 28240 /tmp/mainnet_ingress.so | sha256sum
sha256sum tests/fixtures/zaplabs_ingress.so
# Expected: eff357aeff9740d7209d2f7f148cb1c898f63586851cf48bdb694c47b96fdda2
```

To rebuild from source (`program/src/lib.rs`) using the Solana BPF toolchain:

```bash
cd program
cargo build-sbf
```

---

## 2. Run the Standalone `LiteSVM` Compiled-BPF Security Proofs

The test suite executes the **actual compiled mainnet `pump_zap_vault.so` BPF bytecode** inside `LiteSVM` against SPL Token, System Program, and a Meteora DLMM CPI fixture. It proves:

- **Hard-Capped Fees (`<= 200 bps`):** `InitConfig` / `ProposeConfigUpdate` reject any `fee_bps > 200` on-chain (`program/src/lib.rs:26,367`).
- **Non-Custodial Settlement Locks:** Keepers can NEVER redirect SOL (`Ix 4`, `line 836`), SPL/Token-2022 tokens (`Ix 5`, `line 940`), or ATA rent (`Ix 6`, `line 1038`) away from the immutable `vault.owner` stored at bytes `[8..40]`.
- **Sovereign Lock (`Ix 7: SetVaultLock(1)`):** Only `vault.owner` can flip `vd[139] = 1`; once locked, **all keeper instructions (`Ix 3, 4, 5, 6`) hard-revert in Rust BPF**, while `owner` retains full control at **0% protocol fee**.
- **Keyless Direct-to-Vault-PDA Ingress:** Demonstrates zero-wallet-connect pre-initialization of `ZAPPOS01` (`Ix 2`), direct user SPL transfer into the off-curve `vault_token_ata` with compromised-keeper theft attempts hard-reverting, direct `MeteoraCpi` deployment, and pre-funded native SOL PDA recovery.
- **sBPFv3 Keyless Swap Ingress (`ZAPING01`, `tests/program-ingress-litesvm.test.ts`):** Executes compiled `sBPFv3` (`Flags: 0x3`) `zaplabs_ingress.so` + `pump_zap_vault.so` + Jupiter CPI in `LiteSVM`, proving 7 adversarial exploits hard-revert on-chain — including compromised-keeper `min_wsol_out = 1` 50% sandwich attacks (`Custom(1004)` Meteora `LbPair` 93% oracle floor) and fake illiquid pools `< 1.0 SOL` (`Custom(1005)`).

```bash
bun install --ignore-scripts
bun test
```

---

## 3. Sovereign Zero-Trust Control (`@zaplabs/pro`)

Every ZapLabs Pinocchio vault can be audited, locked, custom-rebalanced, claimed, and closed directly from a user's own machine with zero dependency on ZapLabs servers using [`packages/pro/`](packages/pro/README.md):

```bash
# Inspect live on-chain ZAPPOS01 vaults directly via Solana RPC
npx @zaplabs/pro status --wallet <YOUR_WALLET>

# Permanently lock out all protocol keepers on-chain (`vd[139] = 1`)
npx @zaplabs/pro lock --vault <VAULT_PDA> --keypair <PATH_TO_KEYPAIR>

# Close and settle 100% of principal + rent directly to owner at 0% protocol fee
npx @zaplabs/pro close --vault <VAULT_PDA> --keypair <PATH_TO_KEYPAIR>
```

---

## 4. Audit & Architecture Disclosure

Read the full multi-campaign security report — including all **115 verified findings closed (0 open)** and our transparent **Custody & Transit Architecture Disclosure** — in [`audits/SECURITY_AUDIT_REPORT.md`](audits/SECURITY_AUDIT_REPORT.md).
