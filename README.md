# ZapLabs — Public Security & On-Chain Verification

[![Lean 4 proofs](https://github.com/legend-2134/zaplabs-security/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/legend-2134/zaplabs-security/actions/workflows/lean-verify.yml)
[![Bytecode proofs](https://github.com/legend-2134/zaplabs-security/actions/workflows/bytecode-proofs.yml/badge.svg)](https://github.com/legend-2134/zaplabs-security/actions/workflows/bytecode-proofs.yml)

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
| **sBPFv3 Permissionless Crank (`ZAPCRANK01`)** | `DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL` (`Flags: 0x3`, `34,120` bytes, SHA-256 `4ce5958f06c3a1e30e202d120a8c18ddc4b2e6b34a6ef229a9950d2844a582b2`, Slot `479960187`, tx `3bkgpKiuoDEb2iNBMWRtqjdEfqUMy5poywgQULGjNyAPBnLsGqHdkfnrnSksvVL8nwNFU5MxCQx3pKG3dcRudwpp`) |
| **`ZAPCRANK01` `crank_signer` PDA (`keeper_2` target)** | `F92vCGwjxJRvnqZnbxShTyHd2CnWRuD6VTDQpwk5aoqU` (bump `255`) |
| **`ZAPCRANK01` Upgrade Authority** | **Temporary soak authority (`G2doa6eXEGmRBz3ghjZWay7oLGfi6h9qeVNY95Z19Hqq`)** — in 48h timelock soak window pending Monday `--final` burn immediately after live mainnet `keeper_2` activation & crank proof *(core custody programs `ZAPPOS01` and `ZAPING01` remain permanently `Upgrade Authority: none`)* |
| **On-Chain `Config` PDA (`["cfg"]`)** | `9SQR22rk728iuWGdteeGsoFCSa51jQcYCGti9Z82zS8d` |
| **Pending 48h Timelock PDA (`["cfg_pending"]`)** | `CB4RqnRR9juhWCaXAD9jzccFXzfNKCeSMinVUCjEtQKY` — queued by `ProposeConfigUpdate` (Ix 8) tx `2xTgZHS4DdGseDv4nYS2WH9TrXcyWPE4rAjGTa2qxRvV6ZkBFfAd8eoG2tLPsJpthnGRZngSx5LV99VfgPCqx3rk` (Slot `479964354`, `2026-12-10T22:17:29Z`; supersedes earlier proposal tx `3WigJyhx...`). Executable from `2026-12-12T22:17:29Z` (`executable_after = 1797113849`), expires `2026-12-19T22:17:29Z`, nonce `1`. Applies atomically: `treasury -> 2uXh3Urq...`, `fee_bps -> 10`, `keeper_2 -> F92vCGwj...` (crank PDA). |
| **Cold Protocol Treasury** | `2uXh3Urq31whgR8Qx9MNk5X8KbHkghZsJL6MGHBcZkxg` *(strictly isolated from all hot signers; becomes `config.treasury` when the pending proposal above executes, earliest `2026-12-12T22:17:29Z`; pre-seeded rent-exempt with 0.005 SOL)* |
| **Protocol Fee (disclosure)** | Live `fee_bps = 0` today. The queued proposal sets `fee_bps = 10` (**0.10%**), charged **only** when a keeper settles SOL from a vault (`SettleSolToOwner`, Ix 4), on the distributable lamports excluding the vault's rent reserve. Owner-signed (sovereign) exits always pay **0%** and the on-chain hard cap is 200 bps; both, and the exact owner/fee split, are machine-checked in Lean 4 (`formal/`). Token sweeps (Ix 5) carry no fee: they transfer the full amount to the owner's token account. |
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

solana program dump DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL /tmp/mainnet_crank.so --url mainnet-beta
head -c 34120 /tmp/mainnet_crank.so | sha256sum
sha256sum tests/fixtures/zaplabs_crank.so
# Expected: 4ce5958f06c3a1e30e202d120a8c18ddc4b2e6b34a6ef229a9950d2844a582b2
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
- **sBPFv3 Permissionless Rule-Verified Crank (`ZAPCRANK01`, `tests/program-crank-litesvm.test.ts`):** Executes compiled `sBPFv3` (`Flags: 0x3`) `zaplabs_crank.so` + `pump_zap_vault.so` + stateful SPL-transferring Meteora fixture in `LiteSVM`, proving random unprivileged wallets can crank rule-compliant atomic `SPLIT_DUAL` and 69-bin `PositionV2`-clamped rebalances while 13 adversarial attacks (drift/cooldown bypass, 1-bin offset mismatch, cost-basis breach, `SpotBalanced` griefing, post-Add short-fill delta, un-removed `PositionV2` shares cooldown hijack, cross-side token injection, non-canonical ATA spoof, and unauthorized `CloseVaultSpec` rent theft) hard-revert in Rust BPF.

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
# Run a standalone permissionless rebalance crank node directly against Solana RPC
npx @zaplabs/pro crank --program DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL --watch --keypair <PATH_TO_KEYPAIR>
```

---

## 4. Audit & Architecture Disclosure

Read the full multi-campaign security report — including all **126 verified findings closed (0 open)** and our transparent **Custody & Transit Architecture Disclosure** — in [`audits/SECURITY_AUDIT_REPORT.md`](audits/SECURITY_AUDIT_REPORT.md).

---

## 5. Formal Verification (Lean 4)

[`formal/`](formal/) contains 65 kernel-checked Lean 4 theorems (pure Lean `v4.36.0`, no Mathlib, **0 `sorry`, 0 `admit`, 0 custom axioms**) about faithful models of the four programs' arithmetic and authorization logic, each definition annotated with its Rust source lines:

- **`ZAPPOS01`**: owner-only value conservation (`owner + fee = distributable`, fee `<= 2%`, no overflow), fee-free sovereign exit, treasury rent-floor safety, the 48h timelock cannot be bypassed, an instant `UpdateConfig` invalidates any pending proposal, and the instant path cannot raise fees, move the treasury or add keepers.
- **`ZAPING01`**: the 1.0 SOL reserve-depth check, the 93% oracle floor for canonical and inverted pools, and `Fp64` normalization (Q64 `mul`/`pow` never overflow `u128`).
- **`ZAPCRANK01`**: envelope and cost-floor clamping, drift and cooldown gates, ImBalanced-only strategies and the `>= 98%` deployment check.
- **`ZAPPOL01`** (staged, **not deployed**, v1.1): the four directory properties S1-S4 below, including an account-binding and CPI model (token and lamport movements, with the v1.1 position roll) and the pool as a state machine over arbitrary transaction sequences, plus `S5_unbounded_rolling`: the pool follows the price any distance by closing its 69-bin position and opening a fresh one at an epoch PDA, with no 1,400-bin ceiling.

Anyone can reproduce the proofs in one command (about 6 s once the toolchain is installed):

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
cd formal && ./audit.sh
```

`./diff/run.sh` additionally compiles the verbatim Rust functions extracted from `program*/src/lib.rs` and compares them with the Lean models on 207,318 boundary vectors (0 mismatches). See [`formal/README.md`](formal/README.md) for every theorem, the modelling assumptions, and three places where the code is stricter or narrower than its informal description.

### Proofs about the deployed bytecode itself

The theorems above are about models of the Rust source. [`formal/bytecode-proofs/`](formal/bytecode-proofs/README.md) is a separate package whose 62 audited Lean theorems are about the **compiled sBPF v3 bytes**, stated against [lean-svm](https://github.com/asymmetric-research/lean-svm) (Asymmetric Research), an executable Lean model of the Solana runtime.

The main result, `zappos01_settle_sol_to_owner`, covers `SettleSolToOwner` (Ix 4) of the live `ZAPPOS01` binary (SHA-256 `cbb99ca8…`) from the entrypoint to the exit, for every account list and input layout, for both open and closing vaults:

- **No CPI** on any run, including runs that fail.
- **If it returns success:**
  - the two credited accounts are the owner stored in the vault and the treasury stored in the config;
  - the caller signed, and is that owner or one of the config's keepers; a keeper is accepted only while the vault is not locked;
  - the fee is 0 for the owner, and `min(fee_bps, 200)` basis points for a keeper, on the balance above the rent minimum;
  - closing a vault pays out its whole balance and zeroes all of its data.

It also proves that unknown opcodes and unsigned callers are rejected, for all 11 `ZAPPOS01` instructions.

**What it doesn't cover:**

- It does not promise that a settle succeeds, only what must be true when it does.
- The final balances are stated for when the vault, owner and treasury are three different accounts. If any coincide, the theorem gives the exact final memory instead.
- What the runtime does after the program exits.
- Signed calls to the other ten `ZAPPOS01` instructions, including the ones that make CPIs.
- `ZAPING01` and `ZAPCRANK01`. For the staged `ZAPPOL01`, only its rejection of unknown opcodes is proved.
- The theorems are about lean-svm's model of the runtime. It is tested against Firedancer's conformance fixtures, but it is still a model.

[CI](.github/workflows/bytecode-proofs.yml) builds the package from scratch, re-checks the theorems with two kernels (`leanchecker` and `nanoda`), and compares the proved bytes with the program on mainnet. To run the same check yourself (Linux, about 8 GB of free RAM, with `elan`, `python3` and the Solana CLI):

```bash
cd formal/bytecode-proofs && ./check.sh --onchain
```

`formal/bytecode-proofs/` is licensed under **AGPL-3.0-only**, because it builds on lean-svm; see its [`LICENSE`](formal/bytecode-proofs/LICENSE) and [`NOTICE`](formal/bytecode-proofs/NOTICE). The MIT license of this repository does not apply to that folder.

---

## 6. Program Directory (S1-S4) and One-Command Replay

[`directory/registry.json`](directory/registry.json) scores every ZapLabs program on four standard properties:

| | Property | Meaning |
|---|---|---|
| S1 | No principal extraction | Every token movement goes between the owner's or pool's own accounts and the DEX reserves it is bound to. |
| S2 | Zero admin and ratchet monotonicity | No key can change parameters, redirect funds or upgrade code; any floor moves one way only. |
| S3 | Flash-loan single-slot immunity | A one-slot price cannot on its own trigger a value-moving action; each observation's influence is bounded. |
| S4 | Non-stranding redeployment | Every accepted redeployment leaves at most 2% of either token idle. |

Each score is `proven`, `partial`, `not_met` or `not_applicable`, and cites the Lean theorems it rests on, with a note on what is *not* covered. Today only `ZAPPOL01` (staged, not deployed) is `proven` on all four; the deployed programs are scored as they are, including `not_met` where they have an admin key, an upgrade authority, or read a same-transaction price.

[`verify-directory.sh`](verify-directory.sh) recomputes every checkable field: binary size, SHA-256 and sBPF ELF flags, the exact theorem list of each Lean module, that every cited theorem exists, the differential vector count per program, the LiteSVM test and assertion counts, and with `--onchain` the mainnet upgrade authority and the SHA-256 of the deployed bytecode. Open bounty slots and their rewards are listed in the registry: prover slots pay 1.5 SOL for a merged PR that passes the Lean 4 CI with 0 sorry; breaker slots pay 5 SOL for a reproducible LiteSVM exploit PoC against the staged ZAPPOL01, and 5 SOL for a reproducible exploit PoC against a live program, plus 100% of a mainnet canary vault once it is funded (after the 2026-12-12T22:17:29Z timelock and the crank authority burn; it is not funded today).

Replay everything (Lean proofs, differential test, LiteSVM suites, directory incl. mainnet):

```bash
git clone https://github.com/legend-2134/zaplabs-security && cd zaplabs-security && ./audit.sh
```

`ZAPPOL01` ships here as source (`program-pol/`), its staged binary (`tests/fixtures/zaplabs_pol.so`, sBPFv3, reproducible with `cargo build-sbf --arch v3`) a LiteSVM suite against a deliberately permissive Meteora mock (`tests/fixtures/mock-meteora-pol/`, isolates ZAPPOL01's own checks), and two suites against the **real Meteora DLMM program**: its mainnet bytes, fetched and sha256-pinned by [`scripts/fetch-meteora-dlmm.sh`](scripts/fetch-meteora-dlmm.sh) (not redistributed here). `tests/program-pol-meteora-real.test.ts` runs genesis, reprice and compound on a real pair with real swaps, rolls the position across bin arrays -1 to -5 (negative bins) with the rent recycled 1:1, rolls 1,701 bins in one crank, and attacks every roll account; `tests/meteora-real/roll-vs-resize.test.ts` measures why v1.1 rolls instead of resizing (resize jumps stop at 1,400 bins after 15 grow instructions and ~0.8 SOL of fronted rent). The real-binary suite found the v1.0 bug fixed in v1.1: Meteora's 1-5 base units of rounding dust made every reprice revert once one side had sold out. `tests/program-pol-mainnet-clone.test.ts` checks two things a mainnet deployment depends on.

- **Worst-case roll:** Token-2022, the real `BinArrayBitmapExtension` and 4 distinct bin arrays. Its signed `VersionedTransaction` is 1,014 B legacy and 399 B as v0 with a static lookup table, both under the 1,232-byte limit. It needs ~814k CU, so a fixed 350k compute limit fails.
- **Replay on mainnet pools:** two live pairs cloned at one slot by [`scripts/dump-mainnet-pool.ts`](scripts/dump-mainnet-pool.ts) into `tests/fixtures/mainnet-pools/`: SOL-USDC (SPL Token) and USDe-USDG (Token-2022, bin array -987, so on mainnet it uses the bitmap extension). Each runs genesis, real swaps, multi-slot EWMA observations, a roll of 70 bins or more, and a fee compound.

The `@zaplabs/pro` POL crank helper (`packages/pro/src/pol.ts`, tested in `tests/pol-crank-helper.test.ts`) therefore never hardcodes a compute limit. It simulates first, then sets `SetComputeUnitLimit = min(1.4M, ceil(CU × 1.15))` (fallback 950k) and a `SetLoadedAccountsDataSizeLimit` sized from the same simulation.

It has no program address yet; nothing about it is live.

