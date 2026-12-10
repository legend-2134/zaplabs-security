# ZapLabs — Public Security Audit & Architecture Disclosure Report

**Protocol:** ZapLabs ([zaplabs.io](https://zaplabs.io))
**Vault Program ID:** `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`
**Upgrade Authority:** `none` (permanently renounced via `--final`, Slot `478250053`)
**Verified BPF SHA-256 (`44,120` bytes):** `cbb99ca84486440ca19bb0ca0573457a1138b892fe62413b946ca698d9dfd851`
**On-Chain Config PDA (`["cfg"]`):** `9SQR22rk728iuWGdteeGsoFCSa51jQcYCGti9Z82zS8d`
**Cold Protocol Treasury:** `2uXh3Urq31whgR8Qx9MNk5X8KbHkghZsJL6MGHBcZkxg` *(strictly isolated from all hot signers; 48h on-chain timelock queued via `Ix 8` tx `3WigJyhx3yGf23TcjKt3MF2U9KxGy2MnwQhBsRNgQerRBU4ZLNEeNuVDz7RT73HcyLUq8F92y9yHe3Rw84SaFx65`, unlocks `2026-12-12T18:45:02Z`)*

---

## 1. Executive Summary

Between December 6 and December 10, 2026, ZapLabs completed **9 consecutive security audit and adversarial red-team campaigns** spanning:
- The immutable Pinocchio v1.2 on-chain vault program (`program/src/lib.rs`, compiled BPF `.so` verified in `LiteSVM`),
- The standalone Sovereign Pro SDK & CLI (`packages/pro/`),
- The 48-byte `ZAPSPEC1` strategy commitment specification and client-side WebCrypto/RPC 5-point compliance auditor, and
- The off-chain ingestion router, position monitor, relay infrastructure, and serverless read APIs.

**Cumulative Scorecard (Campaigns 1–9):** **99 verified findings closed across 6 adversarial red-team campaigns (culminating in a 5-pass Zero-Bug Convergence Gate reaching `0 CRITICAL / 0 HIGH / 0 MEDIUM`) + real compiled-BPF `LiteSVM` proofs -> `0` open findings.**

---

## 2. Custody & Transit Architecture Disclosure

Transparency on trust boundaries is central to ZapLabs' security model. Below is the exact on-chain custody boundary and how each deposit surface interacts with it.

### 2.1 On-Chain `ZAPPOS01` Vault PDA Custody (`program/src/lib.rs`)

Every standard vault position is governed by an isolated `PositionVault` PDA (`144` bytes, seeds `["pos", owner, position]`) owned by immutable program `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws` (`Upgrade Authority: none`):

| Byte Offset | Field | Security Property |
|---|---|---|
| `[0..8]` | `disc` (`"ZAPPOS01"`) | Fixed 8-byte account discriminator |
| `[8..40]` | `owner` (`Pubkey`) | **Immutable depositor wallet.** Written once at `InitPositionVault` (`lib.rs:527`); cannot be modified by any instruction. |
| `[40..72]` | `position` (`Pubkey`) | Bound Meteora DLMM `PositionV2` account (`lib.rs:528`). |
| `[72..104]` | `lb_pair` (`Pubkey`) | Bound Meteora DLMM pool (`lib.rs:529`). |
| `[104..136]` | `token_mint` (`Pubkey`) | Bound SPL / Token-2022 mint (`lib.rs:530`). |
| `[136]` | `strategy` (`u8`) | Strategy tag (`0=BALANCED, 1=UPONLY, 2=WICK, 3=MM`). |
| `[137]` | `bump` (`u8`) | PDA canonical bump seed. |
| `[138]` | `status` (`u8`) | `1=OPEN`, `2=CLOSED` (transitions only when Meteora `PositionV2` lamports reach `0`, `lib.rs:786-789`). |
| `[139]` | `owner_locked` (`u8`) | **Owner-only sovereign kill switch (`Ix 7`, `lib.rs:1070-1095`).** When `1`, all protocol keepers are immediately rejected on-chain (`lib.rs:227-229`). |

**Enforced On-Chain Invariants (Verified in Compiled-BPF `LiteSVM`):**
1. **Hard-Locked Settlement Destinations:**
   - `Ix 4: SettleSolToOwner` (`lib.rs:836`) enforces `owner_dest == vault.owner` and `treasury_dest == config.treasury`, with `fee_bps` hard-capped at `MAX_FEE_BPS = 200` (`2.00%`, `lib.rs:26`; `0%` when `caller == owner`).
   - `Ix 5: SweepTokenToOwner` (`lib.rs:939-940`) enforces that SPL / Token-2022 tokens move strictly from `vault_ata` (owned by `vault_pda`) to `owner_ata` (owned by `vault.owner`).
   - `Ix 6: CloseVaultTokenAccount` (`lib.rs:1038`) enforces that unwrapped WSOL and reclaimed ATA rent go strictly to `vault_pda` or `vault.owner`.
2. **Whitelisted Meteora CPIs Only (`Ix 3`, `lib.rs:538-792`):** Only 14 exact Meteora DLMM Anchor discriminators (`LBUZKhRx...`) are accepted; keeper-initiated `add_liquidity` calls enforce `0 <= max_slip <= 100` bins (`lib.rs:34,623-626,642-645`), and all fee/reward/remove/close outputs are verified to belong strictly to `vault.owner` or `vault_pda`.
3. **48-Hour On-Chain Governance Timelock (`Ix 8/9/10`, `lib.rs:1097-1312`):** Any fee increase, treasury change, or new keeper addition requires a mandatory 48-hour timelock (`["cfg_pending"]` PDA) with `config_nonce` stale-proposal invalidation and 7-day expiry. Instant `Ix 1: UpdateConfig` only permits defensive actions (lowering fees, revoking keepers to `[0;32]`, or co-signed authority transfer).
4. **Cold Treasury Isolation:** The protocol treasury (`2uXh3Urq31whgR8Qx9MNk5X8KbHkghZsJL6MGHBcZkxg`) is a pure cold public key with no private key on any server. Off-chain startup invariants hard-fail boot if treasury ever matches any hot keeper, strategy handle, `@zapforge` router, or derived route address.

### 2.2 Deposit Transit Boundaries (Wallet-Less Mobile Handles vs. Direct Routes vs. Keyless PDA Ingress)

ZapLabs is designed for **zero-wallet-connect** mobile trading from Phantom, Pump.fun, and fomo. Users should understand the exact transit window of each deposit method:

1. **Mobile Handle Sends (`@zaplp`, `@uponlylp`, `@wicklp`, `@zapmm`, `@zapforge`):**
   - Because mobile send screens require a standard on-curve Solana address / SNS name, incoming deposits land briefly (~1–3 seconds) in an automated ingress handle before atomic vault initialization transfers principal into the user's isolated `ZAPPOS01` PDA.
   - Once inside `ZAPPOS01`, custody is enforced strictly by immutable on-chain bytecode (`Upgrade Authority: none`), and users may optionally invoke `Ix 7: SetVaultLock(1)` via `@zaplabs/pro` to revoke all keeper access permanently.
2. **Zero-Swap Direct Strategy Forge Routes (`/s/:slug`, `entrySwapToSolBps === 0`):**
   - Each minted strategy derives a dedicated content-addressed deposit route (`route_pubkey`).
   - On zero-swap strategies over existing Meteora pools, only the small upfront rent/bookmark carve-out enters the swap signer while **100% of LP principal transfers atomically `route_ata -> ZAPPOS01 vault_pda_ata` inside Tx 1**, bypassing strategy/keeper ATAs entirely.
3. **Keyless Direct-to-Vault-PDA Ingress (Proven in Compiled-BPF `LiteSVM`):**
   - As verified in `tests/keyless-pda-ingress-litesvm.test.ts`, `BFsp8HhY...` already supports pre-initializing a `ZAPPOS01` PDA with zero owner signature (`Ix 2`), accepting direct deposits into the off-curve `vault_token_ata` (or pre-funded native SOL directly onto `vault_pda`), and deploying straight into Meteora (`Ix 3`) with **zero EOA private key ever holding custody of deposited principal**.
   - *Constraints:* Standard mobile SPL Send screens often reject off-curve PDA recipients (`TokenOwnerOffCurveError`), and Jupiter swaps (`entrySwapToSolBps > 0`) are intentionally excluded from `Ix 3`'s Meteora-only CPI whitelist.
4. **Zero-Trust Direct On-Chain Open (`@zaplabs/pro open --lock`):**
   - Advanced users running `@zaplabs/pro` locally sign `InitPositionVault (Ix 2)` + `MeteoraCpi (Ix 3)` + `SetVaultLock(1) (Ix 7)` directly from their own machine—funds never touch any protocol handle or server at any point and settle at 0% protocol fee.

---

## 3. Campaign Summary Matrix

| Campaign | Scope | Verified Findings | Verification Artifact | Status |
|---|---|---:|---|---|
| **1. Pinocchio v1.2 Smart-Contract Audit** | `program/src/lib.rs`, 14/14 Meteora IDL checks, live BPF | 28 exploit tests | Compiled `.so` + `--final` immutability | **CLOSED (`0` BPF vulns)** |
| **2. Autonomous Red-Team + Shadow Mainnet** | Off-chain router, monitor, ingestion, serverless APIs | 18 P0/P1 invariants | `14/14` shadow invariants passing | **CLOSED** |
| **3. Round-1 Adversarial Wargame + 10k Fuzzer** | 48 parallel audit shards, 15 PoCs, 50k MM state transitions | 14 (`2C / 7H / 5M`) | `15/15 DEFENDED_SAFE`, `0` fuzz violations | **CLOSED** |
| **4. Round-2 Systems & Crash-Recovery Audit** | Differential patch audit, SIGKILL WAL recovery, 10k PDA fuzz | 9 (`0C / 4H / 5M`) | `10,000/10,000` Ed25519 PDA parity | **CLOSED** |
| **5. Round-3 Sovereign Pro & Cross-Boundary Audit** | `@zaplabs/pro` CLI/SDK, lock/unlock transitions, Flow B | 18 (`4C / 8H / 6M`) | Node v22 + Bun `dist/` + 10k fuzz | **CLOSED** |
| **6. Round-4 Diff Audit + Real `LiteSVM` BPF Suite** | Compiled mainnet `pump_zap_vault.so` SBF bytecode proofs | 6 (`0C / 3H / 3M`) | 11 adversarial BPF aliasing attacks blocked | **CLOSED (`0` BPF vulns)** |
| **7. Round-5 Strategy Forge & Relay Audit** | Strategy compiler, blob relay, direct routes, Layer 1/3 UI | 10 (`2C / 4H / 4M`) | Deterministic PoC regression suite | **CLOSED** |
| **8. Round-6 Zero-Bug Convergence Gate** | 5 consecutive independent audit passes (`20 -> 14 -> 7 -> 1 -> 0`) | 42 (`4C / 20H / 18M`) | Pass 5 confirmed `0C / 0H / 0M` | **CONVERGED (`0` open)** |
| **9. Cold-Treasury Isolation & Keyless-PDA Proof** | Cold treasury separation, direct `route_ata -> vault_pda_ata`, `LiteSVM` | 2 architectural hardenings | Compiled-BPF `LiteSVM` + live `Ix 8` timelock | **VERIFIED** |
| **10. True 0-Hop Keyless Custody & `ZAPING01` (`sBPFv3`) Audit** | `ZAPING01` `LbPair` oracle floor, `keylessVault.ts`, Token-2022 & live mainnet proofs | 16 (`4C / 7H / 5M`) | Compiled `sBPFv3` `LiteSVM` + live mainnet 0-hop SPL & 50/50 txs | **CLOSED (`0` open)** |
| **11. Permissionless Rule-Verified Crank (`ZAPCRANK01`, `sBPFv3`) 3-Pass Convergence** | `program-crank/src/lib.rs`, `packages/pro/src/crank.ts` (`9 -> 2 -> 0`) | 11 (`0C / 6H / 4M / 1L`) | Compiled `sBPFv3` `LiteSVM` + stateful SPL-transferring Meteora fixture | **CONVERGED (`0` open)** |

---

## 4. Key Remediated Findings Across Campaigns

### 4.1 On-Chain Vault Program (`program/src/lib.rs`) — `0` Open Vulnerabilities
- **14/14 Meteora DLMM Discriminators Verified:** Every whitelisted Anchor discriminator (`DISC_INIT_POSITION` through `DISC_CLOSE_IF_EMPTY`, `lib.rs:107-120`) audited against the live `@meteora-ag/dlmm` IDL for exact account index checks and signer constraints.
- **Pre-Funded PDA Griefing Resistance:** `create_pda_account` (`lib.rs:270-347`) handles pre-funded dust lamports via rent top-up + `Allocate` + `Assign` instead of reverting on `CreateAccount`.
- **Premature Vault Close Guard:** `Ix 3` (`lib.rs:786-789`) sets `STATUS_CLOSED` strictly when `PositionV2` lamports reach `0`, preventing `close_position_if_empty` no-ops from prematurely unlocking `SettleSolToOwner(close_vault=1)`.
- **11 Adversarial Account-Aliasing Attacks Verified Rejected in Compiled BPF (`tests/litesvm-vault-security.test.ts`):** Spoofed `owner_dest`, spoofed `treasury`, mismatched `lb_pair` / `position`, uninitialized `vault_pda`, keeper `max_slip > 100`, spoofed `rent_receiver`, spoofed `owner_ata` on `Ix 5`, spoofed `lamport_dest` on `Ix 6`, non-owner `Ix 7` lock, and duplicate mutable `vault_pda == owner_dest`.

### 4.2 Economic, Accounting & Direct-Custody Hardening (Campaigns 2–4)
- **Strict Seed & Treasury Startup Invariants:** Removed all fallback master derivation seeds; live startup hard-fails if required master seeds are absent or if `PROTOCOL_TREASURY_PUBKEY` collides with any hot signer, strategy handle, or derived route pubkey.
- **Anti-ATA-Rent-Drain Refunds (`R1-CRIT-1`, `R2-HIGH-1`):** Eliminated protocol-subsidized recipient ATA creation on unsolicited/invalid refunds, enforced exact 2-signer fee accounting on sponsored sweeps/refunds, and added bounded per-sender sliding-window refund rate limits so keeper wallets remain rent-non-negative.
- **Per-Transaction Receipt Accounting (`R1-CRIT-2`):** Replaced wallet-wide balance polling on direct-custody exits/harvests with exact confirmed transaction metadata (`pre/postBalances` & `pre/postTokenBalances`), combined with globally sorted multi-wallet mutexes and persistent write-ahead logs (`pending_direct_payouts` & `swept_entries`) for `SIGKILL`-safe crash recovery (`R2-HIGH-2`, `R2-MED-1`).
- **Frozen Token ATA Isolation (`R2-HIGH-3`):** Pre-checks frozen state on both `vaultTokenAta` and `ownerTokenAta` so a malicious token freeze can never trap a user's SOL payout during settlement.
- **Zero-Dep Ed25519 `BinArray` PDA Parity (`R1-MED-5`, Round-2 RFC 8032):** Fuzz-tested across 10,000 random `(lbPair, binArrayIndex)` pairs including negative `i64` two's-complement indices and multi-bump decrements with `0` mismatches against `@solana/web3.js` `PublicKey.findProgramAddressSync`, including the canonical `(x === 0n && sign === 1)` check.
- **Unsafe Token-2022 Screening:** Rejects mints with active `FreezeAuthority`, `PermanentDelegate`, `NonTransferable`, or unsafe transfer extensions prior to LP deployment, with safe withheld-fee guards on `CloseAccount`.

### 4.3 Sovereign Pro (`@zaplabs/pro`) & Lock/Unlock Boundary Hardening (Campaigns 5–6)
- **Fixed `getProgramAccounts` Discriminator & `PositionV2` Offset (`R3-CRIT-1..2`):** Corrected `memcmp` filter to base58-encoded `ZAPPOS01` and fixed `PositionV2` liquidity share offset to byte `72` (`repr(C)` exact match).
- **Eliminated Double WSOL Wrap & Added Default Protocol ALT (`R3-CRIT-3..4`, `R4-HIGH-2`):** Narrowed `skipVaultWsolWrap` strictly to duplicate `vaultPda -> vaultWsolAta` transfers + `SyncNative`, compiled `open` and `requote` as v0 transactions with Protocol ALT (`2R3bVDe2Shphq6xsf7KVokFrLqmyCkmiNjeUP3FZUaKM`), and made Meteora instruction translation fail-closed on unknown discriminators (`R3-HIGH-7`).
- **Locked-Vault Trigger & Re-Anchor Safety (`R3-HIGH-1..4`, `R4-MED-2..3`):** Off-chain router pre-checks `vd[139] === 1` before sweeping triggers (immediately bouncing triggers back cleanly), background monitor re-anchors cost-basis ledgers on `1 -> 0` unlock transitions once a positive pool price is observed, and the serverless rule API returns `HTTP 409` on arming while permitting disarm-only cleanup on locked vaults.
- **Atomic Lockfiles & Keypair Hardening (`R3-MED-3`, `R4-HIGH-1`):** `packages/pro` uses single-FD `openSync` + `fstatSync` (`0600` permission & `[0..255]` integer checks) and atomic temp-file + POSIX `linkSync` PID lockfiles.

### 4.4 Strategy Forge, `@zapforge` Routing & 5-Pass Convergence Gate (Campaigns 7–8)
- **48-Byte `ZAPSPEC1` Cryptographic Commitment & Full Byte Verification (`R5-HIGH-3..4`, `R6-HIGH-9`, `R6P2-HIGH-1`):** Both the Strategy Forge route page (`/s/:slug`) and the live `/track` compliance auditor compute WebCrypto `SHA-256` locally and verify every decoded parameter byte `[9..28]` + 20-byte hash prefix `[29..48]` of `ZAPSPEC1`, with polarity-aware (`isTokenX`) cost-basis floor checks for both canonical `TOKEN/WSOL` and inverted `WSOL/TOKEN` pools.
- **`@zapforge` Anti-Hijack & Replay-Protected Ed25519 Overrides (`R6-HIGH-1`, `R6P2-MED-7`):** Unauthenticated web binding changes are rejected (`HTTP 409`) whenever an open Forge vault exists or a recent binding cooldown is active; signed wallet overrides require `PublicKey.isOnCurve`, strict `:timestampMs` domain separation, tight future skew bounds, and strict timestamp monotonicity.
- **Cross-Door & Multi-Vault Ambiguity Isolation (`R5-MED-1`, `R6-HIGH-2`, `R6P2-MED-5`):** Standard strategy handles never close `forge_slug` vaults, and ambiguous multi-vault triggers auto-refund 100% rather than closing an arbitrary position.
- **Zero-Swap MM Rebalance Atomicity & Fallback Safety (`R6-CRIT-1`, `R6P2-CRIT-1`, `R6P3-CRIT-1`, `R6P4-MED-1`):** Threaded `forgeSpec` across all MM open, retry, and rebalance paths; enforced `NOOP_SKIPPED` whenever any deployable side has a null target range or zero add instructions across primary, `>1,232B` no-claim, and 2-step fallbacks; added post-Step-1 ATA completeness verification so partial RPC lag preserves SQLite cost-basis floors for automatic recovery.
- **Relay Queue Isolation & Anti-Starvation (`R5-CRIT-1`, `R5-HIGH-2`, `R6-HIGH-10`):** Separated fast mint/bind relay loops from LLM compile loops, enforced bounded per-IP sliding-window rate limits and active-first queue prioritization, deleted completed/expired relay blobs promptly, and bounded all in-memory caches and WebSocket subscription sets.
- **5-Pass Convergence Curve:** `Pass 1 (20) -> Pass 2 (14) -> Pass 3 (7) -> Pass 4 (1) -> Pass 5 (0 CRITICAL / 0 HIGH / 0 MEDIUM)`.

### 4.5 True 0-Hop Keyless Custody & `ZAPING01` (`sBPFv3`) On-Chain Oracle Proof (Campaign 10)
- **`ZAPING01` (`8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE`, `sBPFv3` `Flags: 0x3`) Permanently Immutable (`Upgrade Authority: none`):** Upgrade authority permanently renounced via `--final` at Slot `479930467` (tx `58s933MA8k7wwTRnRuuWUCVr2fnzdjFhUXw9T3Bj2g9xzdMU2cvhLyFZQgeCnD12eoxCGduqXAX1skrTRj1VjUBb`) alongside `ZAPPOS01` (`BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`, `Upgrade Authority: none`).
- **On-Chain Anti-Sandwich Oracle (`ZAPING01`):** Enforces a hard-coded **93% Meteora `LbPair` active-bin oracle floor** (using overflow-safe normalized Q64 fixed-point exponentiation across both canonical `TOKEN/WSOL` and inverted `WSOL/TOKEN` pools) plus a **1.0 SOL minimum WSOL reserve** check, proving in compiled-BPF `LiteSVM` that even a compromised keeper passing `min_wsol_out = 1` with a 50% sandwich cut hard-reverts (`Custom(1004)`).
- **Zero-EOA-Transit Live Mainnet Proofs:**
  - *0% Entry-Swap SPL (`/s/ladder`, `$BONK`):* Direct user transfer into keyless `ZAPPOS01` Vault PDA ATA (`2J3Q7SBgcXvunPcJHnH5q5RGb3bDyJM5Dbs4hZPZs6Anm9dwJ46FQJ9saSevatw7gtQFQ3PYUCx9rdqCZiVibAYd`) -> keyless Meteora open (`51q1p1xqHP7suAyZpdzySqvWbJ79naTGaLZ5SxvfedjZKwMae63DEtXeVKi3hvL6hA4tH4Eu1dnV5sVnFmLBxbKN`) -> full settlement & PDA close (`2Hyy5p7wR1V57icr5ZxfxWrT6f61iGNbWTy4DSSuGRtmDDUEZmxyX79rY3pRGjNwdYUi6PyoUmLjvxTYG6Wdvyfc`).
  - *50/50 Swap Ingress (`/s/chop50`, `$BONK`):* Direct user transfer into keyless `ZAPING01` `IngressPDA` ATA (`4Zgq4K45vKNzi4jM7aQKjnMytRRQCNoaT6ySdGDy1ENBER4Abju31eMVqrkJGEjW3ZfWNYENr9KwT4CsZPuj2WhN`) -> on-chain oracle-verified `ZAPING01` Jupiter CPI swap (`5wQoRuw6uii4rBji4EykGwsynmzLwiSAnVE3aNhFod3Ax9GnWkGGNYmbP5QzSyteg75QYzCbCteD82vx5Wdt3MqN`) -> 2-sided `ZAPPOS01` Meteora open (`2brDytWhvKZsEJX34aT9o5aFutTZZjCgabqh6b4gcRs2ybE2wHtnXQHMHmdpCptTRhsJLEbwybdTKvfo75sPMsnL`) -> full settlement & PDA close (`4uUeq5Uu8BknT9WPBW4cTwbTP1Kq5XCq1zNEdaLsvQFBkKa9bPZQkUxdYJafJHpBgRhVmshvMMJQitRtmmf4iXGS`).
- **Keyless Engine Hardening (15 Findings Closed):** Closed multi-layer keeper-rent anti-drain caps (`REFUNDED`/`FAILED` counted in 24h limits, global 24h cap, 2h open/close cooldown, sub-dust ignore, `BinArray` pre-existence check, `keeper_0` reimbursement), Token-2022 `NonZeroWithheldAmount` (`0x26`) safe exit/refund guards, closed-`vaultWsolAta` SystemProgram ownership recovery, post-open accidental 2nd-deposit auto-sweeper, chunked >100-intent watcher pagination, crash recovery for stale `DEPLOYING`/`REFUND_PENDING` intents, `SOL`-mode market-price sanity check, and Token-2022 `TransferHook`/`NonTransferable` screening.

### 4.6 Permissionless Rule-Verified Crank (`ZAPCRANK01`, `sBPFv3`) 3-Pass Convergence (Campaign 11)
- **Mainnet Deployment Status:** Deployed `ZAPCRANK01` (`DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL`, `sBPFv3` `Flags: 0x3`, `34,120` bytes, SHA-256 `4ce5958f06c3a1e30e202d120a8c18ddc4b2e6b34a6ef229a9950d2844a582b2`, Slot `479960187`, `crank_signer` PDA `F92vCGwjxJRvnqZnbxShTyHd2CnWRuD6VTDQpwk5aoqU`). Temporary upgrade authority is retained solely during the 48h `keeper_2` timelock soak window and will be permanently renounced (`--final`) after Monday's live mainnet crank proof. Both core custody programs (`ZAPPOS01` `BFsp8HhY...` and `ZAPING01` `8T4Rf94k...`) remain permanently **`Upgrade Authority: none`**.
- **3-Pass Pre-Deploy Convergence Curve (`Pass 1: 4H/4M/1L -> Pass 2: 2H/0M -> Pass 3: 0C/0H/0M`):**
  - **`PositionV2` 69-Bin Envelope Clamping & Atomic `SPLIT_DUAL`:** Unpacks live Meteora `PositionV2` (`lower_bin_id @ 7912`, `upper_bin_id @ 7916`) to clamp target ranges deterministically without ever breaching `cost_basis_bin` floors, and supports atomic `Remove + Add_ASK + Add_BID` (`side_mode = 4`) when `askShape != bidShape`.
  - **Anti-Grief Post-Add ATA Delta Verification & `ImBalanced`-Only Enforcement (`H-1`):** Restricts `StrategyType` strictly to `ImBalanced` (`6..=8`, blocking `SpotBalanced` 1-unit caps) and re-reads canonical vault ATAs AFTER `AddLiquidity` CPI to verify `>= 98%` of balances actually left vault ATAs into Meteora reserves.
  - **Anti-Suppression `PositionV2.liquidity_shares` Scan (`H-2`, `P2-H2`):** Scans all 70 bins of `PositionV2.liquidity_shares` (`pd[72..1192]`) post-Remove, blocking both `remove=0`/`bps=1` and dust-on-empty-side cooldown-hijack attacks whenever the opposite side retains active shares and a valid clamped range.
  - **Opposite-Side Stranding & Cross-Side Token Injection Guards (`H-3`, `H-4`):** Enforces `ask_min >= 0`, `bid_max <= 0`, zero cross-side amounts prior to Remove CPI, and unconditional opposite-side stranding protection.
  - **Rent-Reclaim `Ix 2: CloseVaultSpec` & SDK Fail-Closed Setup Allowlist (`M-1..M-4`, `P2-H1`):** Reclaims 100% of `VaultSpecPDA` rent strictly to `rent_payer` (dust-lamport GC immune & same-tx compatible with `SettleSolToOwner(close_vault=1)`), and restricts `packages/pro/src/crank.ts` setup instructions strictly to `ASSOCIATED_TOKEN_PROGRAM_ID` and Meteora bin-array/bitmap init (unconditionally dropping `wrapSOL`/`unwrapSOL` ixs so cranker SOL can never be drained).

---

## 5. Responsible Disclosure

If you discover a potential vulnerability in `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`, `@zaplabs/pro`, or `zaplabs.io`, please contact **security@zaplabs.io** with a reproducible proof-of-concept before public disclosure.
