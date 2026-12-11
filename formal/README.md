# ZapLabs formal verification (Lean 4)

Machine-checked proofs about the arithmetic and authorization logic of the four ZapLabs Solana
programs, written in pure Lean 4 `v4.36.0` (no Mathlib). The proofs are kernel-checked; the axiom
audit shows no `sorry`, no `admit`, no custom axiom and no `native_decide`.

| Program | Mainnet ID | Source | Lean module |
|---|---|---|---|
| `ZAPPOS01` vault (immutable) | `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws` | `program/src/lib.rs` | `ZapLabs/Vault.lean` |
| `ZAPING01` swap ingress (immutable) | `8T4Rf94kBPr9dWwWn69Sj9pMEUTL7Zb7afp6auBhnTzE` | `program-ingress/src/lib.rs` | `ZapLabs/IngressOracle.lean` |
| `ZAPCRANK01` permissionless crank | `DTgiAK6dJPz74xPnQWKNTXoTcwqiqPiEUWufvBNBjghL` | `program-crank/src/lib.rs` | `ZapLabs/Crank.lean` |
| `ZAPPOL01` zero-admin autonomous LP | not deployed (staged binary only) | `program-pol/src/lib.rs` | `ZapLabs/PolAutonomous.lean` |

## Reproduce (one command)

```bash
# needs elan: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
cd formal && ./audit.sh        # lake build + forbidden-token scan + #print axioms audit
./diff/run.sh                  # optional: Lean-vs-Rust differential test (needs cargo)
```

`audit.sh` fails unless the build is clean (zero errors, zero warnings; `warningAsError = true`),
no Lean source contains `sorry`/`admit`/`axiom`, and every theorem's `#print axioms` lists only
`propext`, `Classical.choice`, `Quot.sound` (or nothing). A clean build takes about 6 s.

## How the models correspond to the Rust

* Every Lean definition carries the Rust file and line numbers it transcribes (sources as of
  private-repo commit `7eda7ff` for the three deployed programs, byte-identical to `program*/src/lib.rs` in `zaplabs-security`).
* Rust integers are modelled as `Nat`/`Int` with their exact overflow behaviour: `saturating_*`
  clamps, `checked_*` returns `Option`, `wrapping_add` is `% 2^n`, and because all four release
  profiles set `overflow-checks = true`, a plain `u128` `*` overflow aborts the transaction
  (modelled as an error). `checked_shl` is modelled as it behaves: it rejects only shift
  amounts `>= 128` and silently drops high bits.
* **Differential test.** `diff/` is a Rust crate whose `build.rs` copies the *verbatim* text of
  the pure arithmetic functions out of the four `lib.rs` files at build time
  (`compute_fair_wsol_from_lb_pair` with all of `Fp64`, `compute_clamped_side_range`,
  `verify_add_liquidity_payload`, `min_required_deploy`, and the settlement split block of
  `ix_settle_sol_to_owner`; for ZAPPOL01 the whole `pure` section of `program-pol/src/lib.rs`).
  `lake exe verify-vectors` evaluates the Lean models on 207,318
  boundary vectors (`active_id` at ±500,000 and `i32::MIN/MAX`, bin steps 0..65535, envelope
  edges, `i32` saturation, cost-floor edges, fee 0/10/200/201/65535, `u64::MAX` balances; for
  ZAPPOL01, flash wicks to `i32::MIN/MAX`, inverted ratchets, envelope-boundary bins, `u64::MAX`
  slots, the 98% and 256-unit dust edges, and v1.1 rolls: moves of +-35 to +-443,636 bins and position
  envelopes at the `i32` limits) and the crate recomputes each one with the real Rust code:
  **207,318 compared, 0 mismatches**.

### Not modelled (assumed to pass)

Account ownership, PDA derivation, discriminators, data lengths, signer flags other than the ones
named in the theorems, and the CPIs themselves (represented by the balances they leave behind).
These are byte comparisons and runtime behaviour, not arithmetic; they are covered by the LiteSVM
suites in `tests/`. These are proofs about faithful *models* of the Rust source, not about the
compiled sBPF bytecode; the differential test ties the two together for the pure functions.

## What is proven

### `ZapLabs/Vault.lean` (ZAPPOS01)

| Theorem | Statement |
|---|---|
| `owner_only_value_conservation` | A successful `SettleSolToOwner` was authorized (owner, or unlocked vault plus whitelisted keeper), pays only `vault.owner` and `config.treasury`, `owner_amount + fee = distributable`, `vault' + distributable = vault`, `fee * 10000 <= distributable * 200`, no `u64` overflow. |
| `sovereign_exit_zero_fee` | An owner-signed settlement charges `fee = 0` and the owner receives all of `distributable`, whatever `config.fee_bps` is. |
| `micro_fee_rent_floor_safety` | A treasury holding `>= 890,880` lamports (the rent-exempt minimum of a 0-byte account) still holds `>= 890,880` after any fee credit. |
| `timelock_non_bypassable` | `ExecuteConfigUpdate` succeeds only if `now >= executable_after`, the proposal has not expired (`now <= executable_after + 7 d`), the signer is the config authority, `config.nonce == expected_nonce`, `fee_bps <= 200`, and a rotated authority co-signed; the new config is exactly the proposal with `nonce + 1`. |
| `propose_then_execute_waits_48h` | A proposal queued at `t0` can only execute at `now >= t0 + 172,800`. |
| `emergency_update_invalidates_pending` | After any instant `UpdateConfig`, a proposal snapshotted at the old nonce can never execute. |
| `update_config_no_escalation` | The instant path can only keep or lower the fee, never moves the treasury, and leaves each keeper slot revoked or already authorized. |
| `saturday_proposal_not_before_unlock` | The queued proposal (`executable_after = 1797113849` = `2026-12-12T22:17:29Z`) cannot execute a second earlier. |

### `ZapLabs/IngressOracle.lean` (ZAPING01)

| Theorem | Statement |
|---|---|
| `reserve_depth_enforced` | Passing the guard implies the verified pool WSOL reserve held `>= 1,000,000,000` lamports. |
| `oracle_floor_soundness` | Passing the guard implies tokens left the ingress ATA, WSOL arrived without saturation, `delta >= keeper_min_out`, `fair * 9300` did not overflow `u128`, and `delta >= floor(fair * 9300 / 10000)`, for canonical and inverted pools. |
| `oracle_floor_exact` | When the computed price has a negative binary exponent, `fair` is the exact floor of `tokens_spent * m / 2^|e|` (no wraparound), so the 93% floor holds against the exact Q64 price. |
| `polarity_inverted_is_negated` | Inverted pools (`!is_token_x`) price exactly as canonical pools at `-active_id`. |
| `fromRatio_normalized`, `mul_normalized`, `pow_normalized` | `Fp64` mantissas stay in `[2^63, 2^64)`; `mul`/`pow` can never overflow `u128` (the claim in the comment at `program-ingress/src/lib.rs:252`). |
| `scale_exact_of_neg_exp` | `scale_u64` is exact floor division for negative exponents. |

### `ZapLabs/Crank.lean` (ZAPCRANK01)

| Theorem | Statement |
|---|---|
| `clamped_range_respects_envelope_and_cost_floor` | Every accepted target has `pos_lower <= min_bin <= max_bin <= pos_upper`; with the cost floor locked, ASK/DUAL targets satisfy `min_bin >= cost_basis_bin` on canonical pools and `max_bin <= cost_basis_bin` on inverted pools. |
| `drift_and_cooldown_required` | An accepted crank implies `natAbs(active_id - last_center_bin) >= trigger_drift_bins` and `now - last_rebalance_ts >= cooldown_secs` (exact, unsaturated). |
| `anti_grief_imbalanced_and_non_stranding` | An accepted crank uses `strategy_type in {6,7,8}` (both payloads under SPLIT_DUAL), and for ASK, BID and SPLIT_DUAL the targeted side(s) had a balance and `final * 100 <= post * 2` (`>= 98%` actually deployed). |
| `add_liquidity_payload_sound` | An accepted payload uses exactly the clamped bins, the live active bin, `0 <= slippage <= 100` bins and a shape-matching ImBalanced strategy. |
| `min_required_deploy_98` | `min_required_deploy` is the 98% rule. |

### `ZapLabs/PolAutonomous.lean` (ZAPPOL01, staged, not deployed)

The four directory properties, plus the v1.1 rolling guarantee (`S5`). Unlike the modules above, this
one also models the program's account binding and the Meteora CPIs it builds, with their token and
lamport movements (`S1`), and the pool as a state machine over arbitrary transaction sequences
(`S2`, `S3`, `S5`).

| Theorem | Statement |
|---|---|
| `S1_no_principal_extraction` | For every instruction, with or without a roll, and every account list that passes `bind_common` + `bind_pool_accounts` (+ the roll-block checks), each CPI targets the Meteora DLMM program; every token movement it requests is between the pool's own ATAs (fixed at genesis) and the reserves the live LbPair records; every lamport movement is the current position's rent into the pool's rent vault PDA, or rent out of that vault into the newly created position. Assumes those reserves are not the pool's ATAs. |
| `S2_zero_admin_and_ratchet_monotonicity` | No outcome of `ObserveOracle`, `CrankReprice` or `CompoundFees` depends on who sends it; no transaction sequence changes the genesis parameters; with `ratchet_mode = 1`, over any sequence the floor only rises (canonical) or only falls (inverted). |
| `S3_flash_loan_single_slot_immunity` | An observation in any slot before `last_obs_slot + min_obs_slots` (`>= 5`) is refused; over any `k` transactions, with arbitrary spot bins, the EWMA bin moves by at most `k * max_step_bins`. |
| `S4_non_stranding_redeployment` | Every accepted `CrankReprice` / `CompoundFees` leaves, of each token, `post * 100 <= pre * 2` idle (at least 98% redeployed) or at most 256 base units of rounding dust. |
| `S5_unbounded_rolling` | (v1.1) Whatever the distance between the EWMA bin and the current position, once the gates pass and the active bin is inside `[e - hw, e + hw]`, a reprice (ratchet off) is accepted, rolling to a fresh `[e - 34, e + 34]` position when the range no longer fits: no 1,400-bin ceiling. Every accepted reprice lands its range inside the position it deploys into. Each roll advances `position_epoch` by exactly one and nothing lowers it, so each roll's base PDA `["zappol_base", pool, epoch]` is fresh. |

What these do *not* say: S3 bounds the oracle per observation; it does not stop an attacker who
holds the price across `k` observations (`k * min_obs_slots` slots) from moving the EWMA by up to
`k * max_step_bins`. S1 is about the CPIs this program emits; Meteora's own pricing, rounding and
fee behaviour is outside the model; `tests/program-pol-meteora-real.test.ts` runs the staged binary
against the real mainnet Meteora DLMM bytes (fetched and sha256-pinned by
`scripts/fetch-meteora-dlmm.sh`), including rolls across negative bin arrays and a 1,701-bin roll.
In ratchet mode 1 a pump raises the floor permanently, so liquidity can sit out of range after a dump.

**v1.0 -> v1.1 finding (real Meteora only).** v1.0 required `post * 100 <= pre * 2` with no dust
allowance. Real Meteora leaves 1-5 base units per side after an add; once the price had crossed the
position, the side that had sold out held only that dust, nothing could place it, and every
`CrankReprice` reverted with `ERR_STRANDED_LIQUIDITY`. The mock never left dust, so the v1.0 suite
passed. v1.1 tolerates up to 256 base units.

## Findings: where the code differs from the informal claims

1. **Cost floor is side- and polarity-specific.** The blanket claim "`cost_floor_locked ->
   min_bin >= cost_basis_bin`" is false. The BID side has no cost constraint (by design; it buys
   rather than sells), and on inverted pools the constraint is a ceiling on `max_bin`.
   `bid_side_has_no_cost_floor` is a concrete witness. The proven statement is the precise one.
2. **`scale_u64` truncates for astronomically priced pools.** For a non-negative price exponent,
   `prod.checked_shl(sh)` drops high bits instead of failing (`scale_truncates_for_huge_prices`).
   The oracle floor is exact only when the price is `< 2^63` lamports per raw token unit, which
   covers every real Meteora pool; triggering truncation needs a pool price `>= 2^64` lamports per
   raw unit and a swap of `>= 2^62` raw units. ZAPING01 is immutable, so this is recorded as a
   documented precondition, not a fix.
3. **Pending proposals expire.** `ExecuteConfigUpdate` also rejects proposals more than 7 days
   past `executable_after`, and any instant `UpdateConfig` (Ix 1) bumps the nonce and permanently
   invalidates the queued proposal.

## Axiom audit (`#print axioms`, abridged)

```
'ZapLabs.Vault.owner_only_value_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZapLabs.Vault.timelock_non_bypassable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZapLabs.Ingress.oracle_floor_soundness' depends on axioms: [propext, Quot.sound]
'ZapLabs.Ingress.reserve_depth_enforced' depends on axioms: [propext, Quot.sound]
'ZapLabs.Crank.clamped_range_respects_envelope_and_cost_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZapLabs.Crank.anti_grief_imbalanced_and_non_stranding' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZapLabs.Pol.S1_no_principal_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZapLabs.Pol.S2_zero_admin_and_ratchet_monotonicity' depends on axioms: [propext, Quot.sound]
'ZapLabs.Pol.S3_flash_loan_single_slot_immunity' depends on axioms: [propext, Quot.sound]
'ZapLabs.Pol.S4_non_stranding_redeployment' depends on axioms: [propext, Quot.sound]
'ZapLabs.Pol.S5_unbounded_rolling' depends on axioms: [propext, Classical.choice, Quot.sound]
AUDIT OK: 65 theorems, 0 sorry/admit/axiom, only standard kernel axioms
```
