import ZapLabs.Prelude
import ZapLabs.Vault
import ZapLabs.IngressOracle
import ZapLabs.Crank
import ZapLabs.PolAutonomous

/-!
# Axiom audit

`#print axioms` for every theorem in the development. Each must list only Lean's standard kernel
axioms (`propext`, `Classical.choice`, `Quot.sound`) or none at all: no `sorryAx`, no custom
axioms, no `Lean.ofReduceBool` (no `native_decide`). `lake build` prints this report;
`./audit.sh` reprints it and fails on anything else.
-/


-- ZapLabs/Prelude.lean (4 theorems)
#print axioms ZapLabs.clamp_ge_lo
#print axioms ZapLabs.clamp_le_hi
#print axioms ZapLabs.clamp_of_mem
#print axioms ZapLabs.satSubI64_ge_imp

-- ZapLabs/Vault.lean (13 theorems)
#print axioms ZapLabs.Vault.timelock_is_172800
#print axioms ZapLabs.Vault.fee_le_two_percent
#print axioms ZapLabs.Vault.fee_bound
#print axioms ZapLabs.Vault.settleSplit_spec
#print axioms ZapLabs.Vault.owner_only_value_conservation
#print axioms ZapLabs.Vault.settle_fee_cases
#print axioms ZapLabs.Vault.sovereign_exit_zero_fee
#print axioms ZapLabs.Vault.micro_fee_rent_floor_safety
#print axioms ZapLabs.Vault.timelock_non_bypassable
#print axioms ZapLabs.Vault.propose_then_execute_waits_48h
#print axioms ZapLabs.Vault.emergency_update_invalidates_pending
#print axioms ZapLabs.Vault.update_config_no_escalation
#print axioms ZapLabs.Vault.saturday_proposal_not_before_unlock

-- ZapLabs/Crank.lean (13 theorems)
#print axioms ZapLabs.Crank.applyFloor_ok
#print axioms ZapLabs.Crank.applyCeil_ok
#print axioms ZapLabs.Crank.clampTo_ok
#print axioms ZapLabs.Crank.clamped_range_respects_envelope_and_cost_floor
#print axioms ZapLabs.Crank.bid_side_has_no_cost_floor
#print axioms ZapLabs.Crank.maxAllowedSlipBins_le
#print axioms ZapLabs.Crank.add_liquidity_payload_sound
#print axioms ZapLabs.Crank.crank_ok
#print axioms ZapLabs.Crank.drift_and_cooldown_required
#print axioms ZapLabs.Crank.min_required_deploy_98
#print axioms ZapLabs.Crank.final_balance_le_two_percent
#print axioms ZapLabs.Crank.step8_strategies
#print axioms ZapLabs.Crank.anti_grief_imbalanced_and_non_stranding

-- ZapLabs/IngressOracle.lean (15 theorems)
#print axioms ZapLabs.Ingress.Fp64.normalized_mk
#print axioms ZapLabs.Ingress.reserve_depth_enforced
#print axioms ZapLabs.Ingress.oracle_floor_soundness
#print axioms ZapLabs.Ingress.polarity_inverted_is_negated
#print axioms ZapLabs.Ingress.shrink_spec
#print axioms ZapLabs.Ingress.grow_spec
#print axioms ZapLabs.Ingress.shrink_pos
#print axioms ZapLabs.Ingress.shrink_lt64
#print axioms ZapLabs.Ingress.fromRatio_normalized
#print axioms ZapLabs.Ingress.mul_normalized
#print axioms ZapLabs.Ingress.powLoop_normalized
#print axioms ZapLabs.Ingress.pow_normalized
#print axioms ZapLabs.Ingress.scale_exact_of_neg_exp
#print axioms ZapLabs.Ingress.scale_truncates_for_huge_prices
#print axioms ZapLabs.Ingress.oracle_floor_exact

-- ZAPPOL01 (program-pol): directory properties S1-S4 and their lemmas
#print axioms ZapLabs.Pol.validate_params_bounds
#print axioms ZapLabs.Pol.clampStep_abs_le
#print axioms ZapLabs.Pol.stepMag_le
#print axioms ZapLabs.Pol.observe_step_bound
#print axioms ZapLabs.Pol.ewmaBin_shift_le
#print axioms ZapLabs.Pol.stepObserve_q
#print axioms ZapLabs.Pol.stepReprice_fields
#print axioms ZapLabs.Pol.stepCompound_eq
#print axioms ZapLabs.Pol.clampTarget_within
#print axioms ZapLabs.Pol.planReprice_target
#print axioms ZapLabs.Pol.planReprice_floor
#print axioms ZapLabs.Pol.step_epoch
#print axioms ZapLabs.Pol.run_epoch_monotone
#print axioms ZapLabs.Pol.step_q_bound
#print axioms ZapLabs.Pol.run_q_bound
#print axioms ZapLabs.Pol.S3_flash_loan_single_slot_immunity
#print axioms ZapLabs.Pol.S2_zero_admin_and_ratchet_monotonicity
#print axioms ZapLabs.Pol.S4_non_stranding_redeployment
#print axioms ZapLabs.Pol.S1_no_principal_extraction
#print axioms ZapLabs.Pol.S5_unbounded_rolling
