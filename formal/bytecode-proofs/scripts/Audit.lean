-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs
open Lean Meta

/-- The theorems this package claims. Each must exist, be a theorem, and
depend on no axiom outside Lean's three standard ones. -/
def claimed : List Name := [
  `BytecodeProofs.Zappol01.load, `BytecodeProofs.Zappol01.load_configFor,
  `BytecodeProofs.Zappol01.verify_ok, `BytecodeProofs.Zappol01.deployable_ok,
  `BytecodeProofs.Zappol01.dispatch_rejects, `BytecodeProofs.Zappol01.entry_rejects_unknown_tag,
  `BytecodeProofs.Zappol01.run_rejects_unknown_tag, `BytecodeProofs.Zappol01.run_concrete_tag09,
  `BytecodeProofs.Zappos01.load, `BytecodeProofs.Zappos01.load_configFor,
  `BytecodeProofs.Zappos01.verify_ok, `BytecodeProofs.Zappos01.deployable_ok,
  `BytecodeProofs.Zappos01.settle_unsigned_rejects,
  `BytecodeProofs.Zappos01.run_settle_unsigned_rejects,
  -- Milestone 2: entrypoint to exit, every serialized input
  `BytecodeProofs.serialized_input, `BytecodeProofs.Input.record_unchanged,
  `BytecodeProofs.Input.lamports_unchanged,
  `BytecodeProofs.Zappol01.walk, `BytecodeProofs.Zappol01.unknown_tag_rejected,
  `BytecodeProofs.Zappos01.walk, `BytecodeProofs.Zappos01.unknown_tag_rejected,
  `BytecodeProofs.Zappos01.unsigned_rejected, `BytecodeProofs.Zappos01.unsigned_missing_signature,
  `BytecodeProofs.zappol01_unknown_tag, `BytecodeProofs.zappos01_unknown_tag,
  `BytecodeProofs.zappos01_unsigned, `BytecodeProofs.zappos01_unsigned_missing_signature,
  `BytecodeProofs.unsigned_settle_exists,
  -- Milestone 3: the settle fee and the lamport moves
  `BytecodeProofs.Zappos01.mul_spec, `BytecodeProofs.Zappos01.div_spec,
  `BytecodeProofs.Zappos01.fee_zero_branch, `BytecodeProofs.Zappos01.fee_cap,
  `BytecodeProofs.Zappos01.fee_muldiv, `BytecodeProofs.Zappos01.fee_spec,
  `BytecodeProofs.Zappos01.feeOf_owner, `BytecodeProofs.Zappos01.feeOf_le,
  `BytecodeProofs.Zappos01.move_vault, `BytecodeProofs.Zappos01.move_owner,
  `BytecodeProofs.Zappos01.move_treasury, `BytecodeProofs.Zappos01.settle_block,
  `BytecodeProofs.Zappos01.settle_exits, `BytecodeProofs.Zappos01.settle_effects,
  `BytecodeProofs.Zappos01.settled_conserves, `BytecodeProofs.Zappos01.settled_frame,
  `BytecodeProofs.Zappos01.rec_of_input, `BytecodeProofs.Zappos01.apart_of_input,
  `BytecodeProofs.Zappos01.settle_start_exists,
  -- Milestone 4: SettleSolToOwner from the entrypoint to the exit
  `BytecodeProofs.serialized_full, `BytecodeProofs.Zappos01.key_names,
  `BytecodeProofs.Zappos01.leaf_spec, `BytecodeProofs.Zappos01.min_balance_spec,
  `BytecodeProofs.Zappos01.minBalance_live, `BytecodeProofs.Zappos01.minBalance_former,
  `BytecodeProofs.Zappos01.run_entry, `BytecodeProofs.Zappos01.settle_checks,
  `BytecodeProofs.Zappos01.settle_runs, `BytecodeProofs.Zappos01.close_wipes,
  `BytecodeProofs.Zappos01.settle_sol_to_owner, `BytecodeProofs.Zappos01.Settled.balances,
  `BytecodeProofs.run_trace, `BytecodeProofs.settlement,
  `BytecodeProofs.zappos01_settle_sol_to_owner]

#eval show MetaM Unit from do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in claimed do
    let some (.thmInfo _) := env.find? n | throwError "missing theorem {n}"
    let axs ← collectAxioms n
    for a in axs do
      unless ok.contains a do throwError "{n} depends on non-standard axiom {a}"
    IO.println s!"{n}: axioms {axs.toList}"
  IO.println s!"axioms: {claimed.length} theorems, only propext / Classical.choice / Quot.sound"
