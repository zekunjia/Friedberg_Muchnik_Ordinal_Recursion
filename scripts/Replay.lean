import Friedberg_Muchnik_Ordinal_Recursion
import Lean.Replay
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut external : Std.HashMap Name ConstantInfo := {}
  let mut groups : Array (Std.HashMap Name ConstantInfo) := Array.replicate mods.size {}
  let mut total : Nat := 0
  let mut skipped : Nat := 0
  for (name, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | throwError "No module for {name}"
    let origin := mods[idx.toNat]!
    if (`Friedberg_Muchnik_Ordinal_Recursion).isPrefixOf origin then
      groups := groups.modify idx.toNat (fun g => g.insert name ci)
      total := total + 1
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        logInfo m!"Non-logical implementation {name} in {origin}"
    else
      external := external.insert name ci
  unless total > 0 do throwError "No library declarations"
  let mut kernel := (← mkEmptyEnvironment).toKernelEnv
  kernel ← kernel.replay external
  logInfo "Checked external dependencies in a fresh kernel environment."
  let mut count : Nat := 0
  for group in groups do
    if group.isEmpty then continue
    kernel ← kernel.replay group
    count := count + 1
  let targets := #[
    ``OrdinalRecursion.exists_strongly_incomparable,
    ``OrdinalRecursion.exists_full_support_disagreement,
    ``OrdinalRecursion.exists_pair_for_all_evaluators,
    ``OrdinalRecursion.weak_incomparable_high,
    ``OrdinalRecursion.regularity_and_weak_incomparability,
    ``OrdinalRecursion.AlephOmegaOne.weak_comparison_and_cofinalities,
    ``OrdinalRecursion.AlephOmegaOne.weak_comparison_at_aleph,
    ``OrdinalRecursion.exists_level_with_full_support_disagreement,
    ``OrdinalRecursion.AlephOmega.minima,
    ``OrdinalRecursion.AlephOmegaOne.minima,
    ``OrdinalRecursion.AlephOmegaOne.separation]
  for target in targets do
    let some ci := kernel.find? target | throwError "Missing theorem after replay: {target}"
    unless ci.isTheorem do throwError "Not a theorem after replay: {target}"
  logInfo m!"Replayed {count} modules. Checked {targets.size} target proofs."
  logInfo m!"{total} declarations, including {skipped} unsafe or partial implementations."
