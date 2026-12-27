import SphincsG

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a
headline theorem (`Statement.lean` of each variant, `Bound.lean` of each ITSR notion), one of the main intermediate results, or any declaration of any
module of the development (every module under `SphincsG`) depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of `sorry` or the
`Lean.ofReduceBool` of `native_decide`. Run by `lake build` (library `Checks`, `lakefile.toml`).
-/

/-- info: 'SphincsG.SW.security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.security

/-- info: 'SphincsG.SW.Proof.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.decomposition

/-- info: 'SphincsG.SW.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.correctness

/-- info: 'SphincsG.SW.Proof.correctnessExperiment_eq_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.correctnessExperiment_eq_hw

/-- info: 'SphincsG.SW.Proof.abortProbability_eq_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.abortProbability_eq_hw

/-- info: 'SphincsG.ITSR.ITSRGRCS.romBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.ITSR.ITSRGRCS.romBound

/-- info: 'SphincsG.SW.Proof.forgeAdvantage_le_of_itsrgrcs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.forgeAdvantage_le_of_itsrgrcs_le

/-- info: 'SphincsG.SW.Proof.soundAdvantage_recomputeGrind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.soundAdvantage_recomputeGrind

/-- info: 'SphincsG.SW.Proof.complete_recomputeGrind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.complete_recomputeGrind

/-- info: 'SphincsG.SW.Proof.prfReductionSW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.prfReductionSW_eq

/-- info: 'SphincsG.SW.Proof.itsrsReductionSW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.itsrsReductionSW_eq

/-- info: 'SphincsG.SW.Proof.forsHtReductionSW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.forsHtReductionSW_eq

/-- info: 'SphincsG.SW.Proof.forgeExperiment_internalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.forgeExperiment_internalize

/-- info: 'SphincsG.SW.Proof.soundAdvantage_internalize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.soundAdvantage_internalize_le

/-- info: 'SphincsG.SW.Proof.decompositionPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.decompositionPure

/-- info: 'SphincsG.HW.security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.security

/-- info: 'SphincsG.HW.securityRom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.securityRom

/-- info: 'SphincsG.ITSR.ITSRGRC.romBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.ITSR.ITSRGRC.romBound

/-- info: 'SphincsG.HW.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.correctness

/-- info: 'SphincsG.HW.Proof.Corr.tableAbortProbability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.Proof.Corr.tableAbortProbability_le

/-- info: 'SphincsG.HW.Proof.abortProbability_le_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.Proof.abortProbability_le_table

/-- info: 'SphincsG.HW.Proof.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.Proof.correct

/-- info: 'SphincsG.HW.Proof.correct_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.Proof.correct_runtime

/-- info: 'SphincsG.HW.Proof.correctnessExperiment_eq_abortFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.HW.Proof.correctnessExperiment_eq_abortFree

/-- info: 'SphincsG.SW.Proof.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.correct

/-- info: 'SphincsG.SW.Proof.correct_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.correct_rom

/-- info: 'SphincsG.SW.Proof.correct_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.correct_fixed

/-- info: 'SphincsG.SW.Proof.correctnessExperiment_eq_abortFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.correctnessExperiment_eq_abortFree

/-- info: 'SphincsG.SW.Proof.interact_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.interact_abort

/-- info: 'SphincsG.SW.Proof.completeOn_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.completeOn_of_complete

/-! ## Every declaration of the development -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut modules : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m.getRoot == `SphincsG do continue
    modules := modules + 1
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless modules > 0 do throwError "no module of SphincsG in the environment"
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: \
      {bad.toList}"
