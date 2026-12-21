import SphincsG

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a
headline theorem (`Statements/`) or one of the main intermediate results depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound` (a `sorry` adds `sorryAx`). Run by `lake build`
(library `Checks`, `lakefile.toml`).
-/

/-- info: 'SphincsG.SW.security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.security

/-- info: 'SphincsG.SW.Proof.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.Proof.decomposition

/-- info: 'SphincsG.SW.itsrgrcsRomBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.SW.itsrgrcsRomBound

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

/-- info: 'SphincsG.security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.security

/-- info: 'SphincsG.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.correctness

/-- info: 'SphincsG.Proof.Corr.tableAbortProbability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.Proof.Corr.tableAbortProbability_le

/-- info: 'SphincsG.Proof.abortProbability_le_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.Proof.abortProbability_le_table

/-- info: 'SphincsG.Proof.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.Proof.correct

/-- info: 'SphincsG.Proof.correct_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.Proof.correct_runtime

/-- info: 'SphincsG.Proof.correctnessExperiment_eq_abortFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsG.Proof.correctnessExperiment_eq_abortFree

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
