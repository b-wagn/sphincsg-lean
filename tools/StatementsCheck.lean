import SphincsG

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a
headline theorem (`HW/Statement.lean`, `SW/Statement.lean`, `ITSR/*/Bound.lean`) is not the one
written here. `#check` shows the statement with its parameters: `gp`, `core`, the instances the
scheme needs, and (software) the argument's oracle `aSpec` and argument system `arg`. Run by
`lake build` (library `Checks`, `lakefile.toml`).
-/

set_option pp.proofs false

/--
info: @SphincsG.HW.security : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.SkSeed] [inst_5 : SampleableType core.SkPrf]
  [inst_6 : SampleableType core.PkSeed] [inst_7 : SampleableType core.Y]
  [inst_8 : SampleableType (SLHDSA.Bytes gp.params.m)] (adv : (SphincsG.HW.romScheme core).UnforgeableAdversary)
  (q : SphincsG.HW.QueryBudget),
  adv.WithinBudget q →
    SphincsG.HW.WSHS.forgeAdvantage (SphincsG.runtime core) adv ≤
        (SphincsG.HW.prfMsg core).prfAdvantage (SphincsG.HW.prfReduction core adv) +
              ↑(q.sigUpd.choose 2) / ↑(Nat.card core.Opt) +
            SphincsG.ITSR.ITSRGRC.advantage (SphincsG.runtime core) (SphincsG.HW.itsrReduction core adv) +
          SphincsG.HW.ForsHt.advantage core (SphincsG.runtime core) (SphincsG.HW.forsHtReduction core adv) ∧
      OracleComp.IsQueryBoundP (SphincsG.HW.prfReduction core adv)
          (fun x =>
            (match x with
              | Sum.inr val => true
              | x => false) =
              true)
          q.sigUpd ∧
        (SphincsG.HW.itsrReduction core adv).QueryBound q.boot q.sigUpd ∧
          SphincsG.ITSR.ITSRGRC.HmsgQueryBound (SphincsG.HW.itsrReduction core adv) q.hmsg ∧
            SphincsG.ITSR.ITSRGRC.GrindQueryBound (SphincsG.HW.itsrReduction core adv) q.grind ∧
              (SphincsG.HW.forsHtReduction core adv).QueryBound (gp.params.B * (q.boot + 1) + q.sigUpd) q.sigUpd ∧
                ∀ (pk : SLHDSA.PublicKeyCore core),
                  ((SphincsG.HW.forsHtReduction core adv).main pk).IsQueryBoundP (SphincsG.IsThashQuery core) q.thash
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.HW.security

/--
info: @SphincsG.HW.securityRom : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.SkSeed] [inst_5 : SampleableType core.SkPrf]
  [inst_6 : SampleableType core.PkSeed] [inst_7 : SampleableType core.Y]
  [inst_8 : SampleableType (SLHDSA.Bytes gp.params.m)] (adv : (SphincsG.HW.romScheme core).UnforgeableAdversary)
  (q : SphincsG.HW.QueryBudget),
  adv.WithinBudget q →
    SphincsG.HW.WSHS.forgeAdvantage (SphincsG.runtime core) adv ≤
        (SphincsG.HW.prfMsg core).prfAdvantage (SphincsG.HW.prfReduction core adv) +
              ↑(q.sigUpd.choose 2) / ↑(Nat.card core.Opt) +
            SphincsG.HW.romTerm gp (Nat.card core.Y) (Nat.card core.W) q +
          SphincsG.HW.ForsHt.advantage core (SphincsG.runtime core) (SphincsG.HW.forsHtReduction core adv) ∧
      OracleComp.IsQueryBoundP (SphincsG.HW.prfReduction core adv)
          (fun x =>
            (match x with
              | Sum.inr val => true
              | x => false) =
              true)
          q.sigUpd ∧
        (SphincsG.HW.forsHtReduction core adv).QueryBound (gp.params.B * (q.boot + 1) + q.sigUpd) q.sigUpd ∧
          ∀ (pk : SLHDSA.PublicKeyCore core),
            ((SphincsG.HW.forsHtReduction core adv).main pk).IsQueryBoundP (SphincsG.IsThashQuery core) q.thash
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.HW.securityRom

/--
info: @SphincsG.HW.correctness : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.SkSeed] [inst_5 : SampleableType core.SkPrf]
  [inst_6 : SampleableType core.PkSeed] [inst_7 : SampleableType core.Y]
  [inst_8 : SampleableType (SLHDSA.Bytes gp.params.m)] (msgs : List (List SLHDSA.Byte)),
  1 -
        ((SphincsG.HW.prfMsg core).prfAdvantage (SphincsG.HW.prfCorrReduction core msgs) +
          SphincsG.HW.correctnessBound gp (Nat.card core.Opt) (Nat.card core.W) (Nat.card core.Y) msgs.length) ≤
      ((SphincsG.runtime core).evalDist ((SphincsG.HW.romScheme core).correctnessExperiment msgs)) {true} ∧
    OracleComp.IsQueryBoundP (SphincsG.HW.prfCorrReduction core msgs)
      (fun x =>
        (match x with
          | Sum.inr val => true
          | x => false) =
          true)
      msgs.length
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.HW.correctness

/--
info: @SphincsG.SW.security : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.SkSeed] [inst_5 : SampleableType core.SkPrf]
  [inst_6 : SampleableType core.PkSeed] [inst_7 : SampleableType core.Y]
  [inst_8 : SampleableType (SLHDSA.Bytes gp.params.m)] {κ : Type} [inst_9 : DecidableEq κ] (aSpec : OracleSpec κ)
  [inst_10 : (t : κ) → SampleableType (aSpec.Range t)] {Pf : Type} [inst_11 : Nonempty Pf]
  (arg : SphincsG.SW.NIArg (SphincsG.romSpec core) aSpec (SphincsG.SW.GrindStatement gp core) Pf)
  (f : SphincsG.SW.HashFns core) (adv : (SphincsG.SW.scheme core aSpec arg).UnforgeableAdversary)
  (q : SphincsG.SW.QueryBudgetSW),
  SphincsG.SW.WSSHS.UnforgeableAdversary.WithinBudgetSW arg adv q →
    SphincsG.SW.WSSHS.forgeAdvantage (SphincsG.SW.fixedArgRuntime core aSpec f) adv ≤
        arg.soundAdvantage (SphincsG.SW.grindLang core) (SphincsG.SW.fixedArgRuntime core aSpec f)
                  (SphincsG.SW.soundnessAdvSW core aSpec arg adv) +
                (SphincsG.HW.prfMsg core).prfAdvantage
                  (SphincsG.SW.prfReductionSW core aSpec arg adv (SphincsG.SW.fullCache core f)) +
              ↑(q.sig0.choose 2) / ↑(Nat.card core.Opt) +
            SphincsG.ITSR.ITSRGRCS.advantage (SphincsG.SW.fixedRuntime core f)
              (SphincsG.SW.itsrsReductionSW core aSpec arg adv) +
          SphincsG.HW.ForsHt.advantage core (SphincsG.SW.fixedRuntime core f)
            (SphincsG.SW.forsHtReductionSW core aSpec arg adv) ∧
      (SphincsG.SW.soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP (SphincsG.IsHmsgQuery core)
          (q.hmsg + q.sig1 * (gp.params.L + 1)) ∧
        (SphincsG.SW.soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP (SphincsG.IsGrindQuery core)
            (q.grind + q.sig1 * (gp.params.L + 1)) ∧
          (∀ (v : ℕ),
              (∀ (x : SphincsG.SW.GrindStatement gp core) (π : Pf), (arg.verify x π).IsQueryBoundP (fun x => True) v) →
                (SphincsG.SW.soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP SphincsG.SW.IsArgQuery
                  (q.arg + q.sig1 * v)) ∧
            OracleComp.IsQueryBoundP (SphincsG.SW.prfReductionSW core aSpec arg adv (SphincsG.SW.fullCache core f))
                (fun x =>
                  (match x with
                    | Sum.inr val => true
                    | x => false) =
                    true)
                q.sig0 ∧
              (SphincsG.SW.itsrsReductionSW core aSpec arg adv).QueryBound q.boot q.sig0 q.sig1 ∧
                SphincsG.ITSR.ITSRGRCS.HmsgQueryBound (SphincsG.SW.itsrsReductionSW core aSpec arg adv) q.hmsg ∧
                  SphincsG.ITSR.ITSRGRCS.GrindQueryBound (SphincsG.SW.itsrsReductionSW core aSpec arg adv) q.grind ∧
                    (SphincsG.SW.forsHtReductionSW core aSpec arg adv).QueryBound (gp.params.B * (q.boot + 1) + q.sig1)
                        q.sig1 ∧
                      ∀ (pk : SLHDSA.PublicKeyCore core),
                        ((SphincsG.SW.forsHtReductionSW core aSpec arg adv).main pk).IsQueryBoundP
                          (SphincsG.IsThashQuery core) q.thash
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.SW.security

/--
info: @SphincsG.SW.correctness : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.SkSeed] [inst_5 : SampleableType core.SkPrf]
  [inst_6 : SampleableType core.PkSeed] [inst_7 : SampleableType core.Y]
  [inst_8 : SampleableType (SLHDSA.Bytes gp.params.m)] {κ : Type} [inst_9 : DecidableEq κ] (aSpec : OracleSpec κ)
  [inst_10 : (t : κ) → SampleableType (aSpec.Range t)] {Pf : Type}
  (arg : SphincsG.SW.NIArg (SphincsG.romSpec core) aSpec (SphincsG.SW.GrindStatement gp core) Pf)
  (f : SphincsG.SW.HashFns core),
  arg.Complete (SphincsG.SW.grindLang core) (SphincsG.SW.fixedArgRuntime core aSpec f) →
    ∀ (msgs : List (List SLHDSA.Byte)),
      ((SphincsG.SW.fixedArgRuntime core aSpec f).evalDist
            ((SphincsG.SW.scheme core aSpec arg).correctnessExperiment msgs))
          {true} =
        ((SphincsG.SW.fixedRuntime core f).evalDist ((SphincsG.HW.romScheme core).correctnessExperiment msgs)) {true}
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.SW.correctness

/--
info: @SphincsG.ITSR.ITSRGRC.romBound : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.Y] [inst_5 : SampleableType (SLHDSA.Bytes gp.params.m)]
  (adv : SphincsG.ITSR.ITSRGRC.Adversary (SphincsG.ITSR.hmsgProblem core) gp.params.B gp.params.L) (q₁ q₂ qH qG : ℕ),
  adv.QueryBound q₁ q₂ →
    SphincsG.ITSR.ITSRGRC.HmsgQueryBound adv qH →
      SphincsG.ITSR.ITSRGRC.GrindQueryBound adv qG →
        SphincsG.ITSR.ITSRGRC.advantage (SphincsG.runtime core) adv ≤
          SphincsG.ITSR.itsrgrcBoundTight gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
            (Nat.card core.W)
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.ITSR.ITSRGRC.romBound

/--
info: @SphincsG.ITSR.ITSRGRCS.romBound : ∀ {gp : SphincsG.ValidatedParams} (core : SLHDSA.CorePrimitives gp.params.toParams)
  [inst : SphincsG.GrindSeed core] [inst_1 : DecidableEq core.PkSeed] [inst_2 : DecidableEq core.AdrsKey]
  [inst_3 : DecidableEq core.Y] [inst_4 : SampleableType core.Y] [inst_5 : SampleableType (SLHDSA.Bytes gp.params.m)]
  (adv : SphincsG.ITSR.ITSRGRCS.Adversary (SphincsG.ITSR.hmsgProblem core) gp.params.B gp.params.L)
  (q₁ q₂ q₃ qH qG : ℕ),
  adv.QueryBound q₁ q₂ q₃ →
    SphincsG.ITSR.ITSRGRCS.HmsgQueryBound adv qH →
      SphincsG.ITSR.ITSRGRCS.GrindQueryBound adv qG →
        SphincsG.ITSR.ITSRGRCS.advantage (SphincsG.runtime core) adv ≤
          SphincsG.ITSR.itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
            (Nat.card core.W)
-/
#guard_msgs (whitespace := lax) in
#check @SphincsG.ITSR.ITSRGRCS.romBound
