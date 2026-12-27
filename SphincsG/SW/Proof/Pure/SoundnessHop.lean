import SphincsG.SW.Proof.Pure.Replay
import SphincsG.SW.Proof.Pure.Reductions.Soundness
import SphincsG.ITSR.ITSRGRC.Proof.Union.Kernel

/-!
# The soundness hop: real scheme → hybrid scheme

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The first hop of the software-assisted decomposition,

  `Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^forge_hyb(A)`,

where the hybrid scheme `schemeHybPure` locates the hit by local grinding (`locateFirst`) instead of
re-computing it at the submitted counter (`locateAt`). Both schemes are instances of
`schemeWithPure locate`.

## Proof

Both forgery games are *instrumented*: the second move additionally runs a dead grind
(`grindLang x`) whose result only sets a flag (the first accepted statement outside the
language, `SndStateQ`). The instrumented and the plain game have the same output distribution,
because a discarded computation is invisible under the lazy random oracle
(`evalDist_run'_dead_prefix`, lifted through the simulation by
`evalDist_simulateQ_run'_eq_of_step`).

The two instrumented games share every query of the dead grind, so they are *identical until
the flag is set*: when `grindLang x` accepts, the real `locateAt` and the hybrid `locateFirst`
return the same cached hit (`grindLang_true_locate`), and the rest of the second move is the
same program. The kernel lemmas of `SphincsG.ITSR.ITSRGRC.Proof.Union.Kernel` with the identity kernel
give, for the forge bit `P` of the real instrumented game,
`Pr[P] ≤ Pr[P ∧ ¬flag]_hyb + Pr[flag]_real`.

Finally the flag probability is at most the soundness advantage of `S` (`soundnessAdvPure`): `S`
runs the same instrumented real game (without the predicted-pair list) and outputs the recorded
statement; at the end of its run the statement is still outside the language, by replay
(`grindLang_replay`), and its proof is still accepted since the verifier is pure.
-/

open OracleComp OracleSpec SLHDSA ENNReal MeasureTheory SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR SphincsG.ITSR.ITSRGRC.Proof.Union

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-! ### The scheme with a parametric hit locator -/

/-- A hit locator: given the accepted statement, locate the hit (or `none`). -/
abbrev Locator (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core] :=
  GrindStatement gp core → OracleComp (romSpec core) (Option (Hit gp core))

/-- The software-assisted scheme whose second move locates the hit with `locate`. -/
def schemeWithPure (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (locate : Locator gp core) :
    WSSHS (OracleComp (romSpec core)) (List Byte) (PublicKeyCore core) (SecretKeyCore core)
      (SignatureCore gp.params.toParams core) (HwStateSW gp core) (HwState gp core)
      (SwState gp core) (Session gp core) core.W (ℕ × Pf) (Msg₃ gp core) where
  keygen := keygen core
  hwBoot := hwBoot core
  swBoot := swBoot core
  hwSign₀ := hwSign₀ core
  swSign₀ := swSign₀Pure core arg
  hwSign₁ := hwSign₁WithPure core locate arg
  swSign₁ := swSign₁ core
  verify := verify core

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.toParams.m)] [SampleableType core.Y] in
/-- The real scheme locates the hit at the submitted counter. -/
theorem schemePure_eq_schemeWithPure (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    schemePure core arg = schemeWithPure core arg (locateAt core) := rfl

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType (Bytes gp.params.toParams.m)] [SampleableType core.Y] in
/-- The hybrid scheme locates the first hit by grinding. -/
theorem schemeHybPure_eq_schemeWithPure
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    schemeHybPure core arg = schemeWithPure core arg (locateFirst core) := rfl

/-! ### The instrumented hardware oracles -/

/-- The state of the instrumented oracles: the real oracle state (hardware state and predicted
pairs) and the first recorded soundness break. -/
abbrev SndStateQ (gp : ValidatedParams) (core : CorePrimitives gp.params.toParams) [GrindSeed core]
    (Pf : Type) :=
  WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) ×
    Option (GrindStatement gp core × Pf)

/-- The hardware oracles of `schemeWithPure locate`, instrumented with the dead grind and the flag
(`sndImplPure` with the predicted pairs kept). -/
def instrImpl (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core) :
    QueryImpl (hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (SndStateQ gp core Pf) (OracleComp (romSpec core)))
  | .inl () => do
      let (bm, hst') ← StateT.lift (hwBoot core sk)
      modify fun s => ((hst', s.1.2), s.2)
      return (bm, hst')
  | .inr (.inl msg) => do
      let ((hst, _), _) ← get
      let r ← StateT.lift (hwSign₀ core sk hst msg)
      match r with
      | none => return none
      | some (W, hst') =>
          modify fun s => ((hst', s.1.2), s.2)
          return some (W, hst')
  | .inr (.inr p₂) => do
      let (ctr, π) := p₂
      let ((hst, _), _) ← get
      match hst.pending with
      | none => return none
      | some (msg, W) =>
          let pk := SecretKeyCore.pk core sk
          let x : GrindStatement gp core := ⟨W, msg, pk, insts hst.prep, ctr⟩
          if ctr < gp.params.L then
            if arg.verify x π then
              let inLang ← StateT.lift (grindLang core x)
              if inLang then pure ()
              else modify fun s => (s.1, s.2 <|> some (x, π))
            else pure ()
          else pure ()
          let r ← StateT.lift (hwSign₁WithPure core locate arg sk hst p₂)
          match r with
          | none => return none
          | some (p₃, pred, hst') =>
              modify fun s => ((hst', s.1.2 ++ [pred]), s.2)
              return some (p₃, hst')

/-- The plain hardware handler of `schemeWithPure locate`, with ambient queries passed through. -/
abbrev plainHandler (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core)
        (HwStateSW gp core)) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + WSSHS.hwOracles (schemeWithPure core arg locate) sk

/-- The instrumented handler with ambient queries passed through. -/
abbrev instrHandler (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (SndStateQ gp core Pf) (OracleComp (romSpec core))) :=
  (romSpec core).passthrough + instrImpl core locate arg sk

/-! ### Removing the dead grind -/

section steps

variable (locate : Locator gp core)
  (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
  {β : Type}
  (hst : HwStateSW gp core) (Q : List (List Byte × SignatureCore gp.params.toParams core))
  (w : Option (GrindStatement gp core × Pf))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- Ambient queries. -/
theorem instr_amb_run (t : (romSpec core).Domain)
    (cont : (romSpec core).Range t →
      WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) →
      OracleComp (romSpec core) β) :
    ((instrHandler core locate arg sk (.inl t)).run ((hst, Q), w) >>= fun p => cont p.1 p.2.1) =
      ((plainHandler core locate arg sk (.inl t)).run (hst, Q) >>= fun p => cont p.1 p.2) := by
  simp [QueryImpl.passthrough_add]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `Boot`. -/
theorem instr_boot_run
    (cont : HwState gp core × HwStateSW gp core →
      WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) →
      OracleComp (romSpec core) β) :
    ((instrHandler core locate arg sk (.inr (.inl ()))).run ((hst, Q), w) >>=
        fun p => cont p.1 p.2.1) =
      ((plainHandler core locate arg sk (.inr (.inl ()))).run (hst, Q) >>= fun p => cont p.1 p.2) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, WSSHS.hwOracles,
    schemeWithPure, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
    liftM_run_StateT', liftM_self, bind_assoc, pure_bind]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `Sig₀`. -/
theorem instr_sig0_run (msg : List Byte)
    (cont : Option (core.W × HwStateSW gp core) →
      WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) →
      OracleComp (romSpec core) β) :
    ((instrHandler core locate arg sk (.inr (.inr (.inl msg)))).run ((hst, Q), w) >>=
        fun p => cont p.1 p.2.1) =
      ((plainHandler core locate arg sk (.inr (.inr (.inl msg)))).run (hst, Q) >>=
        fun p => cont p.1 p.2) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, WSSHS.hwOracles,
    schemeWithPure, StateT.run_bind, StateT.run_get, StateT.run_lift,
    liftM_run_StateT', liftM_self, bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨W, hst'⟩ <;> simp

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `Sig₁` when a gate fails (no session, counter too large, or proof rejected): no dead grind. -/
theorem instr_sig1_run_gate (ctr : ℕ) (π : Pf)
    (hgate : ∀ msg W, hst.pending = some (msg, W) → ctr < gp.params.L →
      arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = false)
    (cont : Option (Msg₃ gp core × HwStateSW gp core) →
      WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) →
      OracleComp (romSpec core) β) :
    ((instrHandler core locate arg sk (.inr (.inr (.inr (ctr, π))))).run ((hst, Q), w) >>=
        fun p => cont p.1 p.2.1) =
      ((plainHandler core locate arg sk (.inr (.inr (.inr (ctr, π))))).run (hst, Q) >>=
        fun p => cont p.1 p.2) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, WSSHS.hwOracles,
    schemeWithPure, StateT.run_bind, StateT.run_get, liftM_run_StateT', liftM_self, bind_assoc,
    pure_bind]
  rcases hp : hst.pending with _ | ⟨msg, W⟩
  · simp only [hwSign₁WithPure, hp, StateT.run_pure, pure_bind]
  · by_cases hL : ctr < gp.params.L
    · have hV := hgate msg W hp hL
      simp only [hwSign₁WithPure, hp, hL, hV, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_lift, StateT.run_pure, pure_bind]
    · simp only [hwSign₁WithPure, hp, hL, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_pure, pure_bind]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- `Sig₁` after the gates: the dead grind followed by the plain second move. -/
theorem instr_sig1_run (ctr : ℕ) (π : Pf) (msg : List Byte) (W : core.W)
    (hp : hst.pending = some (msg, W)) (hL : ctr < gp.params.L)
    (hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true)
    (cont : Option (Msg₃ gp core × HwStateSW gp core) →
      WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) →
      OracleComp (romSpec core) β) :
    ((instrHandler core locate arg sk (.inr (.inr (.inr (ctr, π))))).run ((hst, Q), w) >>=
        fun p => cont p.1 p.2.1) =
      (grindLang core ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ >>= fun _ =>
        (plainHandler core locate arg sk (.inr (.inr (.inr (ctr, π))))).run (hst, Q) >>=
          fun p => cont p.1 p.2) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, WSSHS.hwOracles,
    schemeWithPure, StateT.run_bind, StateT.run_get, StateT.run_lift, liftM_run_StateT', liftM_self,
    bind_assoc, pure_bind, hp, hL, hV, ite_true]
  refine bind_congr fun b => ?_
  rcases b with _ | _ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
      StateT.run_lift, bind_assoc, pure_bind] <;>
    refine bind_congr fun r => ?_ <;>
    rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp

end steps

/-- **Each instrumented step is the plain step** in distribution, after forgetting the flag. -/
theorem instr_step (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    {β : Type} [MeasurableSpace β]
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : SndStateQ gp core Pf)
    (cont : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range t →
      WSSHS.HwOracleState (List Byte) (SignatureCore gp.params.toParams core) (HwStateSW gp core) →
      OracleComp (romSpec core) β) (c : (hashSpec core).QueryCache) :
    𝒟[(simulateQ (Hrom core)
        ((instrHandler core locate arg sk t).run s >>= fun p => cont p.1 p.2.1)).run' c] =
      𝒟[(simulateQ (Hrom core)
        ((plainHandler core locate arg sk t).run s.1 >>= fun p => cont p.1 p.2)).run' c] := by
  obtain ⟨⟨hst, Q⟩, w⟩ := s
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · rw [instr_amb_run]
  · rw [instr_boot_run]
  · rw [instr_sig0_run]
  · rcases hp : hst.pending with _ | ⟨msg, W⟩
    · rw [instr_sig1_run_gate core locate arg sk hst Q w ctr π
        (fun _ _ h => by rw [hp] at h; exact absurd h (by simp))]
    · by_cases hL : ctr < gp.params.L
      · by_cases hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true
        · rw [instr_sig1_run core locate arg sk hst Q w ctr π msg W hp hL hV cont]
          exact evalDist_run'_dead_prefix _ _ c
        · rw [instr_sig1_run_gate core locate arg sk hst Q w ctr π
            (fun m W' h _ => by
              rw [hp] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              simpa using hV)]
      · rw [instr_sig1_run_gate core locate arg sk hst Q w ctr π (fun _ _ _ h => absurd h hL)]

/-- The forgery experiment of `schemeWithPure locate` with the hardware oracles instrumented; its
output distribution is that of the plain forgery experiment. -/
noncomputable def instrForge (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) : OracleComp (romSpec core) Bool := do
  let (pk, sk) ← keygen core
  let (bm, hst₀) ← hwBoot core sk
  let ((msg, σ), ((_, Q), _)) ←
    (simulateQ (instrHandler core locate arg sk) (adv.main pk bm hst₀)).run ((hst₀, []), none)
  let verified ← verify core pk msg σ
  return !decide ((msg, σ) ∈ Q) && verified

/-- **The dead grind is invisible**: the instrumented forgery experiment has the forgery
advantage of `schemeWithPure locate` as its success probability. -/
theorem instrForge_eq (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    𝒟[(simulateQ (Hrom core) (instrForge core locate arg adv)).run' c] =
      𝒟[(simulateQ (Hrom core) (WSSHS.forgeExperiment (scheme := schemeWithPure core arg locate)
        ⟨adv.main⟩)).run' c] := by
  unfold instrForge WSSHS.forgeExperiment WSSHS.runWithHwOracles
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine evalDist_bind_congr _ _ _ fun pc => ?_
  obtain ⟨⟨pk, sk⟩, c₁⟩ := pc
  refine evalDist_bind_congr _ _ _ fun bc => ?_
  obtain ⟨⟨bm, hst₀⟩, c₂⟩ := bc
  dsimp only
  have h := evalDist_simulateQ_run'_eq_of_step (instrHandler core locate arg sk)
    (plainHandler core locate arg sk) Prod.fst (β := Bool)
    (fun t s cont c => instr_step core locate arg sk t s cont c) (adv.main pk bm hst₀)
    ((hst₀, []), none)
    (fun out s => do
      let verified ← verify core pk out.1 out.2
      return !decide ((out.1, out.2) ∈ s.2) && verified) c₂
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind] at h
  convert h using 12
  · rfl
  · exact decide_eq_decide.2 Iff.rfl

/-! ### The instrumented handlers under the random oracle -/

/-- The instrumented handler composed with the random-oracle handler. -/
noncomputable abbrev KI (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core) :
    QueryImpl (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf))
      (StateT (SndStateQ gp core Pf × (hashSpec core).QueryCache) ProbComp) :=
  QueryImpl.flattenStateT (composeStateT (instrHandler core locate arg sk) (Hrom core))

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem KI_run (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : SndStateQ gp core Pf)
    (c : (hashSpec core).QueryCache) :
    (KI core locate arg sk t).run (s, c) =
      (fun p : (_ × SndStateQ gp core Pf) × (hashSpec core).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ (Hrom core) ((instrHandler core locate arg sk t).run s)).run c := rfl

/-- The flag is set. -/
def Bad (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) : Prop := d.1.2.isSome = true

instance (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) : Decidable (Bad core d) :=
  inferInstanceAs (Decidable (_ = true))

/-- The bookkeeping of the second move after the hit location. -/
def sig1Post (r : Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
      HwStateSW gp core)) (s : SndStateQ gp core Pf) :
    Option (Msg₃ gp core × HwStateSW gp core) × SndStateQ gp core Pf :=
  match r with
  | none => (none, s)
  | some (p₃, pred, hst') => (some (p₃, hst'), ((hst', s.1.2 ++ [pred]), s.2))

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
@[simp] theorem sig1Post_flag (r : Option (Msg₃ gp core × (List Byte × SignatureCore gp.params.toParams core) ×
      HwStateSW gp core)) (s : SndStateQ gp core Pf) : (sig1Post core r s).2.2 = s.2 := by
  rcases r with _ | ⟨p₃, pred, hst'⟩ <;> rfl

section rom

variable (locate : Locator gp core)
  (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
  (hst : HwStateSW gp core) (Q : List (List Byte × SignatureCore gp.params.toParams core))
  (w : Option (GrindStatement gp core × Pf)) (ctr : ℕ) (π : Pf) (c : (hashSpec core).QueryCache)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The instrumented second move under the random oracle when a gate fails: nothing happens. -/
theorem instr_sig1_rom_gate
    (hgate : ∀ msg W, hst.pending = some (msg, W) → ctr < gp.params.L →
      arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = false) :
    (simulateQ (Hrom core)
      ((instrHandler core locate arg sk (.inr (.inr (.inr (ctr, π))))).run ((hst, Q), w))).run c =
      pure ((none, ((hst, Q), w)), c) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, StateT.run_bind,
    StateT.run_get, pure_bind]
  rcases hp : hst.pending with _ | ⟨msg, W⟩
  · simp
  · by_cases hL : ctr < gp.params.L
    · have hV := hgate msg W hp hL
      simp [hwSign₁WithPure, hp, hL, hV]
    · simp [hwSign₁WithPure, hp, hL]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The instrumented second move under the random oracle after the gates: the dead grind, then
the hit location, then the bookkeeping. -/
theorem instr_sig1_rom (msg : List Byte) (W : core.W)
    (hp : hst.pending = some (msg, W)) (hL : ctr < gp.params.L)
    (hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true) :
    (simulateQ (Hrom core)
      ((instrHandler core locate arg sk (.inr (.inr (.inr (ctr, π))))).run ((hst, Q), w))).run c =
      ((simulateQ (Hrom core)
          (grindLang core ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩)).run c >>=
        fun bc =>
          (simulateQ (Hrom core) (hwSign₁WithPure core locate arg sk hst (ctr, π))).run bc.2 >>=
            fun rc => pure (sig1Post core rc.1 ((hst, Q),
              if bc.1 then w else w <|> some (⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩, π)),
              rc.2)) := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, StateT.run_bind,
    StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, hp, hL, hV, ite_true, simulateQ_bind]
  refine bind_congr fun bc => ?_
  rcases bc with ⟨b, c₁⟩
  rcases b with _ | _ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_lift,
      bind_assoc, pure_bind, simulateQ_bind] <;>
    refine bind_congr fun rc => ?_ <;>
    rcases rc with ⟨r, c₂⟩ <;>
    rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [sig1Post]

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- After the dead grind accepted the statement, both locators give the same second move. -/
theorem hwSign₁WithPure_eq_of_true (msg : List Byte) (W : core.W)
    (hp : hst.pending = some (msg, W)) (hL : ctr < gp.params.L)
    (hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true)
    {z : Bool × (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core)
      (grindLang core ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩)).run c))
    (ht : z.1 = true) :
    (simulateQ (Hrom core) (hwSign₁WithPure core (locateAt core) arg sk hst (ctr, π))).run z.2 =
      (simulateQ (Hrom core) (hwSign₁WithPure core (locateFirst core) arg sk hst (ctr, π))).run z.2 := by
  obtain ⟨h, hh⟩ := grindLang_true_locate hz ht
  obtain ⟨hA, hF⟩ := hh le_rfl
  simp only [hwSign₁WithPure, hp, hL, hV, ite_true, simulateQ_bind, StateT.run_bind, hA, hF]

end rom

/-! ### The flag is absorbing -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Once set, the flag stays set. -/
theorem KI_bad_mono (locate : Locator gp core)
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) (hd : Bad core d) :
    ∀ z ∈ support ((KI core locate arg sk t).run d), Bad core z.2 := by
  obtain ⟨⟨⟨hst, Q⟩, w⟩, c⟩ := d
  intro z hz
  rw [KI_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure] at hy
    obtain ⟨⟨u, c₁⟩, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    simp only [mem_support_pure_iff] at hy
    subst hy
    exact hd
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, StateT.run_bind,
      StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
      simulateQ_pure] at hy
    obtain ⟨⟨⟨bm, hst'⟩, c₁⟩, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    simp only [mem_support_pure_iff] at hy
    subst hy
    exact hd
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, StateT.run_bind,
      StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind] at hy
    obtain ⟨⟨r, c₁⟩, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    rcases r with _ | ⟨W, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
        mem_support_pure_iff] at hy <;> subst hy <;> exact hd
  · rcases hp : hst.pending with _ | ⟨msg, W⟩
    · rw [instr_sig1_rom_gate core locate arg sk hst Q w ctr π c
        (fun _ _ h => by rw [hp] at h; exact absurd h (by simp))] at hy
      simp only [mem_support_pure_iff] at hy
      subst hy
      exact hd
    · by_cases hL : ctr < gp.params.L
      · by_cases hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true
        · rw [instr_sig1_rom core locate arg sk hst Q w ctr π c msg W hp hL hV] at hy
          obtain ⟨bc, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
          obtain ⟨rc, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
          simp only [mem_support_pure_iff] at hy
          subst hy
          simp only [Bad, sig1Post_flag]
          simp only [Bad] at hd
          rcases w with _ | xπ
          · simp at hd
          · split_ifs <;> simp
        · rw [instr_sig1_rom_gate core locate arg sk hst Q w ctr π c
            (fun m W' h _ => by
              rw [hp] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              simpa using hV)] at hy
          simp only [mem_support_pure_iff] at hy
          subst hy
          exact hd
      · rw [instr_sig1_rom_gate core locate arg sk hst Q w ctr π c (fun _ _ _ h => absurd h hL)] at hy
        simp only [mem_support_pure_iff] at hy
        subst hy
        exact hd

/-! ### Identical until bad -/

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- Outside the second move, the two instrumented handlers are the same program. -/
theorem KI_eq_of_not_sig1 (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (ht : ∀ p₂, t ≠ .inr (.inr (.inr p₂))) (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) :
    (KI core (locateAt core) arg sk t).run d = (KI core (locateFirst core) arg sk t).run d := by
  rcases t with t | ⟨⟩ | msg | p₂
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (ht p₂)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **The step of identical-until-bad**: on an unflagged state, every unflagged outcome is
equally likely under both instrumented handlers. -/
theorem KI_step_untilBad (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) (hd : ¬ Bad core d)
    (p : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Range t ×
      (SndStateQ gp core Pf × (hashSpec core).QueryCache)) (hp : ¬ Bad core p.2) :
    Pr{let x ← (KI core (locateAt core) arg sk t).run d}[x = p] =
      Pr{let x ← (KI core (locateFirst core) arg sk t).run d}[x = p] := by
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · rfl
  · rfl
  · rfl
  obtain ⟨⟨⟨hst, Q⟩, w⟩, c⟩ := d
  have hw : w = none := by
    simp only [Bad] at hd
    rcases w with _ | _
    · rfl
    · simp at hd
  subst hw
  rw [KI_run, KI_run]
  rcases hpd : hst.pending with _ | ⟨msg, W⟩
  · rw [instr_sig1_rom_gate core _ arg sk hst Q none ctr π c
      (fun _ _ h => by rw [hpd] at h; exact absurd h (by simp)),
      instr_sig1_rom_gate core _ arg sk hst Q none ctr π c
      (fun _ _ h => by rw [hpd] at h; exact absurd h (by simp))]
  · by_cases hL : ctr < gp.params.L
    · by_cases hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true
      · rw [instr_sig1_rom core _ arg sk hst Q none ctr π c msg W hpd hL hV,
          instr_sig1_rom core _ arg sk hst Q none ctr π c msg W hpd hL hV]
        rw [prEvent_map, prEvent_map, OracleComp.prEvent_bind_eq_tsum,
          OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun bc => ?_
        by_cases hbc : bc ∈ support ((simulateQ (Hrom core)
            (grindLang core ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩)).run c)
        · rcases hb : bc.1 with _ | _
          · -- the flag is set: this outcome is flagged, hence excluded
            have hz : ∀ (locate : Locator gp core) (w' : Option (GrindStatement gp core × Pf)),
                w'.isSome = true →
                Pr{let x ← ((simulateQ (Hrom core) (hwSign₁WithPure core locate arg sk hst (ctr, π))).run bc.2 >>=
                  fun rc => pure (sig1Post core rc.1 ((hst, Q), w'), rc.2))}[(x.1.1, (x.1.2, x.2)) = p] = 0 := by
              intro locate w' hw'
              refine (prEvent_eq_zero_iff _ _).2 fun y hy hyp => ?_
              obtain ⟨rc, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
              simp only [mem_support_pure_iff] at hy
              subst hy
              apply hp
              rw [← hyp]
              simpa [Bad] using hw'
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            exact (hz (locateAt core) _ (by simp)).trans (hz (locateFirst core) _ (by simp)).symm
          · rw [hwSign₁WithPure_eq_of_true core arg sk hst ctr π c msg W hpd hL hV hbc hb]
        · rw [prEvent_eq_zero_of_not_mem_support _ hbc, zero_mul, zero_mul]
      · rw [instr_sig1_rom_gate core _ arg sk hst Q none ctr π c
            (fun m W' h _ => by
              rw [hpd] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              simpa using hV),
          instr_sig1_rom_gate core _ arg sk hst Q none ctr π c
            (fun m W' h _ => by
              rw [hpd] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              simpa using hV)]
    · rw [instr_sig1_rom_gate core _ arg sk hst Q none ctr π c (fun _ _ _ h => absurd h hL),
        instr_sig1_rom_gate core _ arg sk hst Q none ctr π c (fun _ _ _ h => absurd h hL)]

/-- A generic consequence of identical-until-bad: a boolean statistic of the first game is at
most the same statistic of the second game plus the probability of bad in the first. -/
theorem probOutput_true_bind_le_untilBad {α σ : Type} (X₁ X₂ : ProbComp (α × σ))
    (bad : σ → Prop) [DecidablePred bad] (f : α × σ → ProbComp Prop)
    (h : ∀ p, ¬ bad p.2 → Pr{let x ← X₁}[x = p] = Pr{let x ← X₂}[x = p]) :
    prEvent (X₁ >>= f) ≤ prEvent (X₂ >>= f) + Pr{let p ← X₁}[bad p.2] := by
  rw [OracleComp.prEvent_bind_eq_tsum_prEvent, OracleComp.prEvent_bind_eq_tsum_prEvent,
    OracleComp.prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun p => ?_
  by_cases hb : bad p.2
  · simp only [hb, ite_true]
    calc Pr{let x ← X₁}[x = p] * prEvent (f p) ≤ Pr{let x ← X₁}[x = p] :=
          mul_le_of_le_one_right' (prEvent_le_one _)
      _ ≤ Pr{let x ← X₂}[x = p] * prEvent (f p) + Pr{let x ← X₁}[x = p] := le_add_self
  · simp only [hb, ite_false, add_zero, h p hb, le_refl]

/-- **Identical until bad, for the instrumented forgery games** at fixed keys, boot and cache:
the real statistic is at most the hybrid statistic plus the flag probability. -/
theorem instr_inner_le (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (bm : HwState gp core) (hst₀ : HwStateSW gp core)
    (c : (hashSpec core).QueryCache)
    (tail : (List Byte × SignatureCore gp.params.toParams core) ×
      (SndStateQ gp core Pf × (hashSpec core).QueryCache) → ProbComp Prop) :
    prEvent ((simulateQ (KI core (locateAt core) arg sk) (adv.main pk bm hst₀)).run
        (((hst₀, []), none), c) >>= tail) ≤
      prEvent ((simulateQ (KI core (locateFirst core) arg sk) (adv.main pk bm hst₀)).run
        (((hst₀, []), none), c) >>= tail) +
      Pr{let p ← ((simulateQ (KI core (locateAt core) arg sk) (adv.main pk bm hst₀)).run
        (((hst₀, []), none), c))}[Bad core p.2] := by
  refine probOutput_true_bind_le_untilBad _ _ (Bad core) tail fun p hp => ?_
  have h := probOutput_simulateQ_kernel_untilBad (KI core (locateAt core) arg sk)
    (KI core (locateFirst core) arg sk) (fun d => pure d) (fun _ => True) (Bad core) (Bad core)
    (fun d s hs => by rw [mem_support_pure_iff] at hs; subst hs; exact Iff.rfl)
    (KI_bad_mono core (locateAt core) arg sk) (KI_bad_mono core (locateFirst core) arg sk)
    (fun t d _ hd p hp => by
      rw [pure_bind, thenRes_pure]
      simp only [Prod.mk.eta, id_map']
      exact KI_step_untilBad core arg sk t d hd p hp)
    (fun _ _ _ _ _ _ _ => trivial) (adv.main pk bm hst₀) (((hst₀, []), none), c) trivial
    (by simp [Bad]) p hp
  rw [pure_bind, thenRes_pure] at h
  simpa only [Prod.mk.eta, id_map'] using h

/-! ### The recorded break stays a break -/

/-- The certain event of a trivial computation. -/
theorem prEvent_pure_True : prEvent (pure True : ProbComp Prop) = 1 := by
  simp

/-- **The replay invariant** of the real instrumented run: the recorded statement has an accepted
proof and its grind replays to a rejection from every cache extending the current one. -/
def KInv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) : Prop :=
  ∀ x π, d.1.2 = some (x, π) → arg.verify x π = true ∧
    ∀ c', d.2 ≤ c' → (simulateQ (Hrom core) (grindLang core x)).run c' = pure (false, c')

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
theorem KInv.mono (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    {s : SndStateQ gp core Pf} {c c' : (hashSpec core).QueryCache} (h : KInv core arg (s, c))
    (hc : c ≤ c') : KInv core arg (s, c') := fun x π hx =>
  ⟨(h x π hx).1, fun c'' hc'' => (h x π hx).2 c'' (hc.trans hc'')⟩

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- The replay invariant is preserved by every step of the real instrumented handler. -/
theorem KI_preservesInv (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain)
    (d : SndStateQ gp core Pf × (hashSpec core).QueryCache) (hd : KInv core arg d) :
    ∀ z ∈ support ((KI core (locateAt core) arg sk t).run d), KInv core arg z.2 := by
  obtain ⟨⟨⟨hst, Q⟩, w⟩, c⟩ := d
  intro z hz
  rw [KI_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hle : c ≤ y.2 := cache_le_of_mem core hy
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply, liftM_run_StateT', simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure] at hy
    obtain ⟨⟨u, c₁⟩, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    simp only [mem_support_pure_iff] at hy
    subst hy
    exact KInv.mono core arg hd hle
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, StateT.run_bind,
      StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
      simulateQ_pure] at hy
    obtain ⟨⟨⟨bm, hst'⟩, c₁⟩, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    simp only [mem_support_pure_iff] at hy
    subst hy
    exact KInv.mono core arg hd hle
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, StateT.run_bind,
      StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind] at hy
    obtain ⟨⟨r, c₁⟩, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    rcases r with _ | ⟨W, hst'⟩ <;>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
        mem_support_pure_iff] at hy <;> subst hy <;> exact KInv.mono core arg hd hle
  · rcases hp : hst.pending with _ | ⟨msg, W⟩
    · rw [instr_sig1_rom_gate core _ arg sk hst Q w ctr π c
        (fun _ _ h => by rw [hp] at h; exact absurd h (by simp))] at hy
      simp only [mem_support_pure_iff] at hy
      subst hy
      exact hd
    · by_cases hL : ctr < gp.params.L
      · by_cases hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true
        · rw [instr_sig1_rom core _ arg sk hst Q w ctr π c msg W hp hL hV] at hy
          obtain ⟨bc, hbc, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
          obtain ⟨rc, hrc, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
          simp only [mem_support_pure_iff] at hy
          subst hy
          have h₁ : c ≤ bc.2 := cache_le_of_mem core hbc
          have h₂ : bc.2 ≤ rc.2 := cache_le_of_mem core hrc
          intro x π' hx
          simp only [sig1Post_flag] at hx
          rcases hb : bc.1 with _ | _
          · rw [hb] at hx
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rcases w with _ | xπ
            · change some _ = some (x, π') at hx
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
              refine ⟨hV, fun c'' hc'' => ?_⟩
              have := grindLang_replay hbc (h₂.trans hc'')
              rwa [hb] at this
            · change some xπ = some (x, π') at hx
              exact (KInv.mono core arg hd (h₁.trans h₂)) x π' hx
          · rw [hb] at hx
            simp only [↓reduceIte] at hx
            exact (KInv.mono core arg hd (h₁.trans h₂)) x π' hx
        · rw [instr_sig1_rom_gate core _ arg sk hst Q w ctr π c
            (fun m W' h _ => by
              rw [hp] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              simpa using hV)] at hy
          simp only [mem_support_pure_iff] at hy
          subst hy
          exact hd
      · rw [instr_sig1_rom_gate core _ arg sk hst Q w ctr π c (fun _ _ _ h => absurd h hL)] at hy
        simp only [mem_support_pure_iff] at hy
        subst hy
        exact hd

/-! ### The soundness adversary's inner run -/

/-- Forget the predicted pairs: the instrumented state projects onto the soundness adversary's
state. -/
def projS (s : SndStateQ gp core Pf) : SndStatePure gp core Pf := (s.1.1, s.2)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The real instrumented handler projects onto `sndImplPure`, per query. -/
theorem instr_proj_step (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (sk : SecretKeyCore core)
    (t : (romSpec core + hwSpecSW (gp := gp) core (Pf := Pf)).Domain) (s : SndStateQ gp core Pf) :
    Prod.map id (projS core) <$> (instrHandler core (locateAt core) arg sk t).run s =
      (((romSpec core).passthrough + sndImplPure core arg sk) t).run (projS core s) := by
  obtain ⟨⟨hst, Q⟩, w⟩ := s
  rcases t with t | ⟨⟩ | msg | ⟨ctr, π⟩
  · simp [QueryImpl.passthrough_add, projS]
  · simp [QueryImpl.passthrough_add, instrImpl, sndImplPure, StateT.run_bind, StateT.run_lift,
      StateT.run_modify, projS]
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, sndImplPure,
      StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind, map_bind, projS]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨W, hst'⟩ <;> simp [projS]
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, instrImpl, sndImplPure, hwSign₁Pure,
      StateT.run_bind, StateT.run_get, pure_bind, projS]
    rcases hp : hst.pending with _ | ⟨msg, W⟩
    · dsimp only
      simp [projS]
    · by_cases hL : ctr < gp.params.L
      · by_cases hV : arg.verify ⟨W, msg, SecretKeyCore.pk core sk, insts hst.prep, ctr⟩ π = true
        · simp only [hL, hV, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
            map_bind]
          refine bind_congr fun b => ?_
          rcases b with _ | _ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_modify, bind_assoc, pure_bind, map_bind] <;>
            refine bind_congr fun r => ?_ <;>
            rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [projS]
        · simp only [hL, hV, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_lift, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun r => ?_
          rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [projS]
      · simp only [hL, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        refine bind_congr fun r => ?_
        rcases r with _ | ⟨p₃, pred, hst'⟩ <;> simp [projS]

/-- **The flag probability is at most the success probability of the soundness check** on the
same inner run: whenever the flag is set, the recorded statement is rejected by the language and
its proof is accepted. -/
theorem flag_le_sound_inner [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (pk : PublicKeyCore core)
    (sk : SecretKeyCore core) (bm : HwState gp core) (hst₀ : HwStateSW gp core)
    (c : (hashSpec core).QueryCache) (fb : GrindStatement gp core × Pf) :
    Pr{let p ← ((simulateQ (KI core (locateAt core) arg sk) (adv.main pk bm hst₀)).run
        (((hst₀, []), none), c))}[Bad core p.2] ≤
      Pr{let x ← ((simulateQ (Hrom core)
        ((simulateQ ((romSpec core).passthrough + sndImplPure core arg sk) (adv.main pk bm hst₀)).run
            (hst₀, none) >>= fun z =>
          (grindLang core (z.2.2.getD fb).1 >>= fun inLang =>
            pure (arg.verify (z.2.2.getD fb).1 (z.2.2.getD fb).2 && !inLang)))).run' c)}[x = true] := by
  -- the soundness adversary's run is the projection of the instrumented run
  have hproj : (simulateQ ((romSpec core).passthrough + sndImplPure core arg sk)
      (adv.main pk bm hst₀)).run (hst₀, none) =
      Prod.map id (projS core) <$>
        (simulateQ (instrHandler core (locateAt core) arg sk) (adv.main pk bm hst₀)).run
          ((hst₀, []), none) :=
    (map_run_simulateQ_eq_of_query_map_eq _ _ (projS core) (instr_proj_step core arg sk)
      (adv.main pk bm hst₀) ((hst₀, []), none)).symm
  rw [hproj, bind_map_left]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, simulateQ_run_simulateQ,
    run_run_eq_map_flattenStateT, bind_map_left]
  rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_bind_eq_tsum_prEvent]
  refine tsum_le_tsum fun p => ?_
  by_cases hmem : p ∈ support ((simulateQ (KI core (locateAt core) arg sk) (adv.main pk bm hst₀)).run
      (((hst₀, []), none), c))
  · by_cases hb : Bad core p.2
    · simp only [hb, ite_true]
      refine le_of_eq ?_
      -- the recorded break is still a break
      have hinv : KInv core arg p.2 :=
        bad_of_mem_support_simulateQ (KI core (locateAt core) arg sk) (KInv core arg)
          (KI_preservesInv core arg sk) (adv.main pk bm hst₀) (((hst₀, []), none), c)
          (fun x π h => by simp at h) p hmem
      obtain ⟨out, ⟨⟨hst, Q⟩, w⟩, c'⟩ := p
      simp only [Bad] at hb
      rcases w with _ | ⟨x, π⟩
      · simp at hb
      · obtain ⟨hV, hR⟩ := hinv x π rfl
        simp only [Prod.map, id_eq, projS, Option.getD_some,
          hR c' le_rfl, pure_bind, simulateQ_pure, StateT.run_pure, map_pure, hV, Bool.not_false,
          Bool.and_self, prEvent_pure_True, mul_one]
    · simp only [hb, ite_false]
      exact zero_le
  · rw [prEvent_eq_zero_of_not_mem_support _ hmem, zero_mul]
    split_ifs <;> simp

/-! ### Assembling the hop -/

/-- A boolean statistic of a game with a common prefix is bounded by the sum of two others if
the bound holds after every prefix outcome. -/
theorem probOutput_true_bind_le_add {γ : Type} (X : ProbComp γ) (f g h : γ → ProbComp Prop)
    (hfgh : ∀ y, prEvent (f y) ≤ prEvent (g y) + prEvent (h y)) :
    prEvent (X >>= f) ≤ prEvent (X >>= g) + prEvent (X >>= h) := by
  rw [OracleComp.prEvent_bind_eq_tsum_prEvent, OracleComp.prEvent_bind_eq_tsum_prEvent,
    OracleComp.prEvent_bind_eq_tsum_prEvent, ← tsum_add]
  refine tsum_le_tsum fun y => ?_
  rw [← mul_add]
  gcongr
  exact hfgh y

/-- **The soundness hop.** The forgery advantage against the real scheme is at most the
soundness advantage of `S` plus the forgery advantage against the hybrid scheme. -/
theorem soundnessHop [Nonempty Pf]
    (arg : PureArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (schemePure core arg)) (c : (hashSpec core).QueryCache) :
    WSSHS.forgeAdvantage (romRuntime core c) adv ≤
      arg.soundAdvantage (grindLang core) (romRuntime core c) (soundnessAdvPure core arg adv) +
      WSSHS.forgeAdvantage (romRuntime core c) (scheme := schemeHybPure core arg) ⟨adv.main⟩ := by
  unfold WSSHS.forgeAdvantage PureArg.soundAdvantage romRuntime
  simp only [ProbCompRuntime.rom_evalDist]
  have hreal := instrForge_eq core (locateAt core) arg adv c
  have hhyb := instrForge_eq core (locateFirst core) arg adv c
  rw [← schemePure_eq_schemeWithPure] at hreal
  rw [← schemeHybPure_eq_schemeWithPure] at hhyb
  rw [← hreal, ← hhyb, ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton]
  unfold instrForge PureArg.soundExperiment soundnessAdvPure
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc, pure_bind,
    simulateQ_pure, StateT.run_pure]
  refine probOutput_true_bind_le_add _ _ _ _ fun a => ?_
  refine probOutput_true_bind_le_add _ _ _ _ fun b => ?_
  obtain ⟨⟨pk, sk⟩, c₁⟩ := a
  obtain ⟨⟨bm, hst₀⟩, c₂⟩ := b
  dsimp only
  rw [add_comm]
  simp only [simulateQ_run_simulateQ, run_run_eq_map_flattenStateT, bind_map_left]
  refine (instr_inner_le core arg adv pk sk bm hst₀ c₂ _).trans (add_le_add le_rfl ?_)
  have h := flag_le_sound_inner core arg adv pk sk bm hst₀ c₂
    (⟨Classical.arbitrary core.W, [], pk, insts hst₀.prep, 0⟩, Classical.arbitrary Pf)
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    simulateQ_pure, StateT.run_pure, simulateQ_run_simulateQ, run_run_eq_map_flattenStateT,
    bind_map_left] at h
  exact h

end SphincsG.SW.Proof
