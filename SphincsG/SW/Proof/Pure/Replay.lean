import SphincsG.SW.Proof.Rom
import SphincsG.SW.Proof.Pure.Games

/-!
# Replaying the grind on a cache

**Internal to the proof.** This file belongs to the pure-gate development (`Proof/Pure/`,
`Proof/PLAN.md` §13): the software-assisted protocol in the scheme's world without the argument's
oracle, the second hardware move gated by a pure predicate (`PureArg`). It is an intermediate
game of the proof of the main theorem (`Proof/Main.lean`), not a statement about the scheme;
"the scheme", "the argument" and "the security statement" below refer to that intermediate game.

The software-assisted scheme's grind (`SW.grindFrom`, `SW.grind`), the language program
`grindLang` and the two hit locators `locateAt`/`locateFirst` only query the hash oracles. Under
the lazy random-oracle handler they are therefore *deterministic once their queries are cached*:
if a run from cache `c` ends with result `r` and cache `c₁`, then a run from any cache extending
`c₁` returns `r` and leaves the cache unchanged (`grindFrom_replay`, `grind_replay`,
`grindLang_replay`). Moreover the attempt at the counter of a hit is itself cached
(`grindFrom_hit_step`), so after `grindLang x` has accepted `x`, both `locateAt x` (the real
hardware's two hash evaluations at the submitted counter) and `locateFirst x` (the hybrid's local
grind) return that hit from the current cache (`grindLang_true_locate`).

These facts are what make the soundness hop an identical-until-bad argument with a shared cache,
and what lets the soundness adversary's recorded break be re-checked at the end of its run.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] in
/-- `H^grind` as a primitive query of the scheme's world. -/
theorem hgrind_eq (W : core.W) (ctr : ℕ) :
    (hgrind core W ctr : OracleComp (romSpec core) _) =
      liftM ((romSpec core).query (.inr (.inr (W, ctr)))) := rfl

/-- The random-oracle handler answers a hash query by the lazy random oracle. -/
theorem Hrom_inr (t : (hashSpec core).Domain) :
    Hrom core (.inr t) = (hashSpec core).randomOracle t := rfl

variable {core}

/-- **Replay of one grinding attempt.** -/
theorem grindStep_replay {pk : PublicKeyCore core} {Is : Instances gp} {msg : List Byte}
    {W : core.W} {ctr : ℕ} {c : (hashSpec core).QueryCache}
    {z : (core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B)) ×
      (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) (grindStep core pk Is msg W ctr)).run c))
    {c' : (hashSpec core).QueryCache} (hc' : z.2 ≤ c') :
    (simulateQ (Hrom core) (grindStep core pk Is msg W ctr)).run c' = pure (z.1, c') := by
  simp only [grindStep, hgrind_eq, hmsg_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure] at hz ⊢
  obtain ⟨⟨R, c₁⟩, hR, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨⟨d, c₂⟩, hd, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [mem_support_pure_iff] at hz
  subst hz
  rw [simulateQ_spec_query, Hrom_inr] at hR hd
  simp only at hR hd hc'
  have h₁ := (randomOracle_replay.mem_support_randomOracle_run_generic hd).2
  rw [simulateQ_spec_query, Hrom_inr, randomOracle_replay hR (h₁.trans hc'), pure_bind]
  simp only
  rw [simulateQ_spec_query, Hrom_inr, randomOracle_replay hd hc', pure_bind]

/-- **Replay of the grind.** -/
theorem grindFrom_replay {pk : PublicKeyCore core} {Is : Instances gp} {msg : List Byte}
    {W : core.W} :
    ∀ (ctr fuel : ℕ) {c : (hashSpec core).QueryCache}
      {z : Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) ×
        (hashSpec core).QueryCache},
      z ∈ support ((simulateQ (Hrom core) (grindFrom core pk Is msg W ctr fuel)).run c) →
      ∀ {c' : (hashSpec core).QueryCache}, z.2 ≤ c' →
        (simulateQ (Hrom core) (grindFrom core pk Is msg W ctr fuel)).run c' = pure (z.1, c')
  | _, 0, c, z, hz, c', _ => by
      simp only [grindFrom, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      simp [grindFrom]
  | ctr, fuel + 1, c, z, hz, c', hc' => by
      simp only [grindFrom, simulateQ_bind, StateT.run_bind] at hz ⊢
      obtain ⟨⟨⟨R, d, slot?⟩, c₁⟩, hstep, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      have hc₁ : c₁ ≤ z.2 := cache_le_of_mem core hz
      rw [grindStep_replay hstep (hc₁.trans hc'), pure_bind]
      rcases slot? with _ | i
      · exact grindFrom_replay (ctr + 1) fuel hz hc'
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        simp

/-- **The attempt at the counter of a hit is cached**: after the grind returned the hit
`(ctr', i, R, d)`, the attempt at `ctr'` returns `(R, d, some i)` from every extending cache. -/
theorem grindFrom_hit_step {pk : PublicKeyCore core} {Is : Instances gp} {msg : List Byte}
    {W : core.W} :
    ∀ (ctr fuel : ℕ) {c : (hashSpec core).QueryCache}
      {z : Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) ×
        (hashSpec core).QueryCache},
      z ∈ support ((simulateQ (Hrom core) (grindFrom core pk Is msg W ctr fuel)).run c) →
      ∀ {ctr' : ℕ} {i : Fin gp.params.B} {R : core.Y} {d : Bytes gp.params.toParams.m},
        z.1 = some (ctr', i, R, d) → ∀ {c' : (hashSpec core).QueryCache}, z.2 ≤ c' →
        (simulateQ (Hrom core) (grindStep core pk Is msg W ctr')).run c' = pure ((R, d, some i), c')
  | _, 0, c, z, hz, _, _, _, _, hr, _, _ => by
      simp only [grindFrom, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      simp at hr
  | ctr, fuel + 1, c, z, hz, ctr', i, R, d, hr, c', hc' => by
      simp only [grindFrom, simulateQ_bind, StateT.run_bind] at hz
      obtain ⟨⟨⟨R₀, d₀, slot?⟩, c₁⟩, hstep, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      rcases slot? with _ | i₀
      · exact grindFrom_hit_step (ctr + 1) fuel hz hr hc'
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
        exact grindStep_replay hstep hc'

/-- Replay of `grind`. -/
theorem grind_replay {pk : PublicKeyCore core} {Is : Instances gp} {msg : List Byte} {W : core.W}
    {c : (hashSpec core).QueryCache}
    {z : Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m) ×
      (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) (grind core pk Is msg W)).run c))
    {c' : (hashSpec core).QueryCache} (hc' : z.2 ≤ c') :
    (simulateQ (Hrom core) (grind core pk Is msg W)).run c' = pure (z.1, c') :=
  grindFrom_replay 0 gp.params.L hz hc'

/-- Replay of the language program `grindLang`. -/
theorem grindLang_replay {x : GrindStatement gp core} {c : (hashSpec core).QueryCache}
    {z : Bool × (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) (grindLang core x)).run c))
    {c' : (hashSpec core).QueryCache} (hc' : z.2 ≤ c') :
    (simulateQ (Hrom core) (grindLang core x)).run c' = pure (z.1, c') := by
  simp only [grindLang, simulateQ_bind, StateT.run_bind] at hz ⊢
  obtain ⟨⟨hit, c₁⟩, hgr, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rcases hit with _ | ⟨ctr, i, R, d⟩ <;>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz <;>
    subst hz <;> rw [grind_replay hgr hc', pure_bind] <;> simp

/-- **After `grindLang` accepted a statement, both locators return the same hit** from every
extending cache, without changing it. -/
theorem grindLang_true_locate {x : GrindStatement gp core} {c : (hashSpec core).QueryCache}
    {z : Bool × (hashSpec core).QueryCache}
    (hz : z ∈ support ((simulateQ (Hrom core) (grindLang core x)).run c)) (ht : z.1 = true) :
    ∃ h : Hit gp core, ∀ {c' : (hashSpec core).QueryCache}, z.2 ≤ c' →
      (simulateQ (Hrom core) (locateAt core x)).run c' = pure (some h, c') ∧
      (simulateQ (Hrom core) (locateFirst core x)).run c' = pure (some h, c') := by
  simp only [grindLang, simulateQ_bind, StateT.run_bind] at hz
  obtain ⟨⟨hit, c₁⟩, hgr, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rcases hit with _ | ⟨ctr, i, R, d⟩ <;>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz <;> subst hz
  · simp at ht
  · simp only [decide_eq_true_eq] at ht
    subst ht
    refine ⟨(i, R, d), fun {c'} hc' => ⟨?_, ?_⟩⟩
    · simp only [locateAt, simulateQ_bind, StateT.run_bind]
      rw [grindFrom_hit_step 0 gp.params.L hgr rfl hc']
      simp
    · simp only [locateFirst, simulateQ_bind, StateT.run_bind]
      rw [grind_replay hgr hc']
      simp

end SphincsG.SW.Proof
