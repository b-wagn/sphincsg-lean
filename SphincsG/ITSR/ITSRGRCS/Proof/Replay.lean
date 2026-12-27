import SphincsG.Core.Grind
import SphincsG.Core.Proof.Rom
import SphincsG.Core.Proof.Infrastructure
import SphincsG.ITSR.Instantiation

/-!
# Replaying the hash-only grind on a cache

The hash-only grind (`grindStep`, `grindFrom`, `grind`) only queries the hash
oracles. Under the lazy random-oracle handler `Hrom` it is therefore *deterministic once its
queries are cached*: if a run from cache `c` ends with result `r` and cache `c₁`, then a run from
any cache extending `c₁` returns `r` and leaves the cache unchanged (`grindFrom_replay`,
`grind_replay`). The attempt at the counter of a hit is itself cached (`grindFrom_hit_step`).
`fi_grindLoop_run_eq` identifies the ITSR-GRC game's counter loop, run on a projected state, with
this grind followed by the bookkeeping of a hit.

These facts serve the eager form of the ITSR-GRCS game (`Rom/Eager.lean`) and the soundness hop of
the software-assisted proof.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.ITSR.ITSRGRCS.Proof

open SphincsG.ITSR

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

variable (core)

omit [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y] [SampleableType (Bytes gp.params.m)] in
/-- The game's counter loop, run on a projected state, is the scheme's grind over the instance
list followed by the bookkeeping of a hit. -/
theorem fi_grindLoop_run_eq (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte)
    (W : core.W) (Qi : ITSRGRC.Transcript core.Y (HmsgInput core) (Bytes gp.params.toParams.m)) :
    ∀ (ctr fuel : ℕ),
    (ITSRGRC.grindLoop (hmsgProblem core) gp.params.B (pk.pkSeed, pk.pkRoot, msg) W ctr fuel).run
        (Is, Qi) =
      (do
        let hit ← (grindFrom core pk Is msg W ctr fuel : OracleComp (romSpec core) _)
        match hit with
        | none => pure (none, (Is, Qi))
        | some (_, i, R, digest) => do
            let I' ← $ᵗ ForsInstance gp.params.toParams
            pure (some (R, digest, i, I'),
              (Is.set i I', Qi ++ [(R, (pk.pkSeed, pk.pkRoot, msg), digest)])))
  | _, 0 => by simp [ITSRGRC.grindLoop, grindFrom]
  | ctr, fuel + 1 => by
      simp only [ITSRGRC.grindLoop, grindFrom, grindStep, hmsgProblem_grind, hmsgProblem_hash,
        hmsgProblem_inst, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind,
        liftM_run_StateT', monadLift_self]
      refine bind_congr fun R => ?_
      refine bind_congr fun digest => ?_
      rcases h : ITSRGRC.Prepared.findSlot gp.params.B Is
          (splitDigest gp.params.toParams digest).forsInstance with _ | i
      · have h' : Is.findSlot (splitDigest gp.params.toParams digest).forsInstance = none := h
        simp only [h', fi_grindLoop_run_eq pk Is msg W Qi (ctr + 1) fuel]
      · have h' : Is.findSlot (splitDigest gp.params.toParams digest).forsInstance = some i := h
        simp [h']


end SphincsG.ITSR.ITSRGRCS.Proof
