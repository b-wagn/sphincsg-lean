import SphincsG.SW.Proof.Pure.Main
import SphincsG.ITSR.ITSRGRCS.Proof.RomBound
import SphincsG.SW.Proof.Internalize.Reductions
import SphincsG.SW.Proof.Internalize.Soundness
import SphincsG.SW.Proof.Internalize.QueryBounds

/-!
# The main theorems (software-assisted)

The proof of the headline theorem `security` of `Statement.lean`, whose statement is written
out there, and its heuristic composition with the random-oracle bound `ITSRGRCS.romBound` on
ITSR-GRCS (`ITSR/ITSRGRCS/Bound.lean`).

The software-assisted scheme `scheme core aSpec arg` (`Scheme.lean`) uses an argument
system whose prover and verifier have access to a random oracle `aSpec` of their own (`NIArg`,
`Scheme.lean`). This oracle is used only inside the argument system; it is not one of
the scheme's hash functions (`T_ℓ`, `H_msg`, `H^grind`). Two statements, under two different
treatments of the scheme's hash functions (`Scheme.lean`):

1. **`security`** (the decomposition): for every fixed instantiation `f`
   of the scheme's hash functions, with the argument's oracle a random oracle
   (`fixedArgRuntime core aSpec f`),

     Adv^forge(A) ≤ Adv^sound(S A) + Adv^PRF_msg(B₁ A) + C(q_S, 2)/|𝒪| + Adv^ITSR-GRCS(B₂ A)
                    + Adv^ForsHt(B₃ A)

   with the reductions' query bounds. It is the instance at the total cache of `f` of
   `decomposition`, which holds from every initial cache of the scheme's hash oracles.
2. **`ITSRGRCS.romBound`** (`ITSR/ITSRGRCS/Bound.lean`, proved in
   `ITSR/ITSRGRCS/Proof/RomBound.lean`): with the
   scheme's hash functions modelled as random oracles, every ITSR-GRCS adversary within the
   budget `(q₁, q₂, q_H, q_G)` has advantage at most the closed form `itsrgrcsBound`.

## The soundness term

`Adv^sound(S A)` is the probability that `S(A)`, with access to the argument's random oracle,
outputs a statement outside the language of first hits under `f` together with a proof that the
verifier accepts *under the same oracle*. This is soundness in the random-oracle model for a
fixed language. The soundness game has challenger randomness (the oracle), so no adversary can
have a false statement with an accepting proof hardwired.

* For arguments whose soundness in the random-oracle model is information-theoretic in the
  number of oracle queries (BCS-compiled interactive oracle proofs, Fiat–Shamir of statistically
  sound public-coin protocols), the term is bounded by a theorem: `S(A)` makes at most
  `q_ρ + q_F · v` queries to the argument's oracle for a verifier making `v` queries.
* For arguments that are only computationally sound, it is an assumption on `S(A)`, whose
  running time is that of `A` plus the simulation of the hardware and a dead grind of at most
  `L` attempts per second move.

By types, the language does not depend on the argument's oracle and the verifier makes no oracle
query to the scheme's hash functions. The second fact concerns the oracle interface only: under
a fixed `f` a verifier may evaluate `f` itself (`Scheme.lean`). That the argument's
oracle is independent of the scheme's hash functions is a modelling assumption
(`Scheme.lean`); an argument system with a common reference string is not covered.

## Why the scheme's hash functions are fixed in `security`

A language of first hits defined by *random* `H_msg`/`H^grind` cannot have a sound and complete
argument whose verifier does not query those oracles: an adversary runs the honest prover under
hash functions of its own choice; the verifier accepts, while the statement is false under the
real ones. A verifier that does query them needs about as many queries as the grind itself: if
the software reports the second hit and proves it under the oracle in which the first hit is
resampled to a miss, a verifier making `k` queries notices with probability at most `k / ctr₂`,
`ctr₂` the reported counter.
(In general, relativized succinct arguments do not exist in the random-oracle model: Barbara,
Chiesa and Guan, TCC 2025.) So in `security` the language is the fixed language under `f`, and
the random oracle of the argument system is a different oracle.

## Why the two statements do not compose in Lean

Plugging 2 into 1 needs the ITSR-GRCS term of 1 to be bounded for the *fixed* `f`, while 2
bounds it for *random* hash functions. The composition is therefore a **heuristic**: ITSR-GRCS
with the concrete hash `f` is assumed no easier than in the random-oracle model, i.e.
`Adv^ITSR-GRCS(B₂ A)` under `fixedRuntime core f` is at most `itsrgrcsBound` at `B₂`'s budget.
This is the usual random-oracle heuristic for an unkeyed hash with challenger-sampled instances
(as for ITSR in the SPHINCS+ analysis): the game samples `Prep`, `W` and the replacement
instances fresh, after the adversary's dependent choices, and evaluates the winning condition
itself under `f`. It is stated as the explicit hypothesis of `forgeAdvantage_le_of_itsrgrcs_le`,
the only place where the two treatments meet; it is not a theorem.

**Reading of the budgets under a fixed `f`:** the query bounds of `decomposition` count
*oracle* queries, and are theorems; an adversary that evaluates `f` inline instead of querying
satisfies `WithinBudgetSW` with `q_H = q_G = 0`, so the hypothesis above has content only if
`q_H`, `q_G` count all hash *evaluations* of `A`, i.e. `A` reaches `f` only through the oracle
interface, as is standard for the heuristic. The same holds for the verifier: `B₂` and `B₃` run
it on the proofs `A` submits, at most `q_F` times, and `A` learns its verdicts through `Sig₁`; a
verifier that evaluates `f` itself (it cannot *query* it) adds evaluations that the budgets do
not count. A succinct verifier makes none. Likewise `S`'s bound `q_H + q_F (L + 1)` is, under a
fixed `f`, a running-time statement (the dead grind adds `q_F · L` evaluations), and `B₁` runs
the hybrid's local grind (at most `L` attempts per second move) besides its `q_S` function
queries.

## How `security` is proved

The first hop moves the argument's oracle into the forger (`Proof/Internalize/`): `internalize A`
simulates the argument's oracle by lazy sampling, evaluates the verifier itself and submits the
verdict to a *pure gate*. The remaining hops are the decomposition for the scheme with a pure
gate and no argument oracle (`decompositionPure`, `Proof/Pure/`), an intermediate game of the
proof:

* `Proof/Internalize/Bridge.lean`: the runtime with the argument's oracle is the scheme's
  runtime applied to the program that carries the argument's table as explicit state;
* `Proof/Internalize/Simulation.lean`: under that interpretation, the forgery game of the scheme
  with `A` is, as a program, the forgery game of the pure-gate scheme with `internalize A`
  (`forgeExperiment_internalize`), and likewise for the instrumented games of the soundness
  adversaries;
* `Proof/Internalize/Reductions.lean`: the reductions `B₁`, `B₂`, `B₃` of the statement
  (`Reductions.lean`) are, as programs, the pure-gate reductions applied to
  `internalize A`;
* `Proof/Internalize/Replay.lean`, `Soundness.lean`: whenever the pure-gate soundness adversary
  has recorded a break, `S(A)` has recorded the same statement with a proof that the verifier
  accepted on the argument's table at that time, hence accepts on the final table (replay), so
  the soundness term transfers (`soundAdvantage_internalize_le`);
* `Proof/Internalize/QueryBounds.lean`: the internalized forger makes the same hardware and hash
  queries as `A`; the query bounds of `S(A)`.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW.Proof

open SphincsG.HW SphincsG.SW SphincsG.HW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- **The decomposition for `scheme` holds from every initial cache** of the scheme's hash
oracles, with the argument's oracle a random oracle: the inequality and the reductions' query
bounds. -/
theorem decomposition [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (c : (hashSpec core).QueryCache) :
    ∀ (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW),
      adv.WithinBudgetSW arg q →
      WSSHS.forgeAdvantage (argRuntime core aSpec c) adv ≤
        arg.soundAdvantage (grindLang core) (argRuntime core aSpec c)
          (soundnessAdvSW core aSpec arg adv) +
        (prfMsg core).prfAdvantage (prfReductionSW core aSpec arg adv c) +
        (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
        ITSRGRCS.advantage (romRuntime core c) (itsrsReductionSW core aSpec arg adv) +
        ForsHt.advantage core (romRuntime core c) (forsHtReductionSW core aSpec arg adv) ∧
      (soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP (IsHmsgQuery core)
        (q.hmsg + q.sig1 * (gp.params.L + 1)) ∧
      (soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP (IsGrindQuery core)
        (q.grind + q.sig1 * (gp.params.L + 1)) ∧
      (∀ v : ℕ, (∀ x π, (arg.verify x π).IsQueryBoundP (fun _ => True) v) →
        (soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP IsArgQuery
          (q.arg + q.sig1 * v)) ∧
      (prfReductionSW core aSpec arg adv c).IsQueryBoundP (· matches .inr _) q.sig0 ∧
      (itsrsReductionSW core aSpec arg adv).QueryBound q.boot q.sig0 q.sig1 ∧
      ITSRGRCS.HmsgQueryBound (itsrsReductionSW core aSpec arg adv) q.hmsg ∧
      ITSRGRCS.GrindQueryBound (itsrsReductionSW core aSpec arg adv) q.grind ∧
      (forsHtReductionSW core aSpec arg adv).QueryBound
        (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
      ∀ pk, ((forsHtReductionSW core aSpec arg adv).main pk).IsQueryBoundP (IsThashQuery core)
        q.thash := fun adv q hq => by
  have hq' := internalize_withinBudget core aSpec arg adv q hq
  obtain ⟨hineq, -, -, hB1, hB2, hB2h, hB2g, hB3, hB3t⟩ :=
    decompositionPure core (verdictArg core Pf) c (internalize core aSpec arg adv)
      q.toPure hq'
  rw [← prfReductionSW_eq, ← itsrsReductionSW_eq, ← forsHtReductionSW_eq] at hineq
  rw [← prfReductionSW_eq] at hB1
  rw [← itsrsReductionSW_eq] at hB2 hB2h hB2g
  rw [← forsHtReductionSW_eq] at hB3 hB3t
  refine ⟨?_, soundnessAdvSW_hmsgQueryBound core aSpec arg adv q hq,
    soundnessAdvSW_grindQueryBound core aSpec arg adv q hq,
    fun v hv => soundnessAdvSW_argQueryBound core aSpec arg adv q hq v hv,
    (isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp).1 hB1,
    hB2, hB2h, hB2g, hB3, hB3t⟩
  rw [forgeAdvantage_internalize]
  exact hineq.trans (add_le_add (add_le_add (add_le_add (add_le_add
    (soundAdvantage_internalize_le core aSpec arg adv c) le_rfl) le_rfl) le_rfl) le_rfl)

/-! ### The heuristic composition -/

/-- **Heuristic composition with the random-oracle bound on ITSR-GRCS.** For a fixed
instantiation `f` of the scheme's hash functions, *if* ITSR-GRCS with the concrete hashes `f` is
no easier than in the random-oracle model (the hypothesis `hitsr`: the ITSR-GRCS advantage of
`B₂` under `fixedRuntime core f` is at most the closed form `itsrgrcsBound` at `B₂`'s budget),
then the forgery advantage against `scheme` is at most the soundness advantage of `S` in the
random-oracle model of the argument's oracle, the PRF advantage of `B₁`, the nonce-collision
term, `itsrgrcsBound`, and the FORS-HT advantage of `B₃`. The hypothesis is the random-oracle
heuristic for the scheme's hash, stated for the one adversary `B₂(A)`; it cannot be discharged in
Lean (see the module docstring). -/
theorem forgeAdvantage_le_of_itsrgrcs_le [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) (f : HashFns core)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q)
    (hitsr : ITSRGRCS.advantage (fixedRuntime core f) (itsrsReductionSW core aSpec arg adv) ≤
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q.boot q.sig0 q.hmsg q.grind
        (Nat.card core.Y) (Nat.card core.W)) :
    WSSHS.forgeAdvantage (fixedArgRuntime core aSpec f) adv ≤
      arg.soundAdvantage (grindLang core) (fixedArgRuntime core aSpec f)
        (soundnessAdvSW core aSpec arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core aSpec arg adv (fullCache core f)) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q.boot q.sig0 q.hmsg q.grind
        (Nat.card core.Y) (Nat.card core.W) +
      ForsHt.advantage core (fixedRuntime core f) (forsHtReductionSW core aSpec arg adv) :=
  (decomposition core aSpec arg (fullCache core f) adv q hq).1.trans
    (add_le_add (add_le_add le_rfl hitsr) le_rfl)

end SphincsG.SW.Proof
