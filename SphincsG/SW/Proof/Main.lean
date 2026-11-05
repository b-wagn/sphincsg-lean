import SphincsG.SW.Proof.Decomposition
import SphincsG.SW.Proof.QueryBounds.Reductions
import SphincsG.SW.Proof.ITSR.RomBound

/-!
# The main theorems (software-assisted)

Two theorems, under two different runtimes (`Scheme/Runtime.lean`):

1. **`security`** (the decomposition, `SecurityStatementSW`): for every fixed instantiation `f`
   of the hash functions,

     Adv^forge(A) ≤ Adv^sound(S A) + Adv^PRF_msg(B₁ A) + C(q_S, 2)/|𝒪| + Adv^ITSR-GRCS(B₂ A)
                    + Adv^ForsHt(B₃ A)

   under `fixedRuntime core f`, with the reductions' query bounds. Every term is a standard-model
   quantity for the concrete hashes `f`; the soundness term is soundness of the argument system
   for the concrete language of first hits under `f`. It is the instance at the total cache of
   `f` of `decomposition`, which holds from every initial cache of the lazy random oracle.
2. **`itsrgrcsRomBound`** (`ItsrgrcsRomBound`, proved in `Proof/ITSR/RomBound.lean`): in the
   random-oracle model (`runtime core = romRuntime core ∅`), every ITSR-GRCS adversary within the
   budget `(q₁, q₂, q_H, q_G)` has advantage at most the closed form `itsrgrcsBound`.

## Why the two theorems do not compose in Lean

Plugging 2 into 1 needs the ITSR-GRCS term of 1 to be bounded, i.e. for the *fixed* `f`, while
2 bounds it for a *random* `f`. The only way to instantiate 2 inside 1 is to read 1 at the empty
cache, i.e. in the random-oracle model (`forgeAdvantage_le_rom` below, a true theorem). But in
the random-oracle model the soundness term is close to one for every *complete* argument system
with a pure verifier, succinct or not: the language of first hits is defined by the random
oracle, while the verifier is a fixed function. An adversary samples its own oracle, finds the
first hit and the honest proof under that oracle, and submits the pair; the verifier accepts
(completeness), while under the real oracle the submitted counter is the first hit only with
probability about `B / 2^h`. (For an incomplete argument the summand can be small, but then the
scheme is not correct.) Succinctness enters only in the follow-up: Chen, Chiesa and Spooner
(EUROCRYPT 2022) show that an argument for a language relative to a random oracle needs a
verifier querying the oracle about as often as deciding the language, so giving the verifier
oracle access would not rescue a *succinct* argument either. Hence `forgeAdvantage_le_rom` gives
no guarantee for the argument systems of interest, and the assumption "`arg` is sound in the
random-oracle model" must not be made.

The composition is therefore a **heuristic** (manuscript notes §2.1) with two assumptions on
the deployed hash `f`:

* (i) `arg` is sound for the concrete circuit of first hits under `f`. `NIArg` has no setup and
  a pure verifier, so this is soundness of a *keyless* argument against adversaries that may
  depend on `f` and on `arg` (for a setup-based SNARK, an adversary knowing the trapdoor wins).
  It is meaningful only as a **named-reduction** assumption (Rogaway's "human ignorance"): the
  theorem exhibits the explicit reduction `S(A)` for every forger `A`, and the assumption is
  that nobody knows how to make `S(A)` win. It is satisfiable (`Proof/FixedSanity.lean`: the
  non-succinct recompute argument has soundness advantage zero under `f`). If `arg` is a
  Fiat–Shamir argument, its hash should be domain-separated from `H_msg`/`H^grind`;
* (ii) ITSR-GRCS with the concrete hash `f` is no easier than in the random-oracle model, i.e.
  `Adv^ITSR-GRCS(B₂ A)` under `fixedRuntime core f` is at most `itsrgrcsBound` at `B₂`'s budget.
  This is the usual random-oracle heuristic for an unkeyed hash with challenger-sampled
  instances (as for ITSR in the SPHINCS+ analysis): the game samples `Prep`, `W` and the
  replacement instances fresh, after the adversary's dependent choices, and evaluates the
  winning condition itself under `f`, so knowing `f` does not help the way it helps against
  ROM soundness.

Step (ii) is stated as an explicit hypothesis in `forgeAdvantage_le_of_itsrgrcs_le`, the only
place where the two idealizations meet; it is not a theorem (its only provable instance is a
random `f`, which destroys (i)). **Reading of the budgets under a fixed `f`:** the query bounds
of `DecompositionSW` count *oracle* queries, and are theorems; an adversary that evaluates `f`
inline instead of querying satisfies `WithinBudgetSW` with `q_H = q_G = 0`, so the hypothesis of
(ii) has content only if `q_H`, `q_G` count all hash *evaluations* of `A`, i.e. `A` reaches `f`
only through the oracle interface, as is standard for the heuristic. Likewise `S`'s bound
`q_H + q_F (L + 1)` is, in the standard model, a running-time statement (the dead grind adds
`q_F · L` evaluations).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW.Proof

open SphincsG SphincsG.SW SphincsG.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)] {Pf : Type}

/-- **The decomposition holds from every initial cache** of the lazy random oracle: the
decomposition inequality (`forgeAdvantage_le_sum`) together with the reductions' query bounds
(`Proof/QueryBounds/Reductions.lean`). -/
theorem decomposition [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (c : (hashSpec core).QueryCache) : DecompositionSW core arg c := fun adv q hq =>
  ⟨forgeAdvantage_le_sum core arg adv c q hq,
    soundnessAdvSW_hmsgQueryBound core arg adv q hq,
    soundnessAdvSW_grindQueryBound core arg adv q hq,
    (isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [IsPrfFnQuerySW]).1
      (prfReductionSW_queryBound core arg adv c q hq),
    itsrsReductionSW_queryBound core arg adv q hq,
    itsrsReductionSW_hmsgQueryBound core arg adv q hq,
    itsrsReductionSW_grindQueryBound core arg adv q hq,
    forsHtReductionSW_queryBound core arg adv q hq,
    forsHtReductionSW_thashQueryBound core arg adv q hq⟩

/-- **Main theorem 1: the security statement holds.** For every fixed instantiation `f` of the
hash functions, the decomposition holds under `fixedRuntime core f`, with the reductions' query
bounds. -/
theorem security [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) :
    SecurityStatementSW core arg := fun f =>
  decomposition core arg (fullCache core f)

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **Main theorem 2: the random-oracle bound on ITSR-GRCS** (`Proof/ITSR/RomBound.lean`). -/
theorem itsrgrcsRomBound : ItsrgrcsRomBound core :=
  ITSR.itsrgrcs_rom_bound core

/-! ### The heuristic composition -/

/-- **Heuristic composition of the two main theorems.** For a fixed instantiation `f`, *if*
ITSR-GRCS with the concrete hashes `f` is no easier than in the random-oracle model (the
hypothesis `hitsr`: the ITSR-GRCS advantage of `B₂` under `fixedRuntime core f` is at most the
random-oracle closed form `itsrgrcsBound` at `B₂`'s budget), then the forgery advantage is at most
the standard-model soundness advantage of `S`, the PRF advantage of `B₁`, the nonce-collision
term, `itsrgrcsBound`, and the FORS-HT advantage of `B₃`. The hypothesis is the random-oracle
heuristic for the hash, stated for the one adversary `B₂(A)` (the manuscript assumes it for every
adversary within the budget, with `q_H`, `q_G` counting all hash evaluations); it cannot be
discharged in Lean (see the module docstring). -/
theorem forgeAdvantage_le_of_itsrgrcs_le [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf) (f : HashFns core)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q)
    (hitsr : ITSRGRCS.advantage (fixedRuntime core f) (itsrsReductionSW core arg adv) ≤
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q.boot q.sig0 q.hmsg q.grind
        (Nat.card core.Y) (Nat.card core.W)) :
    WSSHS.forgeAdvantage (fixedRuntime core f) adv ≤
      arg.soundAdvantage (grindLang core) (fixedRuntime core f) (soundnessAdvSW core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core arg adv (fullCache core f)) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q.boot q.sig0 q.hmsg q.grind
        (Nat.card core.Y) (Nat.card core.W) +
      ForsHt.advantage core (fixedRuntime core f) (forsHtReductionSW core arg adv) :=
  (forgeAdvantage_le_sum core arg adv (fullCache core f) q hq).trans
    (add_le_add (add_le_add le_rfl hitsr) le_rfl)

/-! ### The random-oracle reading, and why it is not the result

Reading the decomposition at the empty cache gives the inequality below in the random-oracle
model with the closed-form ITSR-GRCS term plugged in. It is a theorem, but its soundness summand
is read in the random-oracle model, where it is close to one for every complete argument system
with a pure verifier (module docstring), so the inequality carries no information for the
argument systems of interest. It is kept to document exactly where the naive composition fails;
do not cite it as the result. -/

/-- **The random-oracle reading** (not the result, see above): in the random-oracle model, the
forgery advantage is at most the random-oracle soundness advantage of `S`, the PRF advantage of
`B₁`, the nonce-collision term, `itsrgrcsBound`, and the FORS-HT advantage of `B₃`. -/
theorem forgeAdvantage_le_rom [Nonempty Pf]
    (arg : NIArg (OracleComp (romSpec core)) (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core arg)) (q : QueryBudgetSW)
    (hq : adv.WithinBudgetSW arg q) :
    WSSHS.forgeAdvantage (runtime core) adv ≤
      arg.soundAdvantage (grindLang core) (runtime core) (soundnessAdvSW core arg adv) +
      (prfMsg core).prfAdvantage (prfReductionSW core arg adv ∅) +
      (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
      itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q.boot q.sig0 q.hmsg q.grind
        (Nat.card core.Y) (Nat.card core.W) +
      ForsHt.advantage core (runtime core) (forsHtReductionSW core arg adv) :=
  (forgeAdvantage_le_sum core arg adv ∅ q hq).trans
    (add_le_add (add_le_add le_rfl (ITSR.itsrgrcs_rom_bound core (itsrsReductionSW core arg adv)
      q.boot q.sig0 q.sig1 q.hmsg q.grind (itsrsReductionSW_queryBound core arg adv q hq)
      (itsrsReductionSW_hmsgQueryBound core arg adv q hq)
      (itsrsReductionSW_grindQueryBound core arg adv q hq))) le_rfl)

end SphincsG.SW.Proof
