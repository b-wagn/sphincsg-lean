import SphincsG.SW.Proof.Main
import SphincsG.SW.Proof.Correctness.Hardware

/-!
# SPHINCS-G software-assisted: the security theorem

The main theorem for the software-assisted scheme `scheme core aSpec arg` (`Scheme.lean`),
whose argument system has a random oracle `aSpec` of its own (`NIArg`): a reduction to
ITSR-GRCS. The statement is written out in full below; the proof is `Proof/Main.lean`
(`decomposition`). The random-oracle bound on ITSR-GRCS is `ITSRGRCS.romBound`
(`ITSR/ITSRGRCS/Bound.lean`); the two are combined only heuristically (`Proof/Main.lean`,
`forgeAdvantage_le_of_itsrgrcs_le`). This file defines nothing.

1. **`security`** (the decomposition): **for every fixed instantiation `f` of the scheme's hash
   functions**, with the argument's oracle a random oracle (`fixedArgRuntime core aSpec f`,
   `Scheme.lean`), for every argument system `arg` and every forgery adversary `A`
   within a budget `q` (`q.boot` boots, `q.sig0` first moves, `q.sig1` second moves,
   `q.hmsg`/`q.grind`/`q.thash` queries to the scheme's hash functions, `q.arg` queries to the
   argument's oracle),

     Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪|
                    + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A)),

   together with the query bounds of the four reductions (`Reductions.lean`): `S`
   makes at most `q_H + q_F (L + 1)` queries to `H_msg`, `q_G + q_F (L + 1)` to `H^grind` (the
   adversary's, the simulated hardware's, and a dead grind of at most `L` attempts per second
   move) and `q_ρ + q_F · v` to the argument's oracle if the verifier makes at most `v` queries;
   `B₁` makes at most `q_S` function queries; `B₂` forwards the hash queries one-to-one within
   `(q_B, q_S, q_F)` game queries; `B₃` stays within `(B (q_B + 1) + q_F, q_F)` signing queries
   and `q_T` `T_ℓ` queries. `q_S := q.sig0` is the number of first moves, where the grind seed
   is drawn; the nonce-collision term `C(q_S, 2)/|𝒪|` reads that count.
2. The companion bound **`ITSRGRCS.romBound`** (`ITSR/ITSRGRCS/Bound.lean`): with the scheme's
   hash functions modelled as random oracles, every ITSR-GRCS adversary within the budget
   `(q₁, q₂, q₃, q_H, q_G)` has advantage at most the closed form `itsrgrcsBound`
   (`ITSR/ITSRGRCS/ClosedForm.lean`); the bound does not depend on the number `q₃` of `Finish`
   queries.

## Reading of the five terms

* `Adv^forge(A)` and `Adv^sound(S(A))` are read in the world with the argument's oracle: the
  scheme's hash functions are the fixed functions `f`, the argument's oracle is a random oracle.
  The soundness term is **soundness of `arg` in the random-oracle model of its own oracle, for
  the language of first hits under `f`**, which is a fixed set of statements (`grindLang core`
  evaluated by `f`). It is the standard soundness notion of a Fiat–Shamir or BCS-style argument
  for a fixed relation. Where that soundness is information-theoretic in the number of oracle
  queries, the term is bounded through `S(A)`'s query bound `q_ρ + q_F · v`; otherwise it is an
  assumption on `S(A)`, whose running time is that of `A` plus the simulation of the hardware
  and a dead grind of at most `L` attempts per second move.
* `Adv^PRF_msg(B₁(A))`, `Adv^ITSR-GRCS(B₂(A))` and `Adv^ForsHt(B₃(A))` are read in the world
  *without* the argument's oracle, under `fixedRuntime core f`: the reductions simulate that
  oracle themselves by lazy sampling. `Adv^ITSR-GRCS` and `Adv^ForsHt` are standard-model
  assumptions on the concrete hash functions `f`; `Adv^PRF_msg` is the keyed PRF assumption on
  `PRF_msg`, a pure field of `core`.

The language does not depend on the argument's oracle, and the verifier makes no oracle query
to the scheme's hash functions: both are enforced by the types of `NIArg` and of the soundness
game (under a fixed `f` a verifier could still evaluate `f` itself, see `Scheme.lean`).
What is **not** assumed, and would be unsatisfiable, is soundness for a language defined by
*random* scheme hashes (`Proof/Main.lean`).

The query bounds count oracle queries; under a fixed `f` they are to be read as counts of hash
evaluations, see `Proof/Main.lean`. The two are combined only heuristically
(`Proof/Main.lean`, `forgeAdvantage_le_of_itsrgrcs_le`): the ITSR-GRCS bound is about the game
with random hash functions, the decomposition about fixed ones.

The decomposition is in fact proved from an arbitrary initial cache of the scheme's hash
oracles (`Proof/Main.lean`, `decomposition`); `security` is its instance at the total cache of
`f`.
-/

open OracleComp OracleSpec SLHDSA ENNReal SphincsG.ITSR SphincsG.HW

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW.Proof SphincsG.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

section decomposition

variable {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- **Main theorem (the decomposition), for an argument system in the random-oracle model.**
For every fixed instantiation `f` of the scheme's hash functions, with the argument's oracle a
random oracle, for every forgery adversary against `scheme` within the budget `q`, the forgery
advantage is bounded by the soundness advantage of `S` (in the same world), the PRF advantage
of `B₁`, the nonce-collision term, the ITSR-GRCS advantage of `B₂` and the FORS-HT advantage of
`B₃` (in the world without the argument's oracle, `fixedRuntime core f`), with the reductions'
query bounds. -/
theorem security [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) :
    ∀ (f : HashFns core) (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg))
      (q : QueryBudgetSW),
      adv.WithinBudgetSW arg q →
      WSSHS.forgeAdvantage (fixedArgRuntime core aSpec f) adv ≤
        arg.soundAdvantage (grindLang core) (fixedArgRuntime core aSpec f)
          (soundnessAdvSW core aSpec arg adv) +
        (prfMsg core).prfAdvantage (prfReductionSW core aSpec arg adv (fullCache core f)) +
        (q.sig0.choose 2 : ℝ≥0∞) / (Nat.card core.Opt : ℝ≥0∞) +
        ITSRGRCS.advantage (fixedRuntime core f) (itsrsReductionSW core aSpec arg adv) +
        ForsHt.advantage core (fixedRuntime core f) (forsHtReductionSW core aSpec arg adv) ∧
      (soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP (IsHmsgQuery core)
        (q.hmsg + q.sig1 * (gp.params.L + 1)) ∧
      (soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP (IsGrindQuery core)
        (q.grind + q.sig1 * (gp.params.L + 1)) ∧
      (∀ v : ℕ, (∀ x π, (arg.verify x π).IsQueryBoundP (fun _ => True) v) →
        (soundnessAdvSW core aSpec arg adv).main.IsQueryBoundP IsArgQuery
          (q.arg + q.sig1 * v)) ∧
      (prfReductionSW core aSpec arg adv (fullCache core f)).IsQueryBoundP (· matches .inr _)
        q.sig0 ∧
      (itsrsReductionSW core aSpec arg adv).QueryBound q.boot q.sig0 q.sig1 ∧
      ITSRGRCS.HmsgQueryBound (itsrsReductionSW core aSpec arg adv) q.hmsg ∧
      ITSRGRCS.GrindQueryBound (itsrsReductionSW core aSpec arg adv) q.grind ∧
      (forsHtReductionSW core aSpec arg adv).QueryBound
        (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
      ∀ pk, ((forsHtReductionSW core aSpec arg adv).main pk).IsQueryBoundP (IsThashQuery core)
        q.thash :=
  fun f => decomposition core aSpec arg (fullCache core f)

end decomposition

end SphincsG.SW


/-!
# SPHINCS-G software-assisted: the correctness theorem

The correctness of the software-assisted scheme `scheme core aSpec arg` (`Scheme.lean`)
for fixed scheme hash functions, with the argument's oracle a random oracle, for a complete
argument system: the manuscript's Remark "Correctness" of the software-assisted construction.
The statement is written out in full below; the proof is `Proof/Correctness/Hardware.lean`
(`correctnessExperiment_eq_hw`). This file defines nothing.

## The statement

Fix an instantiation `f` of the scheme's hash functions (`fixedArgRuntime core aSpec f`,
`Scheme.lean`: the hash oracles are answered by `f`, the argument's oracle `ρ` is a
random oracle), as in the security theorem `security`. Let the argument system `arg` be complete
for the language of first hits under `f` (`arg.Complete (grindLang core) (fixedArgRuntime …)`,
`Assumptions.lean`: an honest proof of a true statement is rejected with probability `0`;
`Proof/Sanity.lean` has an argument satisfying it). Then for every list of messages, the
correctness experiment of `Model/Syntax.lean` (generate keys, boot both parties, run the honest
four-move signing interaction for the messages in order, check that every signature verifies
and is the pair the hardware predicted) succeeds with **exactly** the probability of the
correctness experiment of the hardware-only scheme `SphincsG.HW.scheme` on the same messages,
under the same hash functions (`fixedRuntime core f`). In particular the two schemes have the
same correctness error, and the correctness error of the software-assisted scheme is the
probability that some grind of the hardware-only scheme fails.

Why: in an honest execution the software finds the first hit of the hardware-only grind, the
hardware accepts its proof (completeness), recomputes the same hit and signs it as the
hardware-only scheme would, and both parties replace the same slot by the same entry; the
prover's and the verifier's queries to `ρ` do not influence anything else
(`Proof/Correctness/`, `abortProbability_eq_hw`).

## What is and is not covered

* Every `f` and every argument system complete under `f`, with the real `PRF_msg` and real key
  generation; the probability is over key generation, the nonces, the argument's oracle and the
  coins of the parties, as in the security theorem.
* Completeness enters as the hypothesis `NIArg.Complete`, i.e. with completeness error `0`. An
  argument system with a positive completeness error is not covered.
* A numeric bound: the equality transfers whatever bound holds for the hardware-only scheme
  under `f`. The hardware-only theorem `SphincsG.HW.correctness` (`HW/Statement.lean`)
  bounds the correctness error with the hash functions modelled as random oracles; reading it
  for the fixed `f` is the usual random-oracle heuristic, exactly as the security theorem
  `security` is combined with `ITSRGRCS.romBound`. The equality cannot be stated with the scheme's
  hash functions as random oracles for an argument that is sound for some fixed `f`: completeness
  under random hash functions means completeness under *every* instantiation, and the verifier,
  which cannot query the scheme's hash functions, would then accept a proof produced under
  another instantiation (`Scheme.lean`, the manuscript's remark on modelling the hash
  functions as random oracles). The proof is nevertheless carried out from an arbitrary initial
  cache (`Proof/Correctness/Hardware.lean`).
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG.HW SphincsG.SW.Proof SphincsG.HW.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type} (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)

/-- **The correctness theorem.** For fixed scheme hash functions `f` and an argument system
complete for the language of first hits under `f`, the correctness experiment of the
software-assisted scheme (with the argument's oracle a random oracle) succeeds, for every list of
messages, with exactly the probability of the correctness experiment of the hardware-only scheme
under `f`. -/
theorem correctness (f : HashFns core)
    (hc : arg.Complete (grindLang core) (fixedArgRuntime core aSpec f)) :
    ∀ msgs : List (List Byte),
      (fixedArgRuntime core aSpec f).evalDist
          ((scheme core aSpec arg).correctnessExperiment msgs) {true} =
        (fixedRuntime core f).evalDist ((romScheme core).correctnessExperiment msgs) {true} :=
  fun msgs => correctnessExperiment_eq_hw core aSpec arg (fullCache core f) hc msgs

end SphincsG.SW
