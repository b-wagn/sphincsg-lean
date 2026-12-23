import SphincsG.SW.Proof.Main

/-!
# SPHINCS-G software-assisted: the security theorems

The two main theorems for the software-assisted scheme `scheme core aSpec arg`
(`Scheme/SphincsGSW.lean`), whose argument system has a random oracle `aSpec` of its own
(`NIArg`). The statements are written out in full below; the proofs are `Proof/Main.lean`
(`decomposition`) and `Proof/ITSR/RomBound.lean` (`itsrgrcs_rom_bound`). This file defines
nothing.

1. **`security`** (the decomposition): **for every fixed instantiation `f` of the scheme's hash
   functions**, with the argument's oracle a random oracle (`fixedArgRuntime core aSpec f`,
   `Scheme/Runtime.lean`), for every argument system `arg` and every forgery adversary `A`
   within a budget `q` (`q.boot` boots, `q.sig0` first moves, `q.sig1` second moves,
   `q.hmsg`/`q.grind`/`q.thash` queries to the scheme's hash functions, `q.arg` queries to the
   argument's oracle),

     Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪|
                    + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A)),

   together with the query bounds of the four reductions (`Statements/Reductions*.lean`): `S`
   makes at most `q_H + q_F (L + 1)` queries to `H_msg`, `q_G + q_F (L + 1)` to `H^grind` (the
   adversary's, the simulated hardware's, and a dead grind of at most `L` attempts per second
   move) and `q_ρ + q_F · v` to the argument's oracle if the verifier makes at most `v` queries;
   `B₁` makes at most `q_S` function queries; `B₂` forwards the hash queries one-to-one within
   `(q_B, q_S, q_F)` game queries; `B₃` stays within `(B (q_B + 1) + q_F, q_F)` signing queries
   and `q_T` `T_ℓ` queries. `q_S := q.sig0` is the number of first moves, where the grind seed
   is drawn; the nonce-collision term `C(q_S, 2)/|𝒪|` reads that count.
2. **`itsrgrcsRomBound`**: with the scheme's hash functions modelled as random oracles, every
   ITSR-GRCS adversary within the budget `(q₁, q₂, q₃, q_H, q_G)` has advantage at most the
   closed form `itsrgrcsBound` (`Statements/ItsrgrcsBound.lean`); the bound does not depend on the
   number `q₃` of `Finish` queries.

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
game (under a fixed `f` a verifier could still evaluate `f` itself, see `Scheme/Argument.lean`).
What is **not** assumed, and would be unsatisfiable, is soundness for a language defined by
*random* scheme hashes (`Proof/Main.lean`).

The query bounds count oracle queries; under a fixed `f` they are to be read as counts of hash
evaluations, see `Proof/Main.lean`. The two theorems are combined only heuristically
(`Proof/Main.lean`, `forgeAdvantage_le_of_itsrgrcs_le`): theorem 2 is about the game with
random hash functions, theorem 1 about fixed ones.

The decomposition is in fact proved from an arbitrary initial cache of the scheme's hash
oracles (`Proof/Main.lean`, `decomposition`); theorem 1 is its instance at the total cache of
`f`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG SphincsG.SW.Proof SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]
  [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

section decomposition

variable {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- **Main theorem 1 (the decomposition), for an argument system in the random-oracle model.**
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
      SW.ITSR.HmsgQueryBound (itsrsReductionSW core aSpec arg adv) q.hmsg ∧
      SW.ITSR.GrindQueryBound (itsrsReductionSW core aSpec arg adv) q.grind ∧
      (forsHtReductionSW core aSpec arg adv).QueryBound
        (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
      ∀ pk, ((forsHtReductionSW core aSpec arg adv).main pk).IsQueryBoundP (IsThashQuery core)
        q.thash :=
  fun f => decomposition core aSpec arg (fullCache core f)

end decomposition

omit [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed] in
/-- **Main theorem 2: the random-oracle bound on ITSR-GRCS.** With the scheme's hash functions
modelled as random oracles, every ITSR-GRCS adversary within the budget `(q₁, q₂, q₃, q_H, q_G)`
has advantage at most the closed form `itsrgrcsBound`. -/
theorem itsrgrcsRomBound :
    ∀ (adv : ITSRGRCS.Adversary (hmsgProblem core) gp.params.B gp.params.L) (q₁ q₂ q₃ qH qG : ℕ),
      adv.QueryBound q₁ q₂ q₃ → SW.ITSR.HmsgQueryBound adv qH → SW.ITSR.GrindQueryBound adv qG →
      ITSRGRCS.advantage (runtime core) adv ≤
        itsrgrcsBound gp.params.toParams gp.params.B gp.params.L q₁ q₂ qH qG (Nat.card core.Y)
          (Nat.card core.W) :=
  ITSR.itsrgrcs_rom_bound core

end SphincsG.SW
