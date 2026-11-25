import SphincsG.SW.Statements.Reductions.Itsr
import SphincsG.SW.Statements.Reductions.ForsHt
import SphincsG.SW.Statements.Reductions.Soundness
import SphincsG.HW.Statements.Security
import SphincsG.HW.Statements.Assumptions.PrfMsg
import SphincsG.SW.Statements.RomTerm

/-!
# SPHINCS-G software-assisted: the security (decomposition) statement

The decomposition theorem for the software-assisted scheme `scheme core aSpec arg`
(`Scheme/SphincsGSW.lean`), whose argument system has a random oracle `aSpec` of its own
(`NIArg`), as a proposition (`SecurityStatementSW`): **for every fixed instantiation `f` of the
scheme's hash functions**, with the argument's oracle a random oracle
(`fixedArgRuntime core aSpec f`, `Scheme/Runtime.lean`), for every argument system `arg` and every
forgery adversary `A` within a budget `q` (`q.boot` boots, `q.sig0` first moves, `q.sig1` second
moves, `q.hmsg`/`q.grind`/`q.thash` queries to the scheme's hash functions, `q.arg` queries to
the argument's oracle),

  Adv^forge(A) ≤ Adv^sound(S(A)) + Adv^PRF_msg(B₁(A)) + C(q_S, 2)/|𝒪|
                 + Adv^ITSR-GRCS(B₂(A)) + Adv^ForsHt(B₃(A)),

together with the query bounds of the four reductions (`Statements/Reductions*.lean`): `S` makes
at most `q_H + q_F (L + 1)` queries to `H_msg`, `q_G + q_F (L + 1)` to `H^grind` (the
adversary's, the simulated hardware's, and a dead grind of at most `L` attempts per second move)
and `q_ρ + q_F · v` to the argument's oracle if the verifier makes at most `v` queries; `B₁`
makes at most `q_S` function queries; `B₂` forwards the hash queries one-to-one within
`(q_B, q_S, q_F)` game queries; `B₃` stays within `(B (q_B + 1) + q_F, q_F)` signing queries and
`q_T` `T_ℓ` queries. `q_S := q.sig0` is the number of first moves, where the grind seed is drawn;
the nonce-collision term `C(q_S, 2)/|𝒪|` reads that count.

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
evaluations, see `Proof/Main.lean`. The random-oracle bound on ITSR-GRCS
(`Statements/RomTerm.lean`, proved in `Proof/ITSR/RomBound.lean`) is a separate theorem, about
the game with random hash functions, and is combined with this statement only heuristically
(`Proof/Main.lean`).

The decomposition is in fact proved from an arbitrary initial cache of the scheme's hash oracles
(`DecompositionSW core aSpec arg c`); the fixed-function statement is its instance at the total
cache of `f`.
-/

open OracleComp OracleSpec SLHDSA ENNReal

namespace SphincsG.SW

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- A predicate on the queries of an oracle world, read in a world extended on the right: the
additional oracles (here: the hardware oracles) never satisfy it. -/
def inWorld {ι κ : Type} (P : ι → Prop) : ι ⊕ κ → Prop
  | .inl t => P t
  | .inr _ => False

instance {ι κ : Type} (P : ι → Prop) [DecidablePred P] : DecidablePred (inWorld (κ := κ) P) := by
  intro t
  unfold inWorld
  split <;> infer_instance

/-- Queries to the right summand of an oracle world (here: to the argument's oracle, in the
world `romSpec core + aSpec`). -/
def IsArgQuery {ι κ : Type} : ι ⊕ κ → Prop
  | .inl _ => False
  | .inr _ => True

instance {ι κ : Type} : DecidablePred (IsArgQuery (ι := ι) (κ := κ)) := by
  intro t
  unfold IsArgQuery
  split <;> infer_instance

section statements

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]
  {κ : Type} [DecidableEq κ] (aSpec : OracleSpec κ) [∀ t, SampleableType (aSpec.Range t)]
  {Pf : Type}

/-- A query budget for a software-assisted forgery adversary: the three hardware-oracle counts
`q_B`, `q_S` (first move), `q_F` (second move), the hash-query counts, and the number of queries
to the argument's oracle. -/
structure QueryBudgetSW where
  /-- Boot queries `q_B`. -/
  boot : ℕ
  /-- First-move queries `q_S` (seeds are drawn here). -/
  sig0 : ℕ
  /-- Second-move queries `q_F`. -/
  sig1 : ℕ
  /-- `H_msg` queries `q_H`. -/
  hmsg : ℕ
  /-- `H^grind` queries `q_G`. -/
  grind : ℕ
  /-- `T_ℓ` queries `q_T`. -/
  thash : ℕ
  /-- Queries to the argument's oracle `q_ρ`. -/
  arg : ℕ

variable {core aSpec} in
/-- The adversary stays within the budget `q` on every input: at most `q.boot` boots, `q.sig0`
first moves, `q.sig1` second moves, `q.hmsg`/`q.grind`/`q.thash` queries to the scheme's hash
functions and `q.arg` queries to the argument's oracle. -/
def WSSHS.UnforgeableAdversary.WithinBudgetSW
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (adv : WSSHS.UnforgeableAdversary (scheme core aSpec arg)) (q : QueryBudgetSW) : Prop :=
  adv.QueryBound q.boot q.sig0 q.sig1 ∧
  ∀ pk bm hst,
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsHmsgQuery core)) q.hmsg ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsGrindQuery core)) q.grind ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld (IsThashQuery core)) q.thash ∧
    (adv.main pk bm hst).IsQueryBoundP (inWorld IsArgQuery) q.arg

/-- **The decomposition at an initial cache `c`**, as a proposition: with the scheme's hash
oracles the lazy random oracle started from `c` and the argument's oracle a random oracle
(`argRuntime core aSpec c`), for every forgery adversary against `scheme` within the budget
`q`, the forgery advantage is bounded by the soundness advantage of `S` (in the same world), the
PRF advantage of `B₁`, the nonce-collision term, the ITSR-GRCS advantage of `B₂` and the FORS-HT
advantage of `B₃` (in the world without the argument's oracle, `romRuntime core c`), with the
reductions' query bounds: `S` makes at most `q_H + q_F (L + 1)` queries to `H_msg`,
`q_G + q_F (L + 1)` to `H^grind`, and `q_ρ + q_F · v` to the argument's oracle whenever the
verifier makes at most `v` queries; `B₁` makes at most `q_S` function queries; `B₂` stays within
`(q_B, q_S, q_F)` game queries and forwards the hash queries one-to-one; `B₃` stays within
`(B (q_B + 1) + q_F, q_F)` signing queries and `q_T` queries to `T_ℓ`. -/
def DecompositionSW [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf)
    (c : (hashSpec core).QueryCache) : Prop :=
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
    SW.ITSR.HmsgQueryBound (itsrsReductionSW core aSpec arg adv) q.hmsg ∧
    SW.ITSR.GrindQueryBound (itsrsReductionSW core aSpec arg adv) q.grind ∧
    (forsHtReductionSW core aSpec arg adv).QueryBound
      (gp.params.B * (q.boot + 1) + q.sig1) q.sig1 ∧
    ∀ pk, ((forsHtReductionSW core aSpec arg adv).main pk).IsQueryBoundP (IsThashQuery core)
      q.thash

/-- **The decomposition theorem for `scheme`, as a proposition**: for every fixed
instantiation `f` of the scheme's hash functions, the decomposition holds with the scheme's hash
oracles answered by `f` and the argument's oracle a random oracle. Proved in
`SphincsG.SW.Proof.Main` (`security`). -/
def SecurityStatementSW [Nonempty Pf]
    (arg : NIArg (romSpec core) aSpec (GrindStatement gp core) Pf) : Prop :=
  ∀ f : HashFns core, DecompositionSW core aSpec arg (fullCache core f)

end statements

end SphincsG.SW
