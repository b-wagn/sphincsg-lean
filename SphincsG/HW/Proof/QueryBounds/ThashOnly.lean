import SphincsG.HW.Statements.Security

/-!
# The SLH-DSA subroutines only query the tweakable hash

The reductions run the scheme's SLH-DSA subroutines (key generation, `HTSign`, `FORSSign`).
To account for their random-oracle queries we show that these subroutines never query `H_msg`
or `H^grind`: every hash call they make is a `T_ℓ` (`thash`) query.

The proof does not inspect the subroutines. VCVio defines each of them as a callback-parametric
program (`…With`) instantiated with the public-hash callbacks `f`, `h`, `T_l`, and proves that
monad morphisms commute with the `…With` programs given the callbacks' images. We instantiate the
callbacks in the free monad over a `thash`-only oracle and push the program into the scheme's
world along the evident inclusion; the image of the inclusion only contains `thash` queries.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.Proof

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-! ### The `thash`-only world and its inclusion -/

/-- The `thash`-only oracle specification. -/
abbrev thashSpec : OracleSpec (core.PkSeed × core.AdrsKey × List core.Y) :=
  (core.PkSeed × core.AdrsKey × List core.Y) →ₒ core.Y

/-- Inclusion of `thash` queries into the scheme's world. -/
def thashLift : QueryImpl (thashSpec core) (OracleComp (romSpec core)) :=
  fun t => liftM ((romSpec core).query (.inr (.inl (.thash t.1 t.2.1 t.2.2))))

/-- The inclusion as a monad morphism. -/
noncomputable abbrev thashHom : OracleComp (thashSpec core) →ᵐ OracleComp (romSpec core) :=
  simulateQ' (thashLift core)

/-- The callbacks `f`, `h`, `T_l` in the `thash`-only world. -/
def tF (pk : core.PkSeed) (a : Adrs) (y : core.Y) : OracleComp (thashSpec core) core.Y :=
  liftM ((thashSpec core).query (pk, core.adrsToKey a, [y]))

def tH (pk : core.PkSeed) (a : Adrs) (l r : core.Y) : OracleComp (thashSpec core) core.Y :=
  liftM ((thashSpec core).query (pk, core.adrsToKey a, [l, r]))

def tTl (pk : core.PkSeed) (a : Adrs) (ys : List core.Y) : OracleComp (thashSpec core) core.Y :=
  liftM ((thashSpec core).query (pk, core.adrsToKey a, ys))

theorem thashHom_tF (pk : core.PkSeed) (a : Adrs) (y : core.Y) :
    thashHom core (tF core pk a y) = PublicHash.f core pk a y := by
  simp only [tF, simulateQ_spec_query]
  rfl

theorem thashHom_tH (pk : core.PkSeed) (a : Adrs) (l r : core.Y) :
    thashHom core (tH core pk a l r) = PublicHash.h core pk a l r := by
  simp only [tH, simulateQ_spec_query]
  rfl

theorem thashHom_tTl (pk : core.PkSeed) (a : Adrs) (ys : List core.Y) :
    thashHom core (tTl core pk a ys) = PublicHash.tl core pk a ys := by
  simp only [tTl, simulateQ_spec_query]
  rfl

/-- The image of the inclusion makes no query at an index where `P` fails on all `thash`
indices. -/
theorem thashHom_isQueryBoundP_zero (P : (romSpec core).Domain → Prop) [DecidablePred P]
    (hP : ∀ pk k ys, ¬ P (.inr (.inl (.thash pk k ys)))) {α : Type}
    (x : OracleComp (thashSpec core) α) : IsQueryBoundP (thashHom core x) P 0 := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, thashLift]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (hP _ _ _), fun u => ?_⟩
      simpa [hP] using ih u

/-! ### The subroutines are images of `thash`-only programs -/

theorem forsSignM_eq (md : List Byte) (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    (forsSignM core md sk pk adrs : OracleComp (romSpec core) _) =
      thashHom core (forsSignWith core (tF core pk) (tH core pk) md sk pk adrs) := by
  rw [forsSignWith_natural (thashHom core) core (tF core pk) (PublicHash.f core pk) (tH core pk)
    (PublicHash.h core pk) (thashHom_tF core pk) (thashHom_tH core pk)]
  rfl

theorem forsPkGenM_eq (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    (forsPkGenM core sk pk adrs : OracleComp (romSpec core) _) =
      thashHom core (forsPkGenWith core (tF core pk) (tH core pk) (tTl core pk) sk pk adrs) := by
  rw [forsPkGenWith_natural (thashHom core) core (tF core pk) (PublicHash.f core pk) (tH core pk)
    (PublicHash.h core pk) (tTl core pk) (PublicHash.tl core pk) (thashHom_tF core pk)
    (thashHom_tH core pk) (thashHom_tTl core pk)]
  rfl

theorem rootM_eq (sk : core.SkSeed) (pk : core.PkSeed) :
    (GeneralHypertree.rootM gp.slh core sk pk : OracleComp (romSpec core) _) =
      thashHom core (GeneralHypertree.rootWith gp.slh core (tF core pk) (tTl core pk) (tH core pk)
        sk pk) := by
  unfold GeneralHypertree.rootWith
  rw [xmssRootWith_natural (thashHom core) core (tF core pk) (PublicHash.f core pk) (tTl core pk)
    (PublicHash.tl core pk) (tH core pk) (PublicHash.h core pk) (thashHom_tF core pk)
    (thashHom_tTl core pk) (thashHom_tH core pk)]
  rfl

omit [GrindSeed core] in
/-- Monad morphisms commute with the general hypertree's structural signing loop. -/
theorem signFromPositionWith_natural {m n : Type → Type} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (F : m →ᵐ n)
    (hashm : Adrs → core.Y → m core.Y) (hashn : Adrs → core.Y → n core.Y)
    (compressm : Adrs → List core.Y → m core.Y) (compressn : Adrs → List core.Y → n core.Y)
    (nodeHashm : Adrs → core.Y → core.Y → m core.Y) (nodeHashn : Adrs → core.Y → core.Y → n core.Y)
    (hhash : ∀ a y, F (hashm a y) = hashn a y)
    (hcompress : ∀ a ys, F (compressm a ys) = compressn a ys)
    (hnode : ∀ a l r, F (nodeHashm a l r) = nodeHashn a l r)
    (sk : core.SkSeed) (pk : core.PkSeed) (recoverFinal : Bool)
    (pos : LayerPosition gp.slh) (layers : ℕ)
    (hremaining : pos.layer.val + layers = gp.slh.params.d) (msg : core.Y) :
    F (GeneralHypertree.signFromPositionWith gp.slh core hashm compressm nodeHashm sk pk
        recoverFinal pos layers hremaining msg) =
      GeneralHypertree.signFromPositionWith gp.slh core hashn compressn nodeHashn sk pk
        recoverFinal pos layers hremaining msg := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos msg with
  | zero => simp [GeneralHypertree.signFromPositionWith]
  | one =>
      cases recoverFinal <;>
        simp [GeneralHypertree.signFromPositionWith, F.mmap_bind,xmssSignWith_natural F core hashm hashn compressm compressn nodeHashm nodeHashn hhash
            hcompress hnode,
          xmssPkFromSigWith_natural F core hashm hashn compressm compressn nodeHashm nodeHashn
            hhash hcompress hnode]
  | more layers _ ih =>
      simp [GeneralHypertree.signFromPositionWith, F.mmap_bind,xmssSignWith_natural F core hashm hashn compressm compressn nodeHashm nodeHashn hhash
          hcompress hnode,
        xmssPkFromSigWith_natural F core hashm hashn compressm compressn nodeHashm nodeHashn
          hhash hcompress hnode, ih]

theorem signM_eq (msg : core.Y) (sk : core.SkSeed) (pk : core.PkSeed)
    (parts : DigestParts gp.params.toParams) :
    (GeneralHypertree.signM gp.slh core msg sk pk parts : OracleComp (romSpec core) _) =
      thashHom core (GeneralHypertree.signWith gp.slh core (tF core pk) (tTl core pk) (tH core pk)
        msg sk pk parts) := by
  unfold GeneralHypertree.signWith
  rw [signFromPositionWith_natural core (thashHom core) (tF core pk) (PublicHash.f core pk)
    (tTl core pk) (PublicHash.tl core pk) (tH core pk) (PublicHash.h core pk) (thashHom_tF core pk)
    (thashHom_tTl core pk) (thashHom_tH core pk)]
  rfl

end SphincsG.Proof
