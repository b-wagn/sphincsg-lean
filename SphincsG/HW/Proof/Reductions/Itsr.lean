import SphincsG.HW.Statements.Security
import SphincsG.HW.Proof.ITSR.Instantiation

/-!
# Reduction B₂: from the forgery game to ITSR-GRC

`itsrReduction A` is an ITSR-GRC adversary. It generates the SLH-DSA key pair itself, so it holds
`sk` and can produce every FORS and hypertree signature. What it cannot do is choose which FORS
instance a signature uses: that is decided by the game's target oracle, whose positional prepared
list `Prep` the reduction mirrors as its hardware state `hst` (`hst[i].inst = Prep[i]`).

* On `Boot` (including the forgery game's initial one), it calls `Reset`, receives the fresh
  list, and pre-signs every entry.
* On `SigUpd(m)`, it calls `Target(pk.seed, pk.root, m)`. On a hit `(R, y, i, I')` it signs the
  digest of `y` at the instance of slot `i`, returns `(R, σ_F, hst[i].htSig)`, and refills slot
  `i` with `I'` and its pre-signature. On `⊥` it returns `⊥` and leaves the state unchanged.
* All hash queries of `A` are forwarded unchanged.
* From `A`'s forgery `(m*, σ*)` it outputs the candidate `(σ*.R, (pk.seed, pk.root, m*))`.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG.Proof

open SphincsG SphincsG.Proof.ITSR

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

variable [DecidableEq core.PkSeed] [DecidableEq core.AdrsKey] [DecidableEq core.Y]
  [SampleableType core.SkSeed] [SampleableType core.SkPrf] [SampleableType core.PkSeed]
  [SampleableType core.Y] [SampleableType (Bytes gp.params.toParams.m)]

/-- The game oracles of the instantiated ITSR-GRC game. -/
abbrev itsrOracleSpec :=
  ITSRGRC.oracleSpec core.Y (HmsgInput core) (Bytes gp.params.toParams.m)
    (ForsInstance gp.params.toParams) gp.params.B

/-- The world of the ITSR-GRC adversary: the scheme's oracles plus `Reset` and `Target`. -/
abbrev itsrWorldSpec := romSpec core + itsrOracleSpec core

/-- Translate the hardware oracles into the ITSR-GRC oracles, keeping the hardware state aligned
with the game's prepared list. -/
def itsrTranslate (pk : PublicKeyCore core) (sk : SecretKeyCore core) :
    QueryImpl (hwSpec' core) (StateT (HwState gp core) (OracleComp (itsrWorldSpec core)))
  | .inl () => do
      let Prep ← StateT.lift (liftM ((romSpec core + itsrOracleSpec core).query (.inr (.inl ()))))
      let hst ← StateT.lift (embed core (itsrOracleSpec core) (prepareAll core sk Prep))
      set hst
      return hst
  | .inr msg => do
      let hst ← get
      -- a dead sample standing in for the signer's `Opt`; it keeps the simulation of the
      -- fresh-seed joint game syntactically exact
      let _Opt ← StateT.lift (embed core (itsrOracleSpec core) ($ᵗ core.Opt))
      let hit ← StateT.lift (liftM ((romSpec core + itsrOracleSpec core).query
        (.inr (.inr (pk.pkSeed, pk.pkRoot, msg)))))
      match hit with
      | none => return (none, hst)
      | some (R, y, i, I') =>
          let parts := splitDigest gp.params.toParams y
          let forsSig ← StateT.lift (embed core (itsrOracleSpec core)
            (forsSign core sk parts.forsInstance parts.md))
          let σ : SignatureCore gp.params.toParams core := ⟨R, forsSig, hst[i].htSig⟩
          let fresh ← StateT.lift (embed core (itsrOracleSpec core) (prepare core sk I'))
          set (hst.set i fresh)
          return (some σ, hst.set i fresh)

/-- **Reduction B₂**: the ITSR-GRC adversary. The game's initial prepared list `Prep₀` becomes
the initial hardware state by pre-signing its instances; every `Boot` of the forgery adversary
becomes a `Reset`. -/
noncomputable def itsrReduction (adv : WSHS.UnforgeableAdversary (romScheme core)) :
    ITSRGRC.Adversary (hmsgProblem core) gp.params.B gp.params.L where
  main Prep₀ := do
    let (pk, sk) ← embed core (itsrOracleSpec core) (keygen core)
    let hst₀ ← embed core (itsrOracleSpec core) (prepareAll core sk Prep₀)
    let ((msg, σ), _) ←
      (simulateQ (ambientImpl core (itsrOracleSpec core) (σ := HwState gp core) + itsrTranslate core pk sk)
        (adv.main pk hst₀)).run hst₀
    return (σ.randomness, (pk.pkSeed, pk.pkRoot, msg))

end SphincsG.Proof
