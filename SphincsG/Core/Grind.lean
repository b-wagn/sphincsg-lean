import SphincsG.Core.Oracles

/-!
# Hash-only grinding over a list of instances

The grinding procedure of SPHINCS-G on the data that matters for the hash analysis: a list `Is` of
`B` FORS instances (the prepared list without its hypertree signatures), a public key, a message
and a grind seed `W`. `grindStep` derives the randomizer `R := H^grind(W, ctr)` and the digest
`H_msg(R, pk.seed, pk.root, m)` and looks the selected instance up in `Is`; `grindFrom` tries
counters `ctr, ctr + 1, …` for at most `fuel` attempts; `grind` starts at `0` with the scheme's
bound `L`. The software of the software-assisted scheme runs exactly this procedure, and the
ITSR-GRCS random-oracle proof relates the game's grind to it.
-/

open OracleComp OracleSpec SLHDSA

namespace SphincsG

variable {gp : ValidatedParams} (core : CorePrimitives gp.params.toParams) [GrindSeed core]

/-- The prepared instances of a hardware state, without the hypertree signatures. -/
abbrev Instances (gp : ValidatedParams) : Type :=
  Vector (ForsInstance gp.params.toParams) gp.params.B

/-- The first slot of an instance list holding instance `I`, if any. -/
def Instances.findSlot (Is : Instances gp) (I : ForsInstance gp.params.toParams) :
    Option (Fin gp.params.B) :=
  Is.findFinIdx? fun J => decide (J = I)

section grinding

variable {m : Type → Type} [Monad m]
  [HasQuery (publicHashSpec core) m] [HasQuery (grindSpec core) m]

/-- One grinding attempt at counter `ctr` over an instance list: `R := H^grind(W, ctr)`, the
digest `H_msg(R, pk.seed, pk.root, m)`, and the slot of the selected instance. -/
def grindStep (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte) (W : core.W)
    (ctr : ℕ) : m (core.Y × Bytes gp.params.toParams.m × Option (Fin gp.params.B)) := do
  let R ← hgrind core W ctr
  let digest ← PublicHash.hmsg core R pk.pkSeed pk.pkRoot msg
  return (R, digest, Is.findSlot (splitDigest gp.params.toParams digest).forsInstance)

/-- Grind from counter `ctr` for at most `fuel` attempts, returning the first hit as
`(ctr, slot, R, digest)`. -/
def grindFrom (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte) (W : core.W) :
    (ctr fuel : ℕ) →
      m (Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let (R, digest, slot?) ← grindStep core pk Is msg W ctr
      match slot? with
      | some i => return some (ctr, i, R, digest)
      | none => grindFrom pk Is msg W (ctr + 1) fuel

/-- The software's grind: counters `0, …, L - 1`, returning the first hit with its counter. -/
def grind (pk : PublicKeyCore core) (Is : Instances gp) (msg : List Byte) (W : core.W) :
    m (Option (ℕ × Fin gp.params.B × core.Y × Bytes gp.params.toParams.m)) :=
  grindFrom core pk Is msg W 0 gp.params.L

end grinding

end SphincsG
