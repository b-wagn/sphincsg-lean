import SphincsG.Core.Params
import VCVio

/-!
# The ITSR-GRC bounds in the random-oracle model

The closed-form term that the random-oracle analysis of interleaved target-subset resilience
with grind, reset and counter (`Proof/`) produces. The random-oracle bound `romBound`
(`Bound.lean`) and the hardware-only corollary `SphincsG.HW.securityRom` (`HW/Statement.lean`,
through `romTerm`) read the tight form `itsrgrcBoundTight` at the adversary's query budget.

For an adversary with at most `q_B` boot (reset) queries, `q_S` signing (target) queries, `q_H`
queries to `H_msg` and `q_G` queries to `H^grind`, with `N := B (q_B + 1) + q_S` the number of
*presences* (FORS instances ever placed into the hardware state: `B` initially, `B` per boot,
one per signature) and `F := q_H + 1 + L q_S` the number of *candidates* (`H_msg` digests ever
drawn: the adversary's queries, its output, and the grinding attempts), the tight term is

  (q_H + 1) (1 + L q_S c_Y) · Σ_{θ=0}^{F} C(F,θ) (L q_S / (2^h |Y|))^θ ·
      Σ_{γ=0}^{N} C(N,γ) 2^{-hγ} (1 - 2^{-h})^{N-γ} (1 - (1 - 2^{-a})^{γ+θ})^k
    + C(q_S, 2) / |𝒲| + q_S q_G / (|𝒲| - q_G),        c_Y := 1 / (|Y| - (q_H + 1 + q_S)).

The `θ = 0` summand is the Hülsing–Kudinov ITSR bound with signatures replaced by presences,
and the leading factor is `q_H + 1` as in that bound, up to the factor `1 + L q_S c_Y` which
accounts for the digests of failed grinding attempts: such a digest can only be forged with if
the adversary guesses its (never revealed) randomizer. The summands `θ ≥ 1` account for
*landings*: a grinding attempt whose randomizer hits a pair the adversary has already hashed
turns that pair into a target, which can cover the leaves of candidates on its instance. Each
candidate lands on a given instance with probability `2^{-h}` and is turned into a target with
probability at most `L q_S / |Y|`; the sum is a union bound over the number `θ` of such
events, each acting as one more presence. The last two terms are the probabilities that two
signatures draw the same grind seed and that a grind query hits a signature's never revealed
seed. The term does not depend on the number of `T_ℓ` queries. It is proved in
`SphincsG.ITSR.ITSRGRC.Proof.Union` (`itsrgrc_rom_bound_tight`).

The first, non-tight form `itsrgrcBound` (leading factor `F` instead of `(q_H + 1)(1 + L q_S c_Y)`,
seed term `q_S (q_G + q_S) / |𝒲|`) is proved independently in `SphincsG.ITSR.ITSRGRC.Proof.RomBound`
(`itsrgrc_rom_bound`) and is not used by `romBound`.
-/

open ENNReal

namespace SphincsG.ITSR

/-- The binomial probability mass `C(N, γ) p^γ (1 - p)^(N - γ)`. -/
noncomputable def binomPMF (N γ : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (N.choose γ : ℝ≥0∞) * p ^ γ * (1 - p) ^ (N - γ)

/-- The covering probability with `θ` guaranteed extra presences: `E[(1 - (1 - pa)^(θ + X))^k]`
for `X ~ Bin(N, ph)`. A candidate whose instance has `X + θ` presences is covered if, in each of
its `k` trees, its leaf is among the at most `X + θ` uniform leaves revealed by targets on that
instance. -/
noncomputable def coverProbFrom (θ N k : ℕ) (ph pa : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ γ ∈ Finset.range (N + 1), binomPMF N γ ph * (1 - (1 - pa) ^ (θ + γ)) ^ k

/-- The covering probability `E[(1 - (1 - pa)^X)^k]` for `X ~ Bin(N, ph)`. -/
noncomputable def coverProb (N k : ℕ) (ph pa : ℝ≥0∞) : ℝ≥0∞ := coverProbFrom 0 N k ph pa

/-- The landing-corrected covering probability: `Σ_θ C(F, θ) x^θ coverProbFrom θ`, the union
bound over `θ` of the `F` future candidates landing on the instance and being turned into
targets (each with probability at most `x`). -/
noncomputable def landingCover (F : ℕ) (x : ℝ≥0∞) (N k : ℕ) (ph pa : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ θ ∈ Finset.range (F + 1), (F.choose θ : ℝ≥0∞) * x ^ θ * coverProbFrom θ N k ph pa

/-- The number of presences: instances ever placed into the prepared list, `B` initially, `B` per
reset, and one replacement per successful target query. -/
def presenceCount (B q₁ q₂ : ℕ) : ℕ := B * (q₁ + 1) + q₂

/-- The number of candidates: the adversary's `H_msg` queries, its output, and the grinding
attempts. -/
def candCount (L q₂ qH : ℕ) : ℕ := qH + 1 + L * q₂

/-- **The first (non-tight) ITSR-GRC bound in the random-oracle model** for the parameters `p` (hypertree height
`p.h`, FORS tree height `p.a`, `p.k` FORS trees), prepared-list size `B`, grind bound `L`, at most
`q₁` resets, `q₂` target queries, `qH` queries to `H_msg`, `qG` queries to `H^grind`, and
randomizer space of size `cardY` and seed space of size `cardW`. -/
noncomputable def itsrgrcBound (p : SLHDSA.Params) (B L q₁ q₂ qH qG : ℕ) (cardY cardW : ℕ) : ℝ≥0∞ :=
  (candCount L q₂ qH : ℝ≥0∞) *
      landingCover (candCount L q₂ qH)
        (((2 : ℝ≥0∞) ^ p.h)⁻¹ * ((L : ℝ≥0∞) * q₂ / (cardY : ℝ≥0∞)))
        (presenceCount B q₁ q₂) p.k ((2 : ℝ≥0∞) ^ p.h)⁻¹ ((2 : ℝ≥0∞) ^ p.a)⁻¹ +
    (q₂ : ℝ≥0∞) * (qG + q₂) / (cardW : ℝ≥0∞)

/-- **The ITSR-GRC bound in the random-oracle model** used by the security statement, proved by
the hidden-key analysis (`SphincsG.ITSR.ITSRGRC.Proof.Union`): the covering term is multiplied by
`(q_H + 1) (1 + L q₂ / (|Y| - (q_H + 1 + q₂)))` instead of by the number of candidates
`q_H + 1 + L q₂`, and the seed term is `C(q₂, 2) / |𝒲|` (two signatures' seeds collide) plus
`q_G q₂ / (|𝒲| - q_G)` (a grind query hits a signature's never revealed seed). -/
noncomputable def itsrgrcBoundTight (p : SLHDSA.Params) (B L q₁ q₂ qH qG : ℕ) (cardY cardW : ℕ) :
    ℝ≥0∞ :=
  ((qH + 1 : ℕ) : ℝ≥0∞) *
      (1 + (L : ℝ≥0∞) * q₂ * ((cardY : ℝ≥0∞) - ((qH + 1 + q₂ : ℕ) : ℝ≥0∞))⁻¹) *
      landingCover (candCount L q₂ qH)
        (((2 : ℝ≥0∞) ^ p.h)⁻¹ * ((L : ℝ≥0∞) * q₂ / (cardY : ℝ≥0∞)))
        (presenceCount B q₁ q₂) p.k ((2 : ℝ≥0∞) ^ p.h)⁻¹ ((2 : ℝ≥0∞) ^ p.a)⁻¹ +
    ((q₂.choose 2 : ℝ≥0∞) / (cardW : ℝ≥0∞) +
      (qG : ℝ≥0∞) * q₂ * ((cardW : ℝ≥0∞) - ((qG : ℕ) : ℝ≥0∞))⁻¹)

end SphincsG.ITSR
