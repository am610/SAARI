import Saari.EqualMassDimTwo.DivisorExists

/-!
# Equal-Mass (`no_dim_two`): algebraic flow-box data at a tangential divisorial place

Interface between `Saari.EqualMassDimTwo.FlowBoxFinite` (which produces `FlowBoxData` from a tangential
`DivisorialPlace` with residue field of transcendence degree one) and `Saari.EqualMassDimTwo.FlowBoxTaylor`
(which turns `FlowBoxData` into the embedding `L → K((ξ))((z))` with `X = z^{-m} ∂_ξ`).
TeX: `saari_equal_mass.tex` Section 4.2, `sec:d2-coefficient-continuation`.
-/

namespace Saari.EqualMass

namespace DimTwoFlowBox

/-- **Algebraic flow-box data** for a derivation `X` of `L = Frac O` at a DVR `O ⊇ K`.

* `B ⊆ O` is a subalgebra stable under `G` and `Y` with a `K`-point `ρ` on the divisor
  (`ρ` kills `B ∩ 𝔪`), such that every element of `O` is `b / h` with `b, h ∈ B`, `h ∉ 𝔪`;
* `G = ϖ^m u X` is the normalised tangential derivation (`G 𝔪 ⊆ 𝔪`, `G ϖ = ϖ a`);
* `Y` is a transverse derivation (`ρ (Y ϖ) ≠ 0`);
* `hinj`: the Taylor expansion along `G` at `ρ` is injective on `B / (B ∩ 𝔪)` (the residue field
  has transcendence degree one and `G` is nonzero on it). -/
structure FlowBoxData (K : Type*) {O L : Type*} [Field K] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra K O] [Algebra K L] [Algebra O L]
    [IsScalarTower K O L] [IsFractionRing O L] (X : Derivation K L L) where
  B : Subalgebra K O
  G : Derivation K O O
  Y : Derivation K O O
  GB : Derivation K B B
  YB : Derivation K B B
  hGB : ∀ b : B, ((GB b : B) : O) = G (b : O)
  hYB : ∀ b : B, ((YB b : B) : O) = Y (b : O)
  ϖ : B
  hϖ : Irreducible (ϖ : O)
  a : B
  hGϖ : GB ϖ = ϖ * a
  m : ℤ
  u : B
  uinv : B
  hu : u * uinv = 1
  hGX : ∀ f : O, algebraMap O L (G f) =
    algebraMap O L (ϖ : O) ^ m * algebraMap O L (u : O) * X (algebraMap O L f)
  hGm : ∀ f ∈ IsLocalRing.maximalIdeal O, G f ∈ IsLocalRing.maximalIdeal O
  ρ : B →ₐ[K] K
  hρm : ∀ b : B, (b : O) ∈ IsLocalRing.maximalIdeal O → ρ b = 0
  hYϖ : ρ (YB ϖ) ≠ 0
  hEFT : ∀ x : O, ∃ b h : B, (h : O) ∉ IsLocalRing.maximalIdeal O ∧ (h : O) * x = (b : O)
  hinj : ∀ b : B, (b : O) ∉ IsLocalRing.maximalIdeal O → ∃ n : ℕ, ρ (GB^[n] b) ≠ 0

end DimTwoFlowBox

end Saari.EqualMass
