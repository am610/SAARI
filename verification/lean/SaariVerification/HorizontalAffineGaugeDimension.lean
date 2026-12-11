import SaariVerification.FiniteTriangleGaugeDimension

namespace SaariVerification

open Polynomial

universe u

set_option synthInstance.maxHeartbeats 190000 in
set_option maxHeartbeats 4200000 in
/-- A constant outer coordinate and a varying affine inner separation
keep the two-gauge residue field at curve dimension over its
differential constants. -/
theorem horizontal_affine_two_gauge_residue_trdeg_le_one {k A : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t : IsLocalRing.ResidueField A) (ht : d₀ t ≠ 0)
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let K := IsLocalRing.ResidueField B
    let F := IsLocalRing.ResidueField L
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
    let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
    let ι := i₂.comp i₁
    ∀ (D₁ : Derivation k B B) (d₁ : Derivation k K K)
      (D₂ : Derivation k L L) (d₂ : Derivation k F F),
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) →
    ∀ (u : Lˣ) (c : B) (m : ℕ),
    (u : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ c * (u : L))) →
    (∃ c₀ : IsLocalRing.ResidueField A, ρ₁ c = i₁ c₀) →
    let r := i₂ (ρ₁ (algebraMap A[X] B X))
    ∀ (w₀ h₀ : IsLocalRing.ResidueField A), w₀ ≠ 0 → d₂ (r * ι w₀) = 0 →
    0 < m → d₂ (r * ι h₀) ≠ 0 → d₂ (d₂ (r * ι h₀)) = 0 →
    Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  intro B L K F ρ₁ ρ₂ j₁ j₂ i₁ i₂ ι D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ u c m hUnit hD₂ hLog hBase
    r w₀ h₀ hw₀ hRotation hm hMove hAffine
  exact local_triangle_gauged_residue_trdeg_le_one D₀ d₀ hd₀ t ht hDim D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂
    u c m 0 hUnit hD₂ hLog w₀ h₀ 0 1 (r * ι h₀) 0 1 hw₀ one_ne_zero hRotation rfl
    (by simp) (by simp) (Or.inl ⟨hm, hMove, hAffine⟩) hBase

end SaariVerification
