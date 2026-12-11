import SaariVerification.FiniteTriangleGaugeDimension

/-!
The constant outer separation and the varying affine end separation
bound the residue curve dimension for the alternating path.
-/

namespace SaariVerification

open Polynomial IntermediateField

universe u

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 4500000 in
/-- A constant circular separation determines the rotation over the
original curve and the differential constants. In either circular
orientation an affine separation in the other column then determines
a positive power of the time unit. -/
theorem finite_two_gauge_residue_trdeg_le_one {k A : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (reverseRotation : Bool)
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
    ∀ (u : Lˣ) (m : ℕ), (u : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    let r₀ := i₂ (ρ₁ (algebraMap A[X] B X))
    let r := if reverseRotation then r₀⁻¹ else r₀
    ∀ (w₀ p₀ : IsLocalRing.ResidueField A), w₀ ≠ 0 → d₂ (r * ι w₀) = 0 →
    0 < m → d₂ (r⁻¹ * ι p₀) ≠ 0 → d₂ (d₂ (r⁻¹ * ι p₀)) = 0 →
    Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  intro B L K F ρ₁ ρ₂ j₁ j₂ i₁ i₂ ι D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ u m hUnit hD₂
    r₀ r w₀ p₀ hw₀ hRotation hm hMove hAffine
  let s := ρ₂ (u : L)
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hs : s ≠ 0 := (u.map ρ₂.toMonoidHom).ne_zero
  let δ : Derivation k F F := (s ^ m)⁻¹ • d₂
  have hAct (a : F) : d₂ a = s ^ m * δ a := by
    change d₂ a = s ^ m * ((s ^ m)⁻¹ * d₂ a)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), one_mul]
  have hBase (a : IsLocalRing.ResidueField A) : d₁ (i₁ a) = i₁ (d₀ a) := by
    have he := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun x => (hD₁ x).trans (one_mul _).symm) a
    simpa only [map_one, one_mul] using he
  have hCoeff (a : K) : d₂ (i₂ a) = s ^ m * i₂ (d₁ a) := by
    have he := local_polynomial_residue_derivation_compatible D₁ d₁ hd₁ D₂ d₂ ((u : L) ^ m)
      hd₂ hD₂ a
    simpa only [map_pow] using he
  have hRestrict (a : IsLocalRing.ResidueField A) : δ (ι a) = ι (d₀ a) := by
    apply mul_left_cancel₀ (pow_ne_zero m hs)
    rw [← hAct]
    change d₂ (i₂ (i₁ a)) = s ^ m * i₂ (i₁ (d₀ a))
    rw [hCoeff, hBase]
  refine triangle_gauged_residue_trdeg_le_one_of_time_algebraic ι d₀ d₂ δ hRestrict t ht hDim
    r s hs m hAct w₀ hw₀ hRotation ?_ ?_
  · intro C G hRot hConst hStable
    let M := adjoin (derivationConstantSubfield d₂) (Set.range ι)
    have hp₀ : ι p₀ ∈ M := subset_adjoin _ _ ⟨p₀, rfl⟩
    have hp : r⁻¹ * ι p₀ ∈ M := M.mul_mem (M.inv_mem hRot) hp₀
    exact affine_triangle_time_unit_isAlgebraic d₂ M.toSubfield hConst s (r⁻¹ * ι p₀)
      (δ (r⁻¹ * ι p₀)) m hm (hStable _ hp) (hAct _) hMove hAffine
  · intro C E hE hR hS
    apply top_unique
    intro x _
    have hFirst : r₀ ∈ E := by
      change (if reverseRotation then r₀⁻¹ else r₀) ∈ E at hR
      by_cases hRev : reverseRotation = true
      · rw [if_pos hRev] at hR
        have hInv : (r₀⁻¹)⁻¹ ∈ E.toSubfield := E.toSubfield.inv_mem hR
        exact (inv_inv r₀) ▸ hInv
      · rwa [if_neg hRev] at hR
    apply local_polynomial_two_residue_mem_of_generators (A := A) E.toSubfield hE hFirst _ x
    change ρ₂ (algebraMap B[X] L X) ∈ E
    rw [← hUnit]
    exact hS

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 4500000 in
/-- A constant separation in the first circular column determines the
rotation over the original curve and the differential constants. The
affine separation in the second column then determines a positive power
of the time unit over that same field. -/
theorem alternating_path_two_gauge_residue_trdeg_le_one {k A : Type u}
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
    ∀ (u : Lˣ) (m : ℕ), (u : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    let r := i₂ (ρ₁ (algebraMap A[X] B X))
    ∀ (w₀ p₀ : IsLocalRing.ResidueField A), w₀ ≠ 0 → d₂ (r * ι w₀) = 0 →
    0 < m → d₂ (r⁻¹ * ι p₀) ≠ 0 → d₂ (d₂ (r⁻¹ * ι p₀)) = 0 →
    Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  exact finite_two_gauge_residue_trdeg_le_one false D₀ d₀ hd₀ t ht hDim

end SaariVerification
