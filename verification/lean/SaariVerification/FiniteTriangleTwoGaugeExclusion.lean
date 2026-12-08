import SaariVerification.FiniteTriangleCenteredCurveCriterion
import SaariVerification.FiniteGaugeAffineModel
import SaariVerification.HorizontalTriangleGaugeDimension
import SaariVerification.LocalPowerDivision

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 7800000 in
/-- The two local polynomial gauges supply the curve bound and affine
model required to exclude the isolated horizontal nontrue triangle. -/
theorem finite_nontrue_triangle_false_after_local_gauges {k A B₀ H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)] [Field H] [Algebra k H]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t : IsLocalRing.ResidueField A) (ht : d₀ t ≠ 0)
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (m : ℕ) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let K₁ := IsLocalRing.ResidueField B
    let K₂ := IsLocalRing.ResidueField L
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let j := j₂.comp j₁
    let R := j₂ (algebraMap A[X] B Polynomial.X)
    ∀ (D₁ : Derivation k B B) (d₁ : Derivation k K₁ K₁)
      (D₂ : Derivation k L L) (d₂ : Derivation k K₂ K₂) (Dtime : Derivation k H H)
      (f : L →ₐ[k] H) (u : Lˣ),
    let Z := j z * (u : L)
    Function.Injective f →
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) →
    (u : L) = algebraMap B[X] L Polynomial.X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ (j₁ c) * (u : L))) →
    D₂ Z = 0 → (∀ a, f (D₂ a) = f Z ^ m * Dtime (f a)) →
    ∀ (X₀ Y₀ : Fin 4 → A) (r₀ : Fin 3 → A) (P Q : Fin 4 → L)
      (e : Fin 3 → Lˣ) (W : Fin 4 → Fin 4 → H),
    (∀ i, P i = R * j (X₀ i)) → (∀ i, R * Q i = j (Y₀ i)) →
    (∑ i, P i) = 0 → (∑ i, Q i) = 0 →
    (∀ i, j (r₀ i) ≠ 0) → (∀ i, ρ₂ (j (r₀ i)) = 0) →
    (∀ i l : Fin 3, i ≠ l → IsUnit (P i.succ - P l.succ)) →
    (∀ i, j (r₀ i) ^ 2 = triangleEdgeProduct (P ∘ Fin.succ) (Q ∘ Fin.succ) i) →
    (∀ i : Fin 3, (e i : L) ^ 2 = (P 0 - P i.succ) * (Q 0 - Q i.succ)) →
    (∃ i, d₂ (ρ₂ (e i : L)) ≠ 0) →
    (∀ i l, W i l = W l i) → (∀ i : Fin 3, W 0 i.succ = (f (e i : L))⁻¹) →
    W (Fin.succ 0) (Fin.succ 1) = (f (j (r₀ 0)))⁻¹ →
    W (Fin.succ 1) (Fin.succ 2) = (f (j (r₀ 1)))⁻¹ →
    W (Fin.succ 2) (Fin.succ 0) = (f (j (r₀ 2)))⁻¹ →
    (∀ i, Dtime (Dtime (f (P i))) = ∑ l, (f (P l) - f (P i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Q i))) = ∑ l, (f (Q l) - f (Q i)) * W i l ^ 3) →
    ∀ (I J U : k), I ≠ 0 →
    (∑ i, f (P i) * f (Q i)) = algebraMap k H I →
    (∑ i, (f (P i) * Dtime (f (Q i)) - Dtime (f (P i)) * f (Q i))) = algebraMap k H J →
    (∑ i, Dtime (f (P i)) * Dtime (f (Q i))) = algebraMap k H U →
    (∑ i, (f (j (r₀ i)))⁻¹) + (∑ i, (f (e i : L))⁻¹) = algebraMap k H U → False := by
  intro B L K₁ K₂ ρ₁ ρ₂ j₁ j₂ j R D₁ d₁ D₂ d₂ Dtime f u Z hf hd₁ hD₁ hd₂ hUnit hD₂ hLog hZ hD
    X₀ Y₀ r₀ P Q e W hP hQ hSumP hSumQ hNonzero hZero hLarge hLength hExterior hVar
    hSym hExt h01 h12 h20 hForceP hForceQ I J U hI hInertia hAngular hKinetic hPotential
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  obtain ⟨hL, hz₂⟩ := local_polynomial_discreteValuationRing hz₁
  letI : IsDiscreteValuationRing L := hL
  have hSpan : IsLocalRing.maximalIdeal L = Ideal.span {Z} := by
    change IsLocalRing.maximalIdeal L = Ideal.span {j (z : A) * (u : L)}
    rw [Ideal.span_singleton_mul_right_unit u.isUnit]
    exact hz₂.maximalIdeal_eq
  have hUniform : Irreducible Z :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (mul_ne_zero hz₂.ne_zero u.ne_zero) hSpan
  obtain ⟨B', hFinite, hFraction⟩ :=
    local_polynomial_two_residue_has_affine_model (k := k) (A := A) (B₀ := B₀)
  letI : Algebra.FiniteType k B' := hFinite
  letI : IsFractionRing B' K₂ := hFraction
  refine finite_nontrue_triangle_horizontal_circular_false_of_curve_criterion (B := B')
    f hf Dtime D₂ d₂ hd₂ hUniform hZ m hD P Q hSumP hSumQ (j ∘ r₀) hNonzero hZero hLarge hLength
    e hExterior hVar W hSym hExt h01 h12 h20 hForceP hForceQ I J U hI hInertia hAngular hKinetic hPotential ?_
  intro aρ a b n v x y β x' y' hn hOrder hOuter hConstant hr hx hy hCenterX hCenterY hSq hU hT hFX hFY hVarX
  let a₀ := algebraMap k A (3 : k)⁻¹ * X₀ 0
  let b₀ := algebraMap k A (3 : k)⁻¹ * Y₀ 0
  let ρ₀ := IsLocalRing.residue A
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  let ι := i₂.comp i₁
  let s := ρ₂ (u : L)
  let r := ρ₂ R
  have hj₁ : Function.Injective j₁ := (IsLocalization.injective B
    (polynomialResidueIdeal A).primeCompl_le_nonZeroDivisors).comp Polynomial.C_injective
  have hj₂ : Function.Injective j₂ := (IsLocalization.injective L
    (polynomialResidueIdeal B).primeCompl_le_nonZeroDivisors).comp Polynomial.C_injective
  have hι (v : A) : ρ₂ (j v) = ι (ρ₀ v) := rfl
  have hGround (a : k) : j (algebraMap k A a) = algebraMap k L a := rfl
  have hDiv (p : ℕ) (a : A) (b : L) (he : j a = j z ^ p * b) : ∃ c : A, j c = b :=
    lies_in_range_of_uniformizer_power_mul j (hj₂.comp hj₁)
      (fun v => (local_polynomial_residue_C_eq_zero (j₁ v)).trans (local_polynomial_residue_C_eq_zero v))
      hz p a b he
  have hR : IsUnit R := IsUnit.map j₂ ((local_polynomial_isUnit_iff (Polynomial.X : A[X])).mpr
    (by rw [Polynomial.map_X]; exact Polynomial.X_ne_zero))
  have hR₀ : r ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hR
  have ha : a = R * j a₀ := by
    change algebraMap k L (3 : k)⁻¹ * P 0 = _
    rw [hP, show j a₀ = algebraMap k L (3 : k)⁻¹ * j (X₀ 0) by rw [show a₀ = _ from rfl, map_mul, hGround]]
    rw [mul_left_comm]
  have hb : R * b = j b₀ := by
    change R * (algebraMap k L (3 : k)⁻¹ * Q 0) = _
    rw [mul_left_comm, hQ, show b₀ = _ from rfl, map_mul, hGround]
  have hRotation : ρ₂ a = r * ι (ρ₀ a₀) := by rw [ha, map_mul, hι]
  have hRotConst : d₂ (r * ι (ρ₀ a₀)) = 0 := (congrArg d₂ hRotation).symm.trans hConstant
  have hOuter₀ : ρ₀ a₀ ≠ 0 := by
    intro he
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hOuter)
      (by rw [hRotation, he, map_zero, mul_zero])
  have hLeadX (i : Fin 3) : ρ₂ (x i) = r * ι (ρ₀ (X₀ i.succ + a₀)) := by
    have he : x i = R * j (X₀ i.succ + a₀) := by rw [hx, hP, ha, map_add, mul_add]
    rw [he, map_mul, hι]
  have hLeadY (i : Fin 3) : ∃ b₀' : A, s ^ (2 * n) * ρ₂ (y i) = r⁻¹ * ι (ρ₀ b₀') := by
    have he : j (Y₀ i.succ + b₀) = j z ^ (2 * n) * (R * ((u : L) ^ (2 * n) * y i)) := by
      rw [map_add, ← hQ, ← hb, ← mul_add, ← hy]
      change R * ((j z * (u : L)) ^ (2 * n) * y i) = _
      rw [mul_pow]
      ring
    obtain ⟨b₀', hb₀'⟩ := hDiv _ _ _ he
    refine ⟨b₀', ?_⟩
    have h := congrArg ρ₂ hb₀'
    simp only [hι, map_mul, map_pow] at h
    apply mul_left_cancel₀ hR₀
    rw [← mul_assoc r r⁻¹, mul_inv_cancel₀ hR₀, one_mul]
    exact h.symm
  choose y₀ hLeadY using hLeadY
  have hLen : j (r₀ 0) = j z ^ n * ((u : L) ^ n * (v 0 : L)) := by
    have he := hr 0
    change j (r₀ 0) = (j z * (u : L)) ^ n * (v 0 : L) at he
    simpa only [mul_pow, mul_assoc] using he
  obtain ⟨v₀, hv₀⟩ := hDiv _ _ _ hLen
  have hLeadLen : s ^ n * ρ₂ (v 0 : L) = ι (ρ₀ v₀) := by
    have he := congrArg ρ₂ hv₀
    simpa only [hι, map_mul, map_pow, s] using he.symm
  exact horizontal_triangle_two_gauge_residue_trdeg_le_one D₀ d₀ hd₀ t ht hDim D₁ d₁ D₂ d₂
    hd₁ hD₁ hd₂ u (j₁ c) m n hUnit hD₂ hLog ⟨ρ₀ c, rfl⟩
    (ρ₀ a₀) (ρ₀ v₀) (fun i => ρ₀ (X₀ i.succ + a₀)) (ρ₀ ∘ y₀) β x' y'
    hn hOrder hOuter₀ hRotConst hLeadX hLeadY hLeadLen
    (fun i => (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (v i).isUnit)
    hCenterX hCenterY hSq hU hT hFX hFY hVarX

end SaariVerification
