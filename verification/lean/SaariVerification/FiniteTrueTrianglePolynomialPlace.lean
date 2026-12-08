import SaariVerification.FiniteTrueTriangleExterior
import SaariVerification.FiniteTriangleCriticalNormalizedPole

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- The leading internal squares and the two distinct exterior squares
in the affine parameter given by the varying internal separation. -/
noncomputable def trueTrianglePlaceRadicands {k : Type*} [Field k] (a b scale slope intercept : k) : Fin 4 → k[X] :=
  let large := C slope * X + C intercept
  ![C scale * X * large, -(X * large), C b * (C a + C (1 / 3) * X), C b * (C a - C (2 / 3) * X)]

set_option maxHeartbeats 2900000 in
/-- Select an exterior zero away from the internal roots. The third
body's zero is preferred, and the true pair's zero remains available
when the internal affine factor vanishes at that third-body zero. -/
theorem finite_true_triangle_exterior_root_selection {k : Type*} [Field k] [CharZero k]
    (a b scale slope intercept : k) (ha : a ≠ 0) (hb : b ≠ 0) (hs : scale ≠ 0)
    (hLine : slope ≠ 0 ∨ intercept ≠ 0) :
    let r := trueTrianglePlaceRadicands a b scale slope intercept
    ∃ (ξ : k) (i : Fin 4), (i = 2 ∨ i = 3) ∧ (r i).eval ξ = 0 ∧
      (∀ j, j ≠ i → (r j).eval ξ ≠ 0) ∧ (ξ = -3 * a ∨ ξ = 3 * a / 2) := by
  intro r
  let first := -3 * a
  let third := 3 * a / 2
  obtain ⟨hf, ht, _, hFZero, hFUnit, hTZero, hTUnit, hOther⟩ :=
    finite_true_triangle_exterior_targets a slope intercept ha hLine
  have hEval₀ (ξ : k) : (r 0).eval ξ = scale * ξ * (slope * ξ + intercept) := by
    change (C scale * X * (C slope * X + C intercept)).eval ξ = _
    simp
  have hEval₁ (ξ : k) : (r 1).eval ξ = -(ξ * (slope * ξ + intercept)) := by
    change (-(X * (C slope * X + C intercept))).eval ξ = _
    simp
  have hEval₂ (ξ : k) : (r 2).eval ξ = b * (a + ξ / 3) := by
    change (C b * (C a + C (1 / 3) * X)).eval ξ = _
    simp only [eval_mul, eval_C, eval_add, eval_X]
    ring
  have hEval₃ (ξ : k) : (r 3).eval ξ = b * (a - 2 * ξ / 3) := by
    change (C b * (C a - C (2 / 3) * X)).eval ξ = _
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    ring
  by_cases hT : slope * third + intercept = 0
  · have hF : slope * first + intercept ≠ 0 := hOther hT
    refine ⟨first, 2, Or.inl rfl, ?_, ?_, Or.inl rfl⟩
    · rw [hEval₂, hFZero, mul_zero]
    · intro j hj
      fin_cases j
      · exact (hEval₀ first).trans_ne (mul_ne_zero (mul_ne_zero hs hf) hF)
      · exact (hEval₁ first).trans_ne (neg_ne_zero.mpr (mul_ne_zero hf hF))
      · exact (hj rfl).elim
      · exact (hEval₃ first).trans_ne (mul_ne_zero hb hFUnit)
  · refine ⟨third, 3, Or.inr rfl, ?_, ?_, Or.inr rfl⟩
    · rw [hEval₃, hTZero, mul_zero]
    · intro j hj
      fin_cases j
      · exact (hEval₀ third).trans_ne (mul_ne_zero (mul_ne_zero hs ht) hT)
      · exact (hEval₁ third).trans_ne (neg_ne_zero.mpr (mul_ne_zero ht hT))
      · exact (hEval₂ third).trans_ne (mul_ne_zero hb hTUnit)
      · exact (hj rfl).elim

set_option maxHeartbeats 3800000 in
/-- In a finite extension carrying the signed lengths, the selected
exterior zero gives a normalized place where the divided internal
lengths are units and the selected exterior length vanishes. -/
theorem finite_true_triangle_exterior_polynomial_place {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F]
    (a b scale slope intercept : k) (ha : a ≠ 0) (hb : b ≠ 0) (hs : scale ≠ 0)
    (hLine : slope ≠ 0 ∨ intercept ≠ 0) (r : Fin 4 → F) (hNonzero : ∀ j, r j ≠ 0)
    (hSq : ∀ j, r j ^ 2 = algebraMap k[X] F (trueTrianglePlaceRadicands a b scale slope intercept j)) :
    let C := integralClosure k[X] F
    ∃ (ξ : k) (i : Fin 4), (i = 2 ∨ i = 3) ∧ (ξ = -3 * a ∨ ξ = 3 * a / 2) ∧
      ∃ (p : Ideal C) (_hp : p.IsPrime),
        p.under k[X] = RingHom.ker (evalRingHom ξ) ∧ IsDiscreteValuationRing (Localization.AtPrime p) ∧
        ∃ (f : Localization.AtPrime p →+* F) (lift : Fin 4 → Localization.AtPrime p), Function.Injective f ∧
          (∀ c : C, f (algebraMap C _ c) = algebraMap C F c) ∧ (∀ j, f (lift j) = r j) ∧
          ¬IsUnit (lift i) ∧ (∀ j, j ≠ i → IsUnit (lift j)) ∧ (∑ j, (r j)⁻¹) ∉ f.range := by
  intro C
  let sq := trueTrianglePlaceRadicands a b scale slope intercept
  obtain ⟨ξ, i, hWhich, hZero, hOther, hTarget⟩ :=
    finite_true_triangle_exterior_root_selection a b scale slope intercept ha hb hs hLine
  have hSquares (j : Fin 4) : r j ^ 2 = algebraMap k[X] F (sq j) / algebraMap k[X] F 1 := by
    rw [map_one, div_one]
    exact hSq j
  have hPlace := signed_reciprocal_pole_at_normalized_parameter r 1 sq i (hNonzero i) hSquares
    ξ (by simp) hZero hOther
  exact ⟨ξ, i, hWhich, hTarget, hPlace⟩

/-- At the selected exterior place, the leading exterior potential
has a pole unless the two true bodies' signed exterior lengths are
opposites at their common exterior zero. -/
theorem finite_true_triangle_leading_exterior_pole_or_cancellation {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (u v : A) (hu : u ≠ 0) (hv : v ≠ 0) (other : F)
    (hSquare : other ^ 2 = f u ^ 2)
    (hPlace : (¬ IsUnit u ∧ IsUnit v) ∨ (IsUnit u ∧ ¬ IsUnit v)) :
    (f u)⁻¹ + other⁻¹ + (f v)⁻¹ ∉ f.toRingHom.range ∨ (¬ IsUnit u ∧ other = -f u) := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hUnitInv {x : A} (h : IsUnit x) : (f x)⁻¹ ∈ f.toRingHom.range := by
    refine ⟨(↑h.unit⁻¹ : A), ?_⟩
    change f (↑h.unit⁻¹ : A) = (f x)⁻¹
    rw [map_units_inv, h.unit_spec]
  have hNonunitInv {x : A} (hx : x ≠ 0) (h : ¬ IsUnit x) : (f x)⁻¹ ∉ f.toRingHom.range := by
    rintro ⟨y, hy⟩
    change f y = (f x)⁻¹ at hy
    have hxF : f x ≠ 0 := (map_ne_zero_iff f hf).mpr hx
    have he : x * y = 1 := hf (by rw [map_mul, hy, mul_inv_cancel₀ hxF, map_one])
    exact h ⟨⟨x, y, he, (mul_comm _ _).trans he⟩, rfl⟩
  have hProduct : (other - f u) * (other + f u) = 0 := by linear_combination hSquare
  have hSign : other = f u ∨ other = -f u :=
    (mul_eq_zero.mp hProduct).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hPlace with ⟨huBad, hvUnit⟩ | ⟨huUnit, hvBad⟩
  · rcases hSign with hSame | hOpp
    · left
      intro h
      have hSum : (f u)⁻¹ + other⁻¹ + (f v)⁻¹ = 2 * (f u)⁻¹ + (f v)⁻¹ := by rw [hSame]; ring
      rw [hSum] at h
      have hTwice := f.toRingHom.range.sub_mem h (hUnitInv hvUnit)
      rw [add_sub_cancel_right] at hTwice
      have hHalf : (2 : F)⁻¹ ∈ f.toRingHom.range := by
        refine ⟨algebraMap k A (2 : k)⁻¹, ?_⟩
        change f (algebraMap k A (2 : k)⁻¹) = (2 : F)⁻¹
        rw [f.commutes, map_inv₀, map_ofNat]
      have hInv := f.toRingHom.range.mul_mem hHalf hTwice
      rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : F) ≠ 0), one_mul] at hInv
      exact hNonunitInv hu huBad hInv
    · exact Or.inr ⟨huBad, hOpp⟩
  · left
    intro h
    have h₀ := hUnitInv huUnit
    have h₁ : other⁻¹ ∈ f.toRingHom.range := by
      rcases hSign with he | he
      · exact he.symm ▸ h₀
      · rw [he, inv_neg]
        exact f.toRingHom.range.neg_mem h₀
    have hRest := f.toRingHom.range.sub_mem h (f.toRingHom.range.add_mem h₀ h₁)
    rw [add_sub_cancel_left] at hRest
    exact hNonunitInv hv hvBad hRest

end SaariVerification
