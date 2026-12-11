import SaariVerification.FiniteTriangleAffineRatios
import SaariVerification.FiniteTriangleConstantRatios
import SaariVerification.FiniteTriangleCriticalPole

/-!
The affine leading equations give a simple exterior pole on the chart
whose parameter is the large circular edge.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem affine_triangle_target {k : Type*} [Field k]
    (w m b : k) (hw : w ≠ 0) (hLine : m ≠ 0 ∨ b ≠ 0)
    (p : Fin 3 → k) (hp : Function.Injective p) :
    ∃ i, p i ≠ 0 ∧ m * (-w / p i) + b ≠ 0 := by
  have hPair : ∃ (i j : Fin 3), i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0 := by
    have hOther (i j : Fin 3) (hij : i ≠ j) (hi : p i = 0) : p j ≠ 0 := by
      intro hj
      exact hij (hp (hi.trans hj.symm))
    by_cases h₀ : p 0 = 0
    · exact ⟨1, 2, by decide, hOther 0 1 (by decide) h₀, hOther 0 2 (by decide) h₀⟩
    by_cases h₁ : p 1 = 0
    · exact ⟨0, 2, by decide, h₀, hOther 1 2 (by decide) h₁⟩
    · exact ⟨0, 1, by decide, h₀, h₁⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hPair
  let t (i : Fin 3) := -w / p i
  have ht : t i ≠ t j := by
    intro h
    apply hij
    apply hp
    apply inv_injective
    apply mul_left_cancel₀ (neg_ne_zero.mpr hw)
    simpa only [t, div_eq_mul_inv] using h
  by_contra! h
  have hZero : m * (t i - t j) = 0 := by
    have hI := h i hi
    have hJ := h j hj
    change m * t i + b = 0 at hI
    change m * t j + b = 0 at hJ
    linear_combination hI - hJ
  have hm := (mul_eq_zero.mp hZero).resolve_right (sub_ne_zero.mpr ht)
  have hb := h i hi
  simp only [hm, zero_mul, zero_add] at hb
  exact hLine.elim (fun he => he hm) (fun he => he hb)

set_option maxHeartbeats 1400000 in
/-- Nonzero affine circular edges, with a varying large edge, select
an exterior pole place where the signed scale and large edge rate are units. -/
theorem affine_triangle_exterior_place_of_scalar_dynamics {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (h l u : F) (hu : u ≠ 0) (hSquare : u ^ 2 = h * l)
    (hh : D h ≠ 0) (hH : D (D h) = 0) (hL : D (D l) = 0) (hDim : Algebra.trdeg k F ≤ 1)
    (w : k) (hw : w ≠ 0) (p : Fin 3 → k) (hp : Function.Injective p)
    (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hGeom : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + h * algebraMap k F (p j))) :
    Nonempty (CriticalTriangleExteriorPlace D h l u r) := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hD : D ≠ 0 := by
    rintro rfl
    exact hh rfl
  have hl : l ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, mul_zero])
  obtain ⟨c, hc⟩ := derivation_constants_of_trdeg_le_one D hD hDim hH
  have hc₀ : c ≠ 0 := by
    intro he
    exact hh (by rw [← hc, he, map_zero])
  let slope := D l / D h
  have hSlope : D slope = 0 := by
    rw [show slope = D l / D h by rfl, D.leibniz_div_const _ _ hH, hL, smul_zero]
  obtain ⟨m, hm⟩ := derivation_constants_of_trdeg_le_one D hD hDim hSlope
  have hIntercept : D (l - slope * h) = 0 := by
    rw [map_sub, D.leibniz, hSlope, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hh).symm
  obtain ⟨b, hb⟩ := derivation_constants_of_trdeg_le_one D hD hDim hIntercept
  have hLine : l = algebraMap k F m * h + algebraMap k F b := by
    rw [hm, hb]
    ring
  have hNonzero : m ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    apply hl
    simp only [hLine, hz.1, hz.2, map_zero, zero_mul, add_zero]
  obtain ⟨i, hi, ht⟩ := affine_triangle_target w m b hw hNonzero p hp
  let a := -w / p i
  have hWedge : D (h * D l - D h * l) = 0 := by
    simp only [map_sub, D.leibniz, smul_eq_mul, hL, hH, zero_mul, mul_zero, zero_add,
      add_zero, mul_comm, sub_self]
  have hAt : CriticalTriangleSimpleTargetAt (X : k[X]) 1 a a := by
    unfold CriticalTriangleSimpleTargetAt
    simp
  have hUnitL : RationalUnitAt h a l := by
    rw [hLine]
    have he : aeval h (C m * X + C b) = algebraMap k F m * h + algebraMap k F b := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [← he]
    apply RationalUnitAt.polynomial
    simpa only [eval_add, eval_mul, eval_C, eval_X] using ht
  have hTime : RationalUnitAt h a (D h) := by
    rw [← hc]
    exact RationalUnitAt.constant c hc₀
  exact triangle_exterior_place_of_rational_chart (B := B) D h l u hu hSquare hWedge hDim
    w hw p hp r hr hGeom h X 1 hh (by simp) (by simp) i a hi hAt hUnitL hTime

set_option maxHeartbeats 2300000 in
/-- The strictly delayed internal force gives a common exterior place
with regular leading positions and velocities and unit signed lengths. -/
theorem affine_triangle_exterior_place_of_zero_acceleration {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0)
    (hForceX : ∀ i, D (D (x i)) = 0) (hForceY : ∀ i, D (D (y i)) = 0)
    (hVar : ∃ i, D (x i) ≠ 0)
    (w : k) (hw : w ≠ 0) (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hExterior : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + x j)) :
    let a := x 1 - x 0
    let b := y 1 - y 0
    ∃ P : CriticalTriangleExteriorPlace D a b (β 0) r,
      (∀ i, x i ∈ P.ring ∧ y i ∈ P.ring) ∧
      (∀ i, D (x i) ∈ P.ring ∧ D (y i) ∈ P.ring) ∧
      ∃ u : Fin 3 → P.ringˣ, ∀ i, ((u i : P.ring) : F) = β i := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  intro a b
  have hRatios := affine_accelerations_triangle_signed_length_ratios_constant (B := B)
    D hDim β x y hβ hSq hU hForceX hForceY hVar
  obtain ⟨ha, hb, hShapeX, hShapeY⟩ := triangle_divided_columns_of_constant_length_ratios D β x y (hβ 0)
    hSq hCenterX hCenterY (hRatios 1) (hRatios 2)
  obtain ⟨j, hj⟩ := hVar
  have hD : D ≠ 0 := by
    rintro rfl
    exact hj rfl
  have hShape (i : Fin 3) : ∃ p : k, algebraMap k F p = x i / a :=
    derivation_constants_of_trdeg_le_one D hD hDim (hShapeX i)
  choose p hp using hShape
  have hColumn (i : Fin 3) : x i = a * algebraMap k F (p i) := by
    rw [hp, mul_div_cancel₀ _ ha]
  have hInj : Function.Injective p := by
    intro i j he
    apply triangle_left_column_injective β x y hβ hSq
    rw [hColumn i, hColumn j, he]
  have hDa : D a ≠ 0 := by
    intro he
    apply hj
    rw [hColumn j, D.leibniz, D.map_algebraMap, he, smul_zero, smul_zero, add_zero]
  have hDDa : D (D a) = 0 := by simp only [a, map_sub, hForceX, sub_self]
  have hDDb : D (D b) = 0 := by simp only [b, map_sub, hForceY, sub_self]
  have hSquare : β 0 ^ 2 = a * b := hSq 0
  have hGeom (j : Fin 3) : r j ^ 2 = algebraMap k F w *
      (algebraMap k F w + a * algebraMap k F (p j)) := by
    rw [← hColumn j]
    exact hExterior j
  obtain ⟨P⟩ := affine_triangle_exterior_place_of_scalar_dynamics (B := B) D a b (β 0)
    (hβ 0) hSquare hDa hDDa hDDb hDim w hw p hInj r hr hGeom
  refine ⟨P, ?_⟩
  exact P.regular_triangle_data_of_constant_shape D β hD hDim x y hβ hRatios p hColumn hb hShapeY

end SaariVerification
