import SaariVerification.FiniteTriangleForce
import Mathlib.Analysis.Complex.Basic

namespace SaariVerification

open scoped BigOperators

private theorem triangle_force_difference_equations {F : Type*} [Field F]
    (w x : Fin 3 → F) (eigen : F)
    (h : ∀ i, triangleWeightedForce w x i = eigen * x i) :
    (eigen + 2 * w 0 + w 1) * (x 1 - x 0) = (w 1 - w 2) * (x 2 - x 0) ∧
    (eigen + w 1 + 2 * w 2) * (x 2 - x 0) = (w 1 - w 0) * (x 1 - x 0) := by
  have h0 : (x 1 - x 0) * w 0 + (x 2 - x 0) * w 2 = eigen * x 0 := h 0
  have h1 : (x 0 - x 1) * w 0 + (x 2 - x 1) * w 1 = eigen * x 1 := h 1
  have h2 : (x 1 - x 2) * w 1 + (x 0 - x 2) * w 2 = eigen * x 2 := h 2
  exact ⟨by linear_combination h0 - h1, by linear_combination h0 - h2⟩

/-- The centered triangle force with positive real weights has no
nonzero vector with nonnegative real eigenvalue over a complex extension. -/
theorem triangle_force_nonnegative_eigenvalue_eq_zero {F : Type*} [Field F] [Algebra ℂ F]
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (eigen : ℝ) (heigen : 0 ≤ eigen) (x : Fin 3 → F)
    (hCenter : ∑ i, x i = 0)
    (hForce : ∀ i, triangleWeightedForce (fun j => algebraMap ℂ F (w j : ℂ)) x i =
      algebraMap ℂ F (eigen : ℂ) * x i) : x = 0 := by
  let f : ℝ →+* F := (algebraMap ℂ F).comp Complex.ofRealHom
  let a := f (w 0)
  let b := f (w 1)
  let c := f (w 2)
  let l := f eigen
  let d := (l + 2 * a + b) * (l + b + 2 * c) - (b - c) * (b - a)
  obtain ⟨h1, h2⟩ := triangle_force_difference_equations _ _ _ hForce
  change (l + 2 * a + b) * (x 1 - x 0) = (b - c) * (x 2 - x 0) at h1
  change (l + b + 2 * c) * (x 2 - x 0) = (b - a) * (x 1 - x 0) at h2
  have hDet : d ≠ 0 := by
    have hEq : d = f (eigen ^ 2 + 2 * eigen * (w 0 + w 1 + w 2) +
        3 * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2)) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      unfold d l a b c
      ring
    rw [hEq]
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    exact (map_ne_zero_iff f f.injective).mpr (by positivity)
  have hd1 : d * (x 1 - x 0) = 0 := by
    unfold d
    linear_combination (l + b + 2 * c) * h1 + (b - c) * h2
  have hd2 : d * (x 2 - x 0) = 0 := by
    unfold d
    linear_combination (l + 2 * a + b) * h2 + (b - a) * h1
  have hx1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hDet)
  have hx2 := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left hDet)
  rw [Fin.sum_univ_three, hx1, hx2] at hCenter
  have hc0 : (3 : F) * x 0 = 0 := by linear_combination hCenter
  have hThree : (3 : F) ≠ 0 := by
    rw [← map_ofNat f 3]
    exact (map_ne_zero_iff f f.injective).mpr (by norm_num)
  have hx0 := (mul_eq_zero.mp hc0).resolve_left hThree
  funext i
  fin_cases i
  · exact hx0
  · exact hx1.trans hx0
  · exact hx2.trans hx0

/-- Two independent centered eigenvectors with a common eigenvalue
force all three edge weights to agree. -/
theorem triangle_force_weights_eq_of_independent_columns {F : Type*} [Field F]
    (w x y : Fin 3 → F) (eigen : F)
    (hX : ∀ i, triangleWeightedForce w x i = eigen * x i)
    (hY : ∀ i, triangleWeightedForce w y i = eigen * y i)
    (hDet : (x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0) ≠ 0) :
    w 0 = w 1 ∧ w 1 = w 2 := by
  obtain ⟨hx, hx'⟩ := triangle_force_difference_equations w x eigen hX
  obtain ⟨hy, hy'⟩ := triangle_force_difference_equations w y eigen hY
  have h1 : (w 1 - w 0) * ((x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)) = 0 := by
    linear_combination (x 2 - x 0) * hy' - (y 2 - y 0) * hx'
  have h2 : (w 1 - w 2) * ((x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)) = 0 := by
    linear_combination (y 1 - y 0) * hx - (x 1 - x 0) * hy
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hDet)).symm,
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hDet)⟩

end SaariVerification
