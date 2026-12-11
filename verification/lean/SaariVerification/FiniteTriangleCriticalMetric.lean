import SaariVerification.FiniteTriangleCircularShape
import SaariVerification.FiniteTriangleCriticalShape
import Mathlib.RingTheory.Derivation.Basic

/-!
For centered triangle columns the kinetic determinant has a particularly
simple expression in the two normalized circular coordinates.
-/
namespace SaariVerification

open scoped BigOperators

private def triangleColumnSlope {F : Type*} [Field F] : Fin 3 → F :=
  ![-1 / 3, -1 / 3, 2 / 3]

private theorem triangle_centered_column_derivative {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (x : F) (i : Fin 3) :
    D (triangleCenteredColumn x i) = triangleColumnSlope i * D x := by
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  have hThree : D (3 : F) = 0 := D.map_natCast 3
  fin_cases i
  · change D (-(1 + x) / 3) = (-1 / 3) * D x
    rw [D.leibniz_div_const _ _ hThree, map_neg, map_add, D.map_one_eq_zero, zero_add, smul_eq_mul]
    ring
  · change D ((2 - x) / 3) = (-1 / 3) * D x
    rw [D.leibniz_div_const _ _ hThree, map_sub, hTwo, zero_sub, smul_eq_mul]
    ring
  · change D ((2 * x - 1) / 3) = (2 / 3) * D x
    rw [D.leibniz_div_const _ _ hThree, map_sub, D.leibniz, hTwo, D.map_one_eq_zero]
    simp only [smul_eq_mul, mul_zero, add_zero, sub_zero]
    ring

/-- Bilinear polar moment, cross pairings, and kinetic determinant in divided
    circular coordinates. The determinant of the induced metric is
    `D X * D Y / 3` times the squared product of the column scales. -/
theorem triangle_centered_circular_invariants {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (x y : Fin 3 → F) (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (ha : x 1 - x 0 ≠ 0) (hb : y 1 - y 0 ≠ 0) :
    let a := x 1 - x 0
    let b := y 1 - y 0
    let X := (x 2 - x 0) / a
    let Y := (y 2 - y 0) / b
    let G := (2 - X - Y + 2 * X * Y) / 3
    let Q := ∑ i, x i * y i
    let P := ∑ i, D (x i) * y i
    let R := ∑ i, x i * D (y i)
    let T := ∑ i, D (x i) * D (y i)
    Q = a * b * G ∧
    P = D a * b * G + a * b * ((2 * Y - 1) / 3) * D X ∧
    R = a * D b * G + a * b * ((2 * X - 1) / 3) * D Y ∧
    Q * T - P * R = (a * b) ^ 2 * D X * D Y / 3 := by
  intro a b X Y G Q P R T
  have hxPos (i : Fin 3) : x i = a * triangleCenteredColumn X i :=
    triangle_centered_column_factorization x hx ha i
  have hyPos (i : Fin 3) : y i = b * triangleCenteredColumn Y i :=
    triangle_centered_column_factorization y hy hb i
  have hdx (i : Fin 3) : D (x i) = D a * triangleCenteredColumn X i + a * (triangleColumnSlope i * D X) := by
    rw [hxPos i, D.leibniz, triangle_centered_column_derivative]
    simp only [smul_eq_mul]
    ring
  have hdy (i : Fin 3) : D (y i) = D b * triangleCenteredColumn Y i + b * (triangleColumnSlope i * D Y) := by
    rw [hyPos i, D.leibniz, triangle_centered_column_derivative]
    simp only [smul_eq_mul]
    ring
  have hp₀ (t : F) : triangleCenteredColumn t 0 = -(1 + t) / 3 := rfl
  have hp₁ (t : F) : triangleCenteredColumn t 1 = (2 - t) / 3 := rfl
  have hp₂ (t : F) : triangleCenteredColumn t 2 = (2 * t - 1) / 3 := rfl
  have hs₀ : triangleColumnSlope (F := F) 0 = -1 / 3 := rfl
  have hs₁ : triangleColumnSlope (F := F) 1 = -1 / 3 := rfl
  have hs₂ : triangleColumnSlope (F := F) 2 = 2 / 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Q, G, Fin.sum_univ_three, hxPos, hyPos, hp₀, hp₁, hp₂]
    ring
  · simp only [P, G, Fin.sum_univ_three, hdx]
    simp only [hyPos, hp₀, hp₁, hp₂, hs₀, hs₁, hs₂]
    ring
  · simp only [R, G, Fin.sum_univ_three, hdy]
    simp only [hxPos, hyPos, hp₀, hp₁, hp₂, hs₀, hs₁, hs₂]
    ring
  · simp only [Q, T, P, R, Fin.sum_univ_three, hdx, hdy]
    simp only [hxPos, hyPos, hp₀, hp₁, hp₂, hs₀, hs₁, hs₂]
    ring

/-- At zero kinetic product and zero signed potential, each cross
    pairing of a circular column with the other column's velocity is constant. -/
theorem critical_triangle_cross_pairings_constant {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hU : (∑ i, (β i)⁻¹) = 0) (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hx : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hy : ∀ i, D (D (y i)) = triangleNewtonForce β y i) :
    D (∑ i, D (x i) * y i) = 0 ∧ D (∑ i, x i * D (y i)) = 0 := by
  have hX : (∑ i, triangleNewtonForce β x i * y i) = 0 := by
    simp only [mul_comm (triangleNewtonForce β x _) (y _)]
    rw [triangle_newton_force_signed_pairing β y x hβ
      (fun i => (hSq i).trans (triangle_edge_product_swap x y i).symm), hU, neg_zero]
  have hY : (∑ i, x i * triangleNewtonForce β y i) = 0 := by
    rw [triangle_newton_force_signed_pairing β x y hβ hSq, hU, neg_zero]
  constructor
  · calc
      _ = (∑ i, triangleNewtonForce β x i * y i) + ∑ i, D (x i) * D (y i) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [D.leibniz, hx i]
        simp only [smul_eq_mul]
        ring
      _ = 0 := by rw [hX, hT, add_zero]
  · calc
      _ = (∑ i, x i * triangleNewtonForce β y i) + ∑ i, D (x i) * D (y i) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [D.leibniz, hy i]
        simp only [smul_eq_mul]
        ring
      _ = 0 := by rw [hY, hT, add_zero]

end SaariVerification
