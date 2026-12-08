import SaariVerification.FiniteCubicTriangleSpecialization
import Mathlib.FieldTheory.AlgebraicClosure

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 6400000 in
/-- The exterior residue equations contradict the physical dimensionless
invariant bounds, with a common square-root factor chosen in an algebraic
closure of the coefficient field. -/
theorem finite_cubic_triangle_physical_exterior_false_over
    {K : Type*} [Field K] [Algebra ℂ K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (x w : Fin 3 → K) (hx : x 0 ≠ 0)
    (hCenter : (∑ i, x i) = 0) (hCubes : ∀ i, x i ^ 3 = x 0 ^ 3)
    (m ℓ V : K) (hInertia : (3 / 4 : K) * a * b = m)
    (hOuter : ∀ i, w i ^ 2 * (a - x i) * b = 1) (hPotential : (∑ i, w i) = V)
    (hEnergy : -(ℓ ^ 2) / m = V - (7 / 2 : K) * (a * b * (∑ i, w i ^ 3) - V))
    (P Q : ℝ) (hP : 54 ≤ P) (hQ : 0 ≤ Q) (hQP : Q ≤ P)
    (hP₀ : m * V ^ 2 = algebraMap ℂ K (P : ℂ))
    (hQ₀ : -(ℓ ^ 2) * V = algebraMap ℂ K (Q : ℂ)) : False := by
  letI : CharZero K := Algebra.charZero_of_charZero ℂ K
  let g := algebraMap ℂ K
  let F := AlgebraicClosure K
  let f := algebraMap K F
  letI : Algebra ℂ F := (f.comp g).toAlgebra
  have hf (u : ℂ) : f (g u) = algebraMap ℂ F u := rfl
  have hPnz : P ≠ 0 := by linarith
  have hPg : g (P : ℂ) ≠ 0 :=
    (map_ne_zero_iff g g.injective).mpr (Complex.ofReal_ne_zero.mpr hPnz)
  have hm : m ≠ 0 := left_ne_zero_of_mul (hP₀.trans_ne hPg)
  have hV : V ≠ 0 := by
    intro h
    exact (right_ne_zero_of_mul (hP₀.trans_ne hPg)) (by simp [h])
  have hRatio : a * b * (∑ i, w i ^ 3) / V = g ((1 + 2 / 7 * (1 - Q / P) : ℝ) : ℂ) := by
    apply (div_eq_iff hV).2
    have hL : -(ℓ ^ 2) / m = V * (g (Q : ℂ) / g (P : ℂ)) := by
      rw [← hQ₀, ← hP₀]
      field_simp [hm, hV]
      <;> ring
    have hG : g ((1 + 2 / 7 * (1 - Q / P) : ℝ) : ℂ) =
        1 + 2 / 7 * (1 - g (Q : ℂ) / g (P : ℂ)) := by
      push_cast
      simp only [map_add g, map_mul g, map_div₀ g, map_sub g, map_one g, map_ofNat g]
    rw [hL] at hEnergy
    rw [hG]
    linear_combination (2 / 7 : K) * hEnergy
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (f (a * b)) (n := 2) (by decide)
  have hc₀ : c ≠ 0 := by
    intro h
    exact (f.injective.ne (mul_ne_zero ha hb)) (hc.symm.trans (by simp [h]))
  let y (i : Fin 3) := f (x i)
  let e (i : Fin 3) := c * f (w i)
  have hY : (∑ i, y i) = 0 := by rw [← map_sum f, hCenter, map_zero]
  have hY₃ (i : Fin 3) : y i ^ 3 = y 0 ^ 3 := by
    change f (x i) ^ 3 = f (x 0) ^ 3
    rw [← map_pow f, ← map_pow f, hCubes]
  have he (i : Fin 3) : e i ^ 2 * (f a - y i) = f a := by
    have h := congrArg f (hOuter i)
    rw [map_mul f, map_mul f, map_pow f, map_sub f, map_one f] at h
    rw [show e i = c * f (w i) from rfl, mul_pow, hc, map_mul f]
    change f a * f b * f (w i) ^ 2 * (f a - f (x i)) = f a
    linear_combination f a * h
  have hSum : (∑ i, e i) = c * f V := by
    change (∑ i, c * f (w i)) = _
    rw [← Finset.mul_sum, ← map_sum f, hPotential]
  have hSum₂ : (∑ i, e i) ^ 2 = algebraMap ℂ F ((4 * P / 3 : ℝ) : ℂ) := by
    rw [hSum, mul_pow, hc, ← map_pow f, ← map_mul f]
    have hP₁ : a * b * V ^ 2 = g ((4 * P / 3 : ℝ) : ℂ) := by
      have hG : g ((4 * P / 3 : ℝ) : ℂ) = 4 * g (P : ℂ) / 3 := by
        push_cast
        simp only [map_mul g, map_div₀ g, map_ofNat g]
      rw [hG, ← hP₀]
      linear_combination (4 / 3 : K) * V ^ 2 * hInertia
    rw [hP₁, hf]
  have hSum₃ : (∑ i, e i ^ 3) = c ^ 3 * f (∑ i, w i ^ 3) := by
    simp only [e, mul_pow, ← map_pow f, ← Finset.mul_sum, map_sum f]
  have heRatio : (∑ i, e i ^ 3) / (∑ i, e i) =
      algebraMap ℂ F ((1 + 2 / 7 * (1 - Q / P) : ℝ) : ℂ) := by
    rw [hSum, hSum₃, ← hf, ← hRatio, map_div₀ f, map_mul f, ← hc]
    have hv : f V ≠ 0 := (map_ne_zero_iff f f.injective).mpr hV
    field_simp [hc₀, hv]
    <;> ring
  exact finite_cubic_triangle_conserved_values_false_over (f a) ((map_ne_zero_iff f f.injective).mpr ha)
    y e ((map_ne_zero_iff f f.injective).mpr hx) hY hY₃ he P Q hP hQ hQP hSum₂ heRatio

end SaariVerification
