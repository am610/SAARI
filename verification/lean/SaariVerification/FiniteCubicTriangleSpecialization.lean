import SaariVerification.FiniteCubicTriangleNormObstruction
import SaariVerification.FinitePolynomialSpecialization

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 5700000 in
/-- The cubic-profile conserved-value obstruction holds over any
extension of the complex numbers. -/
theorem finite_cubic_triangle_conserved_values_false_over
    {K : Type*} [Field K] [Algebra ℂ K]
    (a : K) (ha : a ≠ 0) (x ell : Fin 3 → K) (hx : x 0 ≠ 0)
    (hCenter : ∑ i, x i = 0) (hCubes : ∀ i, x i ^ 3 = x 0 ^ 3)
    (hEq : ∀ i, ell i ^ 2 * (a - x i) = a)
    (I U : ℝ) (hI : 54 ≤ I) (hU : 0 ≤ U) (hUI : U ≤ I)
    (hSum : (∑ i, ell i) ^ 2 = algebraMap ℂ K ((4 * I / 3 : ℝ) : ℂ))
    (hRatio : (∑ i, ell i ^ 3) / (∑ i, ell i) = algebraMap ℂ K ((1 + 2 / 7 * (1 - U / I) : ℝ) : ℂ)) :
    False := by
  let z : Fin 9 → K := ![a, x 0, x 1, x 2, ell 0, ell 1, ell 2, a⁻¹, (x 0)⁻¹]
  obtain ⟨w, hw⟩ := finite_tuple_polynomial_specialization (k := ℂ) z
  let P := MvPolynomial (Fin 9) ℂ
  let A : P := MvPolynomial.X 0
  let X (i : Fin 3) : P := MvPolynomial.X ⟨i.val + 1, by omega⟩
  let W (i : Fin 3) : P := MvPolynomial.X ⟨i.val + 4, by omega⟩
  let φ : P →ₐ[ℂ] K := MvPolynomial.aeval z
  let ψ : P →+* ℂ := MvPolynomial.eval w
  have hTransfer (p q : P) (h : φ p = φ q) : ψ p = ψ q := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hw
    change φ (p - q) = 0
    rw [map_sub, h, sub_self]
  let v (i : Fin 3) : ℂ := ψ (X i)
  let r (i : Fin 3) : ℂ := ψ (W i)
  have hEval (i : Fin 9) : φ (MvPolynomial.X i) = z i := MvPolynomial.aeval_X z i
  have hA : φ A = a := by
    change φ (MvPolynomial.X (0 : Fin 9)) = a
    rw [hEval]
    rfl
  have hX (i : Fin 3) : φ (X i) = x i := by
    change φ (MvPolynomial.X ⟨i.val + 1, by omega⟩) = x i
    rw [hEval]
    fin_cases i <;> rfl
  have hW (i : Fin 3) : φ (W i) = ell i := by
    change φ (MvPolynomial.X ⟨i.val + 4, by omega⟩) = ell i
    rw [hEval]
    fin_cases i <;> rfl
  have hA' : ψ A ≠ 0 := by
    have h : φ (A * MvPolynomial.X 7) = φ 1 := by
      rw [map_mul, map_one, hA, hEval]
      change a * a⁻¹ = 1
      exact mul_inv_cancel₀ ha
    have he := hTransfer _ _ h
    rw [map_mul, map_one] at he
    exact left_ne_zero_of_mul (he ▸ one_ne_zero)
  have hx' : v 0 ≠ 0 := by
    have h : φ (X 0 * MvPolynomial.X 8) = φ 1 := by
      rw [map_mul, map_one, hX, hEval]
      change x 0 * (x 0)⁻¹ = 1
      exact mul_inv_cancel₀ hx
    have he := hTransfer _ _ h
    rw [map_mul, map_one] at he
    exact left_ne_zero_of_mul (he ▸ one_ne_zero)
  have hCenter' : ∑ i, v i = 0 := by
    have he : φ (∑ i, X i) = φ 0 := by simpa only [map_sum, map_zero, hX] using hCenter
    simpa only [map_sum, map_zero, v] using hTransfer _ _ he
  have hCubes' (i : Fin 3) : v i ^ 3 = v 0 ^ 3 := by
    have he : φ (X i ^ 3) = φ (X 0 ^ 3) := by simpa only [map_pow, hX] using hCubes i
    simpa only [map_pow, v] using hTransfer _ _ he
  have hEq' (i : Fin 3) : r i ^ 2 * (ψ A - v i) = ψ A := by
    have he : φ (W i ^ 2 * (A - X i)) = φ A := by simpa only [map_mul, map_pow, map_sub, hA, hX, hW] using hEq i
    simpa only [map_mul, map_pow, map_sub, v, r] using hTransfer _ _ he
  have hφ (u : ℂ) : φ (MvPolynomial.C u) = algebraMap ℂ K u := φ.commutes u
  have hψ (u : ℂ) : ψ (MvPolynomial.C u) = u := MvPolynomial.eval_C u
  have hSum' : (∑ i, r i) ^ 2 = ((4 * I / 3 : ℝ) : ℂ) := by
    have he : φ ((∑ i, W i) ^ 2) = φ (MvPolynomial.C ((4 * I / 3 : ℝ) : ℂ)) := by
      simpa only [map_pow, map_sum, hW, hφ] using hSum
    simpa only [map_pow, map_sum, hψ, r] using hTransfer _ _ he
  have hNonzero : (4 * I / 3 : ℝ) ≠ 0 := by linarith
  have hn : (∑ i, ell i) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hSum
    exact ((map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr
      (Complex.ofReal_ne_zero.mpr hNonzero)) hSum.symm
  have hn' : (∑ i, r i) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hSum'
    exact (Complex.ofReal_ne_zero.mpr hNonzero) hSum'.symm
  have hRatio' : (∑ i, r i ^ 3) / (∑ i, r i) = ((1 + 2 / 7 * (1 - U / I) : ℝ) : ℂ) := by
    apply (div_eq_iff hn').mpr
    have he : φ (∑ i, W i ^ 3) = φ (MvPolynomial.C ((1 + 2 / 7 * (1 - U / I) : ℝ) : ℂ) * (∑ i, W i)) := by
      simpa only [map_mul, map_sum, map_pow, hφ, hW] using (div_eq_iff hn).mp hRatio
    simpa only [map_mul, map_sum, map_pow, hψ, r] using hTransfer _ _ he
  exact finite_cubic_triangle_conserved_values_false (ψ A) hA' v r hx' hCenter' hCubes' hEq'
    I U hI hU hUI hSum' hRatio'

end SaariVerification
