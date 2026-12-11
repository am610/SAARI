import SaariVerification.FiniteTriangleCriticalTargets
import SaariVerification.FiniteTriangleCriticalExterior

/-!
The critical triangle's explicit rational charts realize a finite target
at a nonzero denominator and with nonzero derivative in the parameter.
-/
namespace SaariVerification

open Polynomial

/-- The rational function takes the given value with nonzero derivative
    and nonzero denominator at the indicated parameter. -/
def CriticalTriangleSimpleTargetAt {K : Type*} [Field K]
    (num den : K[X]) (value a : K) : Prop :=
  den.eval a ≠ 0 ∧ num.eval a = value * den.eval a ∧
    num.derivative.eval a * den.eval a - num.eval a * den.derivative.eval a ≠ 0

/-- One target is reached at a finite nonzero parameter. -/
def CriticalTriangleSimpleTarget {K : Type*} [Field K]
    (num den : K[X]) (t : Fin 3 → K) : Prop :=
  ∃ (i : Fin 3) (a : K), a ≠ 0 ∧ CriticalTriangleSimpleTargetAt num den (t i) a

/-- Multiplication by a nonzero constant carries simple target values
    to their scaled values. -/
theorem critical_triangle_simple_target_at_mul {K : Type*} [Field K]
    (c : K) (hc : c ≠ 0) (num den : K[X]) (value x : K)
    (h : CriticalTriangleSimpleTargetAt num den (value / c) x) :
    CriticalTriangleSimpleTargetAt (C c * num) den value x := by
  obtain ⟨hDen, hValue, hDerivative⟩ := h
  refine ⟨hDen, ?_, ?_⟩
  · simp only [eval_mul, eval_C, hValue]
    rw [← mul_assoc, mul_comm c, div_mul_cancel₀ _ hc]
  · simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    have he : c * num.derivative.eval x * den.eval x - c * num.eval x * den.derivative.eval x =
        c * (num.derivative.eval x * den.eval x - num.eval x * den.derivative.eval x) := by ring
    rw [he]
    exact mul_ne_zero hc hDerivative

/-- Scaling the numerator keeps the same finite parameter witness. -/
theorem critical_triangle_simple_target_mul {K : Type*} [Field K]
    (c : K) (hc : c ≠ 0) (num den : K[X]) (t : Fin 3 → K)
    (h : CriticalTriangleSimpleTarget num den (fun i => t i / c)) :
    CriticalTriangleSimpleTarget (C c * num) den t := by
  obtain ⟨i, x, hx, hAt⟩ := h
  exact ⟨i, x, hx, critical_triangle_simple_target_at_mul c hc num den (t i) x hAt⟩

/-- The zero-wedge chart `x = v / u` realizes a simple target of `u`. -/
theorem critical_triangle_zero_wedge_simple_target {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] (c C₀ : K) (hc : c ≠ 0)
    (t : Fin 3 → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    CriticalTriangleSimpleTarget (C (8 * c)) (C (4 * C₀) - X ^ 2) t := by
  obtain ⟨i, v, hv, hConic⟩ := critical_triangle_zero_wedge_target c C₀ hc t ht ht₀
  let x := v / t i
  have hx : x * t i = v := div_mul_cancel₀ v (ht₀ i)
  have hVal : t i * (4 * C₀ - x ^ 2) = 8 * c := by
    apply mul_right_cancel₀ (ht₀ i)
    linear_combination -hConic - (v + x * t i) * hx
  have hEight : 8 * c ≠ 0 := mul_ne_zero (by norm_num) hc
  have hDen : 4 * C₀ - x ^ 2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hVal
    exact hEight hVal.symm
  have hD : (C (4 * C₀) - X ^ 2 : K[X]).derivative.eval x = -(2 * x) := by
    simp [derivative_pow, pow_one]
  refine ⟨i, x, div_ne_zero hv (ht₀ i), ?_, ?_, ?_⟩
  · simpa only [eval_sub, eval_C, eval_pow, eval_X] using hDen
  · simpa only [eval_sub, eval_C, eval_pow, eval_X] using hVal.symm
  · simp only [derivative_C, eval_zero, zero_mul, zero_sub, eval_C, hD, neg_ne_zero]
    exact mul_ne_zero hEight (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (div_ne_zero hv (ht₀ i))))

/-- The chart `x = u / p` with nonzero first factor realizes a simple
    target of that factor. -/
theorem critical_triangle_first_factor_simple_target {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] (c C₀ ω : K) (hc : c ≠ 0) (hω : ω ≠ 0)
    (t : Fin 3 → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    let b := 4 * c / ω
    CriticalTriangleSimpleTarget (C (2 * ω))
      (C (b ^ 2 - 4 * C₀) * X ^ 2 + C (2 * b) * X + 1) t := by
  intro b
  obtain ⟨i, u, v, hu, hv, hConic, hTarget, -⟩ :=
    critical_triangle_first_factor_target c C₀ ω hc hω t ht ht₀
  change v + ω - b * u = t i at hTarget
  let a := b ^ 2 - 4 * C₀
  let x := u / t i
  have hB : b * ω = 4 * c := div_mul_cancel₀ _ hω
  have hx : x * t i = u := div_mul_cancel₀ u (ht₀ i)
  have hQuad : a * u ^ 2 + 2 * b * t i * u + t i * (t i - 2 * ω) = 0 := by
    rw [← hTarget]
    dsimp only [a]
    linear_combination hConic + 2 * u * hB
  have hVal : t i * (a * x ^ 2 + 2 * b * x + 1) = 2 * ω := by
    apply mul_right_cancel₀ (ht₀ i)
    calc
      _ = a * (x * t i) ^ 2 + 2 * b * t i * (x * t i) + (t i) ^ 2 := by ring
      _ = _ := by rw [hx]; linear_combination hQuad
  have hTwo : 2 * ω ≠ 0 := mul_ne_zero (by norm_num) hω
  have hDen : a * x ^ 2 + 2 * b * x + 1 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hVal
    exact hTwo hVal.symm
  have hVel : v - ω = -(u * (a * x + b)) := by
    linear_combination hTarget + hVal - (a * x + 2 * b) * hx
  have hLin : a * x + b ≠ 0 := by
    intro he
    rw [he, mul_zero, neg_zero] at hVel
    exact hv (sub_eq_zero.mp hVel)
  have hD : (C a * X ^ 2 + C (2 * b) * X + 1 : K[X]).derivative.eval x = 2 * (a * x + b) := by
    simp [derivative_pow, pow_one, derivative_add, derivative_mul]
    ring
  change CriticalTriangleSimpleTarget (C (2 * ω)) (C a * X ^ 2 + C (2 * b) * X + 1) t
  refine ⟨i, x, div_ne_zero hu (ht₀ i), ?_, ?_, ?_⟩
  · simpa only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] using hDen
  · simpa only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] using hVal.symm
  · simp only [derivative_C, eval_zero, zero_mul, zero_sub, eval_C, hD, neg_ne_zero]
    exact mul_ne_zero hTwo (mul_ne_zero (by norm_num) hLin)

/-- On the second line component, `x = u` realizes a simple target
    of the squared scale divided by the second factor. -/
theorem critical_triangle_second_factor_simple_target {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] (c C₀ ω : K) (hc : c ≠ 0) (hω : ω ≠ 0)
    (hLine : 4 * C₀ = (4 * c / ω) ^ 2) (t : Fin 3 → K)
    (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    let b := 4 * c / ω
    CriticalTriangleSimpleTarget (X ^ 2) (C 2 * (C b * X - C ω)) t := by
  intro b
  obtain ⟨i, u, v, hu, hv, hv₀, -, hP, hTarget⟩ :=
    critical_triangle_second_factor_target c C₀ ω hc hω hLine t ht ht₀
  change v + ω - b * u = 0 at hP
  change u ^ 2 / (v - ω + b * u) = t i at hTarget
  have hQ : v - ω + b * u = 2 * v := by linear_combination -hP
  rw [hQ] at hTarget
  let den : K[X] := C 2 * (C b * X - C ω)
  have hDen : den.eval u = 2 * v := by
    simp only [den, eval_mul, eval_sub, eval_C, eval_X]
    linear_combination -2 * hP
  have hDenD : den.derivative.eval u = 2 * b := by
    simp [den, derivative_mul, derivative_sub]
  have hNumD : ((X : K[X]) ^ 2).derivative.eval u = 2 * u := by simp [derivative_pow, pow_one]
  have hTwoV : 2 * v ≠ 0 := mul_ne_zero (by norm_num) hv₀
  change CriticalTriangleSimpleTarget (X ^ 2) den t
  refine ⟨i, u, hu, by rw [hDen]; exact hTwoV, ?_, ?_⟩
  · rw [eval_pow, eval_X, hDen]
    exact (div_eq_iff hTwoV).mp hTarget
  · rw [hNumD, hDen, eval_pow, eval_X, hDenD]
    have hW : 2 * u * (2 * v) - u ^ 2 * (2 * b) = 2 * u * (v - ω) := by
      linear_combination 2 * u * hP
    rw [hW]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu) (sub_ne_zero.mpr hv)

/-- On the constant-scale chart the large scalar itself is the parameter. -/
theorem critical_triangle_constant_scale_simple_target {K : Type*} [Field K]
    (t : Fin 3 → K) (ht₀ : t 0 ≠ 0) : CriticalTriangleSimpleTarget X 1 t := by
  refine ⟨0, t 0, ht₀, ?_, ?_, ?_⟩ <;> simp

/-- A simple target of any chart gives a unique simple exterior root. -/
theorem critical_triangle_exterior_root_of_simple_target {K : Type*} [Field K]
    (w : K) (hw : w ≠ 0) (p : Fin 3 → K) (hp : Function.Injective p) (hp₀ : ∀ i, p i ≠ 0)
    (num den : K[X]) (h : CriticalTriangleSimpleTarget num den (fun i => -w / p i)) :
    let R (j : Fin 3) := C w * (C w * den + C (p j) * num)
    ∃ (i : Fin 3) (a : K), den.eval a ≠ 0 ∧ (R i).eval a = 0 ∧ (R i).derivative.eval a ≠ 0 ∧
      ∀ j, j ≠ i → (R j).eval a ≠ 0 := by
  obtain ⟨i, a, -, hDen, hTarget, hD⟩ := h
  exact ⟨i, a, hDen, critical_triangle_exterior_simple_root w hw p hp num den a i (hp₀ i) hDen hTarget hD⟩

end SaariVerification
