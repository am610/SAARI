import SaariVerification.FiniteTriangleCriticalIntegrals

/-!
Explicit rational charts of the critical triangle conic. The differential
of the chart parameter is a unit at the selected finite targets.
-/
namespace SaariVerification

/-- On the zero-wedge conic, the ratio of velocity and signed scale is
    a rational parameter with nonzero derivative while the scale is a unit. -/
theorem critical_triangle_zero_wedge_parameter {k K : Type*}
    [CommRing k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation k K K) (u v c C : K) (hu : u ≠ 0) (hv : v ≠ 0) (hc₀ : c ≠ 0)
    (hc : D c = 0) (hC : D C = 0) (hScale : v = 2 * u * D u)
    (hConic : v ^ 2 = 4 * C * u ^ 2 - 8 * c * u) :
    let x := v / u
    4 * C - x ^ 2 ≠ 0 ∧ u = 8 * c / (4 * C - x ^ 2) ∧ v = x * u ∧
      u ^ 2 * D x = 2 * c := by
  let x := v / u
  change 4 * C - x ^ 2 ≠ 0 ∧ u = 8 * c / (4 * C - x ^ 2) ∧ v = x * u ∧
    u ^ 2 * D x = 2 * c
  have hx : x * u = v := div_mul_cancel₀ v hu
  have hNum : u * (4 * C - x ^ 2) = 8 * c := by
    apply mul_right_cancel₀ hu
    linear_combination -hConic - (v + x * u) * hx
  have hDen : 4 * C - x ^ 2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hNum
    exact (mul_ne_zero (by norm_num : (8 : K) ≠ 0) hc₀) hNum.symm
  have hFour : D (4 : K) = 0 := D.map_natCast 4
  have hEight : D (8 : K) = 0 := D.map_natCast 8
  have hConicDerivative : 2 * v * D v = (8 * C * u - 8 * c) * D u := by
    have he := congrArg D hConic
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, map_sub, hC, hc, hFour, hEight, mul_zero, add_zero] at he
    linear_combination he
  have hV : u * D v = 2 * C * u - 2 * c := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hv)
    linear_combination u * hConicDerivative - 4 * (C * u - c) * hScale
  have hChain := congrArg D hx
  simp only [D.leibniz, smul_eq_mul] at hChain
  refine ⟨hDen, (eq_div_iff hDen).2 hNum, hx.symm, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hu)
  linear_combination 2 * u ^ 2 * hChain + 2 * u * hV - hConic + v * hScale - 2 * u * D u * hx

/-- For nonzero wedge and first factor, the signed scale divided by
    that factor is a rational parameter. The numerator of its derivative
    is the nonzero wedge. -/
theorem critical_triangle_first_factor_parameter {k K : Type*}
    [CommRing k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation k K K) (u v c C ω : K) (hu : u ≠ 0) (hω : ω ≠ 0)
    (hConic : v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2) (hScale : v = 2 * u * D u) :
    let b := 4 * c / ω
    let p := v + ω - b * u
    p ≠ 0 → 2 * u ^ 2 * D p = (v - ω) * p →
    let x := u / p
    let B := (b ^ 2 - 4 * C) * x ^ 2 + 2 * b * x + 1
    B ≠ 0 ∧ p = 2 * ω / B ∧ u = x * p ∧ v = p - ω + b * u ∧ 2 * u * p * D x = ω := by
  intro b p hp hP x B
  have hx : x * p = u := div_mul_cancel₀ u hp
  have hb : b * ω = 4 * c := div_mul_cancel₀ _ hω
  have hpConic : (b ^ 2 - 4 * C) * u ^ 2 + 2 * b * p * u + p * (p - 2 * ω) = 0 := by
    dsimp only [p]
    linear_combination hConic + 2 * u * hb
  have hNum : p * B = 2 * ω := by
    apply mul_right_cancel₀ hp
    calc
      (p * B) * p = (b ^ 2 - 4 * C) * (x * p) ^ 2 + 2 * b * p * (x * p) + p ^ 2 := by
        dsimp only [B]
        ring
      _ = (2 * ω) * p := by
        rw [hx]
        linear_combination hpConic
  have hDen : B ≠ 0 := by
    intro he
    rw [he, mul_zero] at hNum
    exact (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hω) hNum.symm
  have hv : v = p - ω + b * u := by dsimp only [p]; ring
  have hChain := congrArg D hx
  simp only [D.leibniz, smul_eq_mul] at hChain
  refine ⟨hDen, (eq_div_iff hDen).2 hNum, hx.symm, hv, ?_⟩
  apply mul_left_cancel₀ hu
  linear_combination 2 * u ^ 2 * hChain - x * hP - u * hScale - (v - ω) * hx

end SaariVerification
