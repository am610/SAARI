import SaariVerification.FiniteAlternatingPathZeroSum

namespace SaariVerification

open Polynomial

noncomputable section

private def pathDenominator {K : Type*} [CommRing K] : K[X] :=
  4 * X ^ 3 * (X + 1) ^ 2

private def pathParameterNumerator {K : Type*} [CommRing K] : K[X] :=
  2 * X ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) ^ 2

private def pathLogNumerator {K : Type*} [CommRing K] : K[X] :=
  -4 * X * (X + 1) * (X - 1) * (X ^ 2 + 1) * (X ^ 2 + X + 1)

private def pathSecondNumerator {K : Type*} [CommRing K] : K[X] :=
  -3 * (X ^ 2 + 1) ^ 4

private def pathQuadraticCoefficients {K : Type*} [CommRing K] : K[X] × K[X] × K[X] :=
  let T : K[X] := pathDenominator
  let J : K[X] := pathParameterNumerator
  let G : K[X] := pathLogNumerator
  let H : K[X] := pathSecondNumerator
  (3 * G * T ^ 2, 5 * H * T ^ 2 + G ^ 2 * T + 2 * J * (G.derivative * T - G * T.derivative),
    G * H * T + 2 * J * (H.derivative * T - H * T.derivative))

private def pathCubicCoefficients {K : Type*} [CommRing K] : K[X] × K[X] × K[X] × K[X] :=
  let T : K[X] := pathDenominator
  let J : K[X] := pathParameterNumerator
  let G : K[X] := pathLogNumerator
  let H : K[X] := pathSecondNumerator
  let abc := pathQuadraticCoefficients (K := K)
  let a := abc.1
  let b := abc.2.1
  let c := abc.2.2
  (-2 * a * T, J * a.derivative - 2 * a * G - b * T,
    J * b.derivative - 2 * a * H - b * G, J * c.derivative - b * H)

set_option maxHeartbeats 11000000 in
private theorem path_elimination_polynomial_ne_zero {K : Type*} [Field K] [CharZero K] :
    let abc := pathQuadraticCoefficients (K := K)
    let a := abc.1
    let b := abc.2.1
    let c := abc.2.2
    let defg := pathCubicCoefficients (K := K)
    let d := defg.1
    let e := defg.2.1
    let f := defg.2.2.1
    let g := defg.2.2.2
    let l := a * (a * f - d * c) - (a * e - d * b) * b
    let m := a * (a * g) - (a * e - d * b) * c
    a * m ^ 2 - b * m * l + c * l ^ 2 ≠ 0 := by
  intro abc a b c defg d e f g l m he
  have hev := congrArg (eval (2 : K)) he
  norm_num [a, b, c, d, e, f, g, l, m, abc, defg, pathQuadraticCoefficients, pathCubicCoefficients,
    pathDenominator, pathParameterNumerator, pathLogNumerator, pathSecondNumerator,
    derivative_mul, derivative_add, derivative_sub, derivative_pow] at hev

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 8400000 in
/-- The logarithmic equations in the critical path with zero affine
sum are incompatible. Eliminating the logarithmic derivative leaves a
polynomial that is nonzero by evaluation at the regular parameter 2. -/
theorem critical_path_rational_logarithmic_system_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (x g H w : F) (hx : x ≠ 0) (hx₁ : x + 1 ≠ 0) (hx₂ : x ^ 2 + 1 ≠ 0)
    (hDx : D x = (x ^ 2 + 1) ^ 2 / (2 * x))
    (hg : g = -(x - 1) * (x ^ 2 + 1) * (x ^ 2 + x + 1) / (x ^ 2 * (x + 1)))
    (hH : H = -3 * (x ^ 2 + 1) ^ 4 / (4 * x ^ 3 * (x + 1) ^ 2))
    (hRiccati : D w = -g * w - H - w ^ 2)
    (hQuad : 3 * g * w ^ 2 + (5 * H + g ^ 2 + 2 * D g) * w + g * H + 2 * D H = 0) :
    False := by
  have hDx₀ : D x ≠ 0 := by
    rw [hDx]
    exact div_ne_zero (pow_ne_zero 2 hx₂) (mul_ne_zero (by norm_num) hx)
  let δ : Derivation k F F := (D x)⁻¹ • D
  have hParam : δ x = 1 := inv_mul_cancel₀ hDx₀
  let K := derivationConstantSubfield δ
  letI : CharZero K := inferInstanceAs (CharZero ↥(derivationConstantSubfield δ))
  let ev : K[X] →ₐ[K] F := aeval x
  have hevi : Function.Injective ev := aeval_injective_over_derivation_constants δ x hParam
  have hChain (p : K[X]) : D (ev p) = ev p.derivative * D x := by
    have he : δ (ev p) = ev p.derivative * δ x := derivation_aeval_constant_coefficients δ x p
    rw [hParam, mul_one] at he
    change (D x)⁻¹ * D (ev p) = ev p.derivative at he
    have he' := congrArg (fun t => D x * t) he
    simpa only [← mul_assoc, mul_inv_cancel₀ hDx₀, one_mul, mul_comm (D x) (ev p.derivative)] using he'
  let T : K[X] := pathDenominator
  let J : K[X] := pathParameterNumerator
  let G : K[X] := pathLogNumerator
  let C : K[X] := pathSecondNumerator
  have hT : ev T = 4 * x ^ 3 * (x + 1) ^ 2 := by
    simp only [T, pathDenominator, ev, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      map_ofNat, aeval_X]
  have hJ : ev J = 2 * x ^ 2 * (x + 1) ^ 2 * (x ^ 2 + 1) ^ 2 := by
    simp only [J, pathParameterNumerator, ev, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      map_ofNat, aeval_X]
  have hG : ev G = -4 * x * (x + 1) * (x - 1) * (x ^ 2 + 1) * (x ^ 2 + x + 1) := by
    simp only [G, pathLogNumerator, ev, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      map_ofNat, aeval_X]
  have hC : ev C = -3 * (x ^ 2 + 1) ^ 4 := by
    simp only [C, pathSecondNumerator, ev, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      map_ofNat, aeval_X]
  have hJs : ev J = ev T * D x := by
    rw [hJ, hT, hDx]
    field_simp [hx]
    ring
  have hGs : ev G = ev T * g := by
    rw [hG, hT, hg]
    field_simp [hx, hx₁]
    ring
  have hCs : ev C = ev T * H := by
    rw [hC, hT, hH]
    field_simp [hx, hx₁]
    ring
  have hDNumerator (P : K[X]) (u : F) (hu : ev P = ev T * u) :
      ev J * (ev P.derivative * ev T - ev P * ev T.derivative) =
        (ev T) ^ 3 * D u := by
    have he := congrArg D hu
    rw [hChain, D.leibniz, hChain] at he
    simp only [smul_eq_mul] at he
    rw [hJs, hu]
    linear_combination (ev T) ^ 2 * he
  have hDg := hDNumerator G g hGs
  have hDH := hDNumerator C H hCs
  let abc := pathQuadraticCoefficients (K := K)
  let a := abc.1
  let b := abc.2.1
  let c := abc.2.2
  let defg := pathCubicCoefficients (K := K)
  let d := defg.1
  let e := defg.2.1
  let f := defg.2.2.1
  let j := defg.2.2.2
  have ha : ev a = 3 * ev G * (ev T) ^ 2 := by
    change ev (3 * G * T ^ 2) = _
    simp only [map_mul, map_ofNat, map_pow]
  have hb : ev b = 5 * ev C * (ev T) ^ 2 + (ev G) ^ 2 * ev T +
      2 * (ev J * (ev G.derivative * ev T - ev G * ev T.derivative)) := by
    change ev (5 * C * T ^ 2 + G ^ 2 * T + 2 * J * (G.derivative * T - G * T.derivative)) = _
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow]
    ring
  have hc : ev c = ev G * ev C * ev T +
      2 * (ev J * (ev C.derivative * ev T - ev C * ev T.derivative)) := by
    change ev (G * C * T + 2 * J * (C.derivative * T - C * T.derivative)) = _
    simp only [map_add, map_sub, map_mul, map_ofNat]
    ring
  have hQuadratic : ev a * w ^ 2 + ev b * w + ev c = 0 := by
    rw [ha, hb, hc, hDg, hDH, hGs, hCs]
    linear_combination (ev T) ^ 3 * hQuad
  have hd : ev d = -2 * ev a * ev T := by
    change ev (-2 * a * T) = _
    simp only [map_mul, map_neg, map_ofNat]
  have he : ev e = ev J * ev a.derivative - 2 * ev a * ev G - ev b * ev T := by
    change ev (J * a.derivative - 2 * a * G - b * T) = _
    simp only [map_sub, map_mul, map_ofNat]
  have hf : ev f = ev J * ev b.derivative - 2 * ev a * ev C - ev b * ev G := by
    change ev (J * b.derivative - 2 * a * C - b * G) = _
    simp only [map_sub, map_mul, map_ofNat]
  have hj : ev j = ev J * ev c.derivative - ev b * ev C := by
    change ev (J * c.derivative - b * C) = _
    simp only [map_sub, map_mul]
  have hCubic : ev d * w ^ 3 + ev e * w ^ 2 + ev f * w + ev j = 0 := by
    have hdq := congrArg D hQuadratic
    simp only [map_add, map_zero, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, hChain, hRiccati] at hdq
    rw [hd, he, hf, hj, hJs, hGs, hCs]
    linear_combination ev T * hdq
  have hElim := critical_path_quadratic_cubic_elimination (ev a) (ev b) (ev c)
    (ev d) (ev e) (ev f) (ev j) w hQuadratic hCubic
  let l := a * (a * f - d * c) - (a * e - d * b) * b
  let m := a * (a * j) - (a * e - d * b) * c
  apply (path_elimination_polynomial_ne_zero (K := K))
  change a * m ^ 2 - b * m * l + c * l ^ 2 = 0
  apply hevi
  simpa only [l, m, map_add, map_sub, map_mul, map_pow, map_zero] using hElim

end

end SaariVerification
