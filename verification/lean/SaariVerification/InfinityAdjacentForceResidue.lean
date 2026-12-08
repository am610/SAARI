import SaariVerification.DifferentialPolynomials
import SaariVerification.InfinityAdjacentForcePolynomial

namespace SaariVerification

open Polynomial

set_option maxHeartbeats 3900000 in
/-- The signed cube of a square root has a third derivative whose
denominator is cleared by the fifth power of the root. -/
theorem signed_square_root_cube_third {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F) (β : F) :
    let B := β ^ 2
    D (D (D (β ^ 3))) * β ^ 5 = B * (-(3 / 8) * (D B) ^ 3 +
      (9 / 4) * B * D B * D (D B) + (3 / 2) * B ^ 2 * D (D (D B))) := by
  intro B
  simp only [B, D.leibniz_pow, D.leibniz, map_add D, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, D.map_one_eq_zero,
    show D (2 : F) = 0 from D.map_natCast 2, show D (3 : F) = 0 from D.map_natCast 3,
    mul_zero, zero_mul, zero_add, add_zero, map_zero]
  ring

set_option maxHeartbeats 8100000 in
/-- Evaluating at an affine parameter transports the high-order tangent
force identity to a polynomial identity over the differential constants. -/
theorem infinity_adjacent_force_residue_degrees {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (t β : F) (ht : D t = 1) (B T : (derivationConstantSubfield D)[X])
    (U ε : derivationConstantSubfield D) (hU : U ≠ 0)
    (hBval : aeval t B = β ^ 2) (hBpositive : 0 < B.natDegree)
    (hB : B.natDegree ≤ 2) (hT : T.natDegree ≤ 2)
    (hForce : (-2 * (U : F)) * D (D (D (β ^ 3))) * β ^ 5 = (ε : F) *
      (4 * D (aeval t T) * β ^ 2 - 3 * aeval t T * D (β ^ 2))) :
    B.natDegree = 1 ∧ ε ≠ 0 ∧ T.natDegree ≤ 1 := by
  let S := derivationConstantSubfield D
  letI : CharZero S := inferInstanceAs (CharZero ↥(derivationConstantSubfield D))
  let f : S[X] →ₐ[S] F := aeval t
  have hEvalD (p : S[X]) : D (f p) = f p.derivative := by
    change D (aeval t p) = aeval t p.derivative
    rw [derivation_aeval_constant_coefficients D t p, ht, mul_one]
  have hBval' : f B = β ^ 2 := hBval
  have hZero : B.derivative.derivative.derivative = 0 := by
    have h := iterate_derivative_eq_zero (show B.natDegree < 3 by omega)
    exact h
  have hCube := signed_square_root_cube_third D β
  dsimp only at hCube
  rw [← hBval'] at hCube
  simp only [hEvalD] at hCube
  rw [hZero, map_zero, mul_zero, add_zero] at hCube
  apply infinity_adjacent_force_polynomial_degrees B T U ε hU hBpositive hB hT
  apply aeval_injective_over_derivation_constants D t ht
  change f _ = f _
  have hConst (a : S) : f (C a) = S.subtype a := aeval_C t a
  have hNeg : f (C (-3 / 8 : S)) = -(3 / 8 : F) := by
    rw [hConst, map_div₀, map_neg, map_ofNat, map_ofNat, neg_div]
  have hPos : f (C (9 / 4 : S)) = (9 / 4 : F) := by
    rw [hConst, map_div₀, map_ofNat, map_ofNat]
  simp only [map_add, map_sub, map_mul, map_pow, hConst, map_neg, map_ofNat]
  rw [hConst U, hConst ε, hNeg, hPos, mul_assoc (-2 * S.subtype U), ← hCube]
  change _ = (ε : F) * (4 * f T.derivative * f B - 3 * f T * f B.derivative)
  rw [← hEvalD T, ← hEvalD B, hBval']
  simpa only [mul_assoc] using hForce

end SaariVerification
