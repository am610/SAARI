import SaariVerification.PackedIntegerPolynomialMul

namespace SaariVerification

open Polynomial

private def commonDenominator : List ℚ → ℕ
  | [] => 1
  | a :: as => a.den.lcm (commonDenominator as)

private theorem commonDenominator_pos (as : List ℚ) : 0 < commonDenominator as := by
  induction as with
  | nil => decide
  | cons a as ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero a.den_nz ih.ne')

private theorem den_dvd_commonDenominator (a : ℚ) (as : List ℚ) (ha : a ∈ as) :
    a.den ∣ commonDenominator as := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

private def integralCoefficients (as : List ℚ) (d : ℕ) : List ℤ :=
  as.map fun a => (d / a.den : ℕ) * (a.num : ℤ)

private theorem scaleCoefficients (as : List ℚ) (d : ℚ) :
    polynomialOfCoefficients (as.map (d * ·)) = C d * polynomialOfCoefficients as := by
  induction as with
  | nil => simp [polynomialOfCoefficients]
  | cons a as ih =>
    simp only [List.map_cons, polynomialOfCoefficients, map_mul, ih, mul_add]
    ring

private theorem map_integralCoefficients (as : List ℚ) :
    (polynomialOfCoefficients (integralCoefficients as (commonDenominator as))).map (Int.castRingHom ℚ) =
      C (commonDenominator as : ℚ) * polynomialOfCoefficients as := by
  rw [map_polynomialOfCoefficients, ← scaleCoefficients]
  congr 1
  simp only [integralCoefficients, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro a ha
  have hDen : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hMul : ((commonDenominator as / a.den : ℕ) : ℚ) * (a.den : ℚ) = (commonDenominator as : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (den_dvd_commonDenominator a as ha)
  have hNum : (a.num : ℚ) = (a.den : ℚ) * a :=
    ((eq_div_iff hDen).mp (Rat.num_div_den a).symm).symm.trans (mul_comm _ _)
  simp only [map_mul]
  change ((commonDenominator as / a.den : ℕ) : ℚ) * (a.num : ℚ) = (commonDenominator as : ℚ) * a
  rw [hNum, ← mul_assoc, hMul]

/-- Multiply rational coefficients using one denominator per input list.
Integer packing then avoids repeated rational normalizations in convolution. -/
def packedRationalPolynomialMul (a b : List ℚ) : List ℚ :=
  let da := commonDenominator a
  let db := commonDenominator b
  (packedIntegerPolynomialMul (integralCoefficients a da) (integralCoefficients b db)).map
    fun z : ℤ => (z : ℚ) / ((da : ℚ) * (db : ℚ))

theorem polynomialOfCoefficients_packedRationalPolynomialMul (a b : List ℚ) :
    polynomialOfCoefficients (packedRationalPolynomialMul a b) =
      polynomialOfCoefficients a * polynomialOfCoefficients b := by
  let d := (commonDenominator a : ℚ) * (commonDenominator b : ℚ)
  have hDen : d ≠ 0 := by
    have ha : (commonDenominator a : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos a).ne'
    have hb : (commonDenominator b : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos b).ne'
    exact mul_ne_zero ha hb
  let cs := packedIntegerPolynomialMul (integralCoefficients a (commonDenominator a))
    (integralCoefficients b (commonDenominator b))
  have hMap : (cs.map fun z : ℤ => (z : ℚ) / d) = (cs.map (Int.castRingHom ℚ)).map (d⁻¹ * ·) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro z _
    change (z : ℚ) / d = d⁻¹ * (z : ℚ)
    rw [div_eq_mul_inv, mul_comm]
  change polynomialOfCoefficients (cs.map fun z : ℤ => (z : ℚ) / d) = _
  rw [hMap, scaleCoefficients, ← map_polynomialOfCoefficients]
  dsimp only [cs]
  rw [polynomialOfCoefficients_packedIntegerPolynomialMul, Polynomial.map_mul,
    map_integralCoefficients, map_integralCoefficients]
  calc
    _ = C d⁻¹ * C d * (polynomialOfCoefficients a * polynomialOfCoefficients b) := by
      dsimp only [d]
      rw [map_mul]
      ac_rfl
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ hDen, map_one, one_mul]

end SaariVerification
