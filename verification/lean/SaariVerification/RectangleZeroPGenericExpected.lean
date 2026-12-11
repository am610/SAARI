import SaariVerification.RectangleZeroPGenericCertificates
import SaariVerification.RectangleZeroPGenericMagnitude
import SaariVerification.PolynomialPackReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

/-- Separate the nonzero scalar and the three geometric powers from
the eliminated order-six, order-eight and order-ten numerators. -/
structure GenericTaylorFactor where
  scalar : ℤ
  parameterPower : ℕ
  widthPower : ℕ
  diagonalPower : ℕ

noncomputable def GenericTaylorFactor.polynomial (c : GenericTaylorFactor) : ℤ[X] :=
  C c.scalar * X ^ c.parameterPower * (1 - X ^ 2) ^ c.widthPower * (1 + X ^ 2) ^ c.diagonalPower

def GenericTaylorFactor.eval (c : GenericTaylorFactor) (u : ℤ) : ℤ :=
  c.scalar * u ^ c.parameterPower * (1 - u ^ 2) ^ c.widthPower * (1 + u ^ 2) ^ c.diagonalPower

theorem GenericTaylorFactor.eval_eq (c : GenericTaylorFactor) (u : ℤ) :
    c.polynomial.eval u = c.eval u := by
  simp [GenericTaylorFactor.polynomial, GenericTaylorFactor.eval]

def GenericTaylorFactor.size (c : GenericTaylorFactor) : ℕ :=
  c.scalar.natAbs * 2 ^ c.widthPower * 2 ^ c.diagonalPower

private theorem genericTaylorFactor_size (c : GenericTaylorFactor) :
    coefficientAbsSum c.polynomial ≤ c.size := by
  let M := CoefficientMagnitude.integerPolynomial
  have hX : M.size (X : ℤ[X]) = 1 := coefficientAbsSum_X
  have hXX : M.size ((X : ℤ[X]) ^ 2) ≤ 1 := by simpa only [hX] using M.pow_le X 2
  have hA := (M.sub_le 1 (X ^ 2)).trans (Nat.add_le_add M.one hXX)
  have hD := (M.add 1 (X ^ 2)).trans (Nat.add_le_add M.one hXX)
  have hSc : M.size (C c.scalar) = c.scalar.natAbs := coefficientAbsSum_C _
  have m {p q : ℤ[X]} {a b : ℕ} (hp : M.size p ≤ a) (hq : M.size q ≤ b) : M.size (p * q) ≤ a * b :=
    (M.mul _ _).trans (Nat.mul_le_mul hp hq)
  have power {p : ℤ[X]} {a : ℕ} (hp : M.size p ≤ a) (n : ℕ) : M.size (p ^ n) ≤ a ^ n :=
    (M.pow_le _ _).trans (Nat.pow_le_pow_left hp _)
  simpa only [GenericTaylorFactor.size, one_pow, mul_one] using
    m (m (m hSc.le (power hX.le c.parameterPower)) (power hA c.widthPower)) (power hD c.diagonalPower)

private def genericScale (order normalizer : ℕ) : ℤ :=
  ((16 * Nat.factorial 11) ^ (5 * (order - 1) + order) / (normalizer * Nat.factorial order) : ℕ)

def genericSixthFactor : GenericTaylorFactor := ⟨genericScale 6 4, 26, 27, 24⟩
def genericEighthFactor : GenericTaylorFactor := ⟨-genericScale 8 8, 36, 36, 33⟩
def genericTenthFactor : GenericTaylorFactor := ⟨genericScale 10 8, 46, 45, 42⟩

noncomputable def genericExpected (c : GenericTaylorFactor) (rows : List (List ℤ)) : ℤ[X][X] :=
  zeroPGenericDenominator * C c.polynomial * bivariateOfCoefficientRows rows

theorem genericExpected_degree (c : GenericTaylorFactor) (rows : List (List ℤ)) (m : ℕ)
    (hRows : rows.length ≤ m + 1) : (genericExpected c rows).natDegree ≤ 2 + m := by
  have hDen : zeroPGenericDenominator.natDegree ≤ 2 := by
    unfold zeroPGenericDenominator zeroPRatioQuadratic
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using natDegree_X_pow_le (R := ℤ[X]) 2)
      · exact natDegree_mul_le.trans (by simp)
    · simp
  have hPoly : (bivariateOfCoefficientRows rows).natDegree ≤ m := by
    apply natDegree_polynomialOfCoefficients_le
    simpa only [List.length_map] using hRows
  unfold genericExpected
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (by simpa only [natDegree_C, Nat.add_zero] using hDen)) hPoly)

theorem genericExpected_magnitude (step : ℕ) (c : GenericTaylorFactor) (rows : List (List ℤ)) :
    coefficientAbsSum (packBivariate step (genericExpected c rows)) ≤
      2 ^ 20 * c.size * coefficientRowsAbsBound rows := by
  let M := genericCoefficientMagnitude step
  change M.size (zeroPGenericDenominator * C c.polynomial * bivariateOfCoefficientRows rows) ≤ _
  have hC := (genericCoefficientMagnitude_C step c.polynomial).trans (genericTaylorFactor_size c)
  have hR := genericCoefficientMagnitude_rows step rows
  exact (M.mul _ _).trans (Nat.mul_le_mul ((M.mul _ _).trans (Nat.mul_le_mul (genericDelta_size step) hC)) hR)

theorem GenericTaylorFactor.eval_ne_zero (c : GenericTaylorFactor) (hSc : c.scalar ≠ 0)
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    c.polynomial.eval₂ (Int.castRingHom ℂ) (t : ℂ) ≠ 0 := by
  have a : (1 - (t : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (by nlinarith only [sq_nonneg t, mul_pos ht (sub_pos.mpr ht₁), ht, ht₁] :
      (1 : ℝ) ≠ t ^ 2))
  have d : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have u : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hC : (Int.castRingHom ℂ) c.scalar ≠ 0 := (map_ne_zero_iff _ Int.cast_injective).mpr hSc
  simp only [GenericTaylorFactor.polynomial, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X, eval₂_one, eval₂_C]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ u)) (pow_ne_zero _ a)) (pow_ne_zero _ d)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
