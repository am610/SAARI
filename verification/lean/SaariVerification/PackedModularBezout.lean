import SaariVerification.PolynomialCoefficientBound
import SaariVerification.CoefficientListReplay
import Mathlib.Algebra.Field.ZMod

namespace SaariVerification

open Polynomial

theorem natDegree_map_polynomialOfCoefficients {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (cs : List R) (n : ℕ) (hLength : cs.length ≤ n + 1)
    (hLead : f (cs.getD n 0) ≠ 0) : ((polynomialOfCoefficients cs).map f).natDegree = n := by
  apply le_antisymm (natDegree_map_le.trans (natDegree_polynomialOfCoefficients_le cs n hLength))
  apply le_natDegree_of_ne_zero
  rwa [Polynomial.coeff_map, coeff_polynomialOfCoefficients]

/-- A packed integer identity verifies a modular polynomial Bézout
certificate without expanding a quadratic-size coefficient convolution. -/
theorem modular_coprime_of_packed_bezout (p : ℕ) (a b u v carry : List ℤ) (base : ℤ) (hBase : base ≠ 0)
    (hBound : (a.map Int.natAbs).sum * (u.map Int.natAbs).sum +
      (b.map Int.natAbs).sum * (v.map Int.natAbs).sum + (1 + p * (carry.map Int.natAbs).sum) < base.natAbs)
    (hReplay : hornerCoefficients base a * hornerCoefficients base u +
      hornerCoefficients base b * hornerCoefficients base v = 1 + (p : ℤ) * hornerCoefficients base carry) :
    IsCoprime ((polynomialOfCoefficients a).map (Int.castRingHom (ZMod p)))
      ((polynomialOfCoefficients b).map (Int.castRingHom (ZMod p))) := by
  let A := polynomialOfCoefficients a
  let B := polynomialOfCoefficients b
  let U := polynomialOfCoefficients u
  let V := polynomialOfCoefficients v
  let W := polynomialOfCoefficients carry
  have h : A * U + B * V = 1 + C (p : ℤ) * W := by
    apply intPolynomial_eq_of_absSum_eval hBase
    · apply lt_of_le_of_lt _ hBound
      calc
        _ ≤ (coefficientAbsSum (A * U) + coefficientAbsSum (B * V)) +
            (coefficientAbsSum (1 : ℤ[X]) + coefficientAbsSum (C (p : ℤ) * W)) :=
          Nat.add_le_add (coefficientAbsSum_add_le _ _) (coefficientAbsSum_add_le _ _)
        _ ≤ (coefficientAbsSum A * coefficientAbsSum U + coefficientAbsSum B * coefficientAbsSum V) +
            (1 + p * coefficientAbsSum W) := by
          rw [show (1 : ℤ[X]) = C 1 from (map_one C).symm, coefficientAbsSum_C]
          have hW := coefficientAbsSum_mul_le (C (p : ℤ)) W
          rw [coefficientAbsSum_C, Int.natAbs_natCast] at hW
          exact Nat.add_le_add (Nat.add_le_add (coefficientAbsSum_mul_le A U) (coefficientAbsSum_mul_le B V))
            (Nat.add_le_add_left hW 1)
        _ ≤ _ :=
          Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul (coefficientAbsSum_polynomialOfCoefficients_le a) (coefficientAbsSum_polynomialOfCoefficients_le u))
            (Nat.mul_le_mul (coefficientAbsSum_polynomialOfCoefficients_le b) (coefficientAbsSum_polynomialOfCoefficients_le v)))
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ (coefficientAbsSum_polynomialOfCoefficients_le carry)) 1)
    · simpa only [eval_add, eval_mul, eval_C, eval_one, A, B, U, V, W, eval_polynomialOfCoefficients] using hReplay
  let f := Int.castRingHom (ZMod p)
  refine ⟨U.map f, V.map f, ?_⟩
  have hCast : f (p : ℤ) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hp : (C (p : ℤ)).map f = 0 := by
    rw [map_C, hCast, map_zero]
  have he := congrArg (Polynomial.mapRingHom f) h
  change (A * U + B * V).map f = (1 + C (p : ℤ) * W).map f at he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hp, zero_mul, add_zero] at he
  simpa only [mul_comm] using he

end SaariVerification
