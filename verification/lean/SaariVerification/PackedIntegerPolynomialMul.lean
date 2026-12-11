import SaariVerification.PolynomialCoefficientBound
import SaariVerification.CoefficientListReplay

namespace SaariVerification

open Polynomial

/-- Decode signed coefficients, using the representative in [-k,k]
for each residue modulo 2k+1. -/
private def unpackSigned (k : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, x =>
    let base := 2 * k + 1
    let shifted := x + k
    (shifted % base - k) :: unpackSigned k n (shifted / base)

private theorem polynomial_unpackSigned (k : ℕ) (p : ℤ[X]) (n : ℕ)
    (hSize : ∀ i ≥ n, p.coeff i = 0)
    (hBound : ∀ i, (p.coeff i).natAbs ≤ k) :
    polynomialOfCoefficients (unpackSigned k n (p.eval (2 * (k : ℤ) + 1))) = p := by
  induction n generalizing p with
  | zero =>
    have hp : p = 0 := Polynomial.ext fun i => (hSize i (Nat.zero_le i)).trans (coeff_zero i).symm
    simp [unpackSigned, polynomialOfCoefficients, hp]
  | succ n ih =>
    let B : ℤ := 2 * (k : ℤ) + 1
    have hB : 0 < B := by dsimp [B]; positivity
    have hEval : p.eval B + (k : ℤ) = (p.coeff 0 + k) + B * p.divX.eval B := by
      have he := congrArg (fun t : ℤ[X] => t.eval B) (X_mul_divX_add p)
      simp only [eval_add, eval_mul, eval_X, eval_C] at he
      omega
    have hLow : 0 ≤ p.coeff 0 + (k : ℤ) := by
      have h := hBound 0
      omega
    have hHigh : p.coeff 0 + (k : ℤ) < B := by
      have h := hBound 0
      dsimp [B]
      omega
    have hMod : (p.eval B + k) % B - k = p.coeff 0 := by
      rw [hEval, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hLow hHigh, add_sub_cancel_right]
    have hDiv : (p.eval B + k) / B = p.divX.eval B := by
      rw [hEval, Int.add_mul_ediv_left _ _ (ne_of_gt hB), Int.ediv_eq_zero_of_lt hLow hHigh, zero_add]
    have hTail := ih p.divX
      (fun i hi => by rw [coeff_divX]; exact hSize _ (by omega))
      (fun i => by rw [coeff_divX]; exact hBound (i + 1))
    change polynomialOfCoefficients
      (((p.eval B + k) % B - k) :: unpackSigned k n ((p.eval B + k) / B)) = p
    rw [hMod, hDiv, polynomialOfCoefficients, hTail, add_comm]
    exact X_mul_divX_add p

/-- Multiply ascending integer coefficient lists with a signed, carry-free
evaluation and decode. -/
def packedIntegerPolynomialMul (a b : List ℤ) : List ℤ :=
  let k := (a.map Int.natAbs).sum * (b.map Int.natAbs).sum
  let B : ℤ := 2 * (k : ℤ) + 1
  unpackSigned k (a.length + b.length + 1) (hornerCoefficients B a * hornerCoefficients B b)

theorem polynomialOfCoefficients_packedIntegerPolynomialMul (a b : List ℤ) :
    polynomialOfCoefficients (packedIntegerPolynomialMul a b) =
      polynomialOfCoefficients a * polynomialOfCoefficients b := by
  dsimp only [packedIntegerPolynomialMul]
  rw [← eval_polynomialOfCoefficients, ← eval_polynomialOfCoefficients, ← eval_mul]
  apply polynomial_unpackSigned
  · intro i hi
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_polynomialOfCoefficients_le a a.length (by omega))
      (natDegree_polynomialOfCoefficients_le b b.length (by omega)))).trans_lt (by omega)
  · intro i
    exact (coeff_natAbs_le_coefficientAbsSum _ i).trans
      ((coefficientAbsSum_mul_le _ _).trans (Nat.mul_le_mul
        (coefficientAbsSum_polynomialOfCoefficients_le a)
        (coefficientAbsSum_polynomialOfCoefficients_le b)))

end SaariVerification
