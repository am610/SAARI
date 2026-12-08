import SaariVerification.BezoutPolynomialCertificate
import Mathlib.Algebra.Polynomial.Inductions

/-!
Natural-coefficient polynomials with digits below a base are determined
by evaluation at that base. This lets the kernel check dense modular
Bézout certificates with a single exact integer equality.
-/
namespace SaariVerification

open Polynomial

/-- Evaluate ascending natural coefficients by Horner's rule. -/
def evalNaturalCoefficients (base : ℕ) (coeffs : List ℕ) : ℕ :=
  coeffs.reverse.foldl (fun value digit => digit + base * value) 0

theorem eval_polynomialOfNaturalCoefficients (base : ℕ) (coeffs : List ℕ) :
    (polynomialOfCoefficients coeffs).eval base = evalNaturalCoefficients base coeffs := by
  induction coeffs with
  | nil => simp [polynomialOfCoefficients, evalNaturalCoefficients]
  | cons c cs ih =>
    simp only [polynomialOfCoefficients, eval_add, eval_C, eval_mul, eval_X, ih,
      evalNaturalCoefficients, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem natEval_injective_of_coefficient_bound {base : ℕ} (hb : 0 < base)
    {p q : ℕ[X]} (hp : ∀ i, p.coeff i < base) (hq : ∀ i, q.coeff i < base)
    (he : p.eval base = q.eval base) : p = q := by
  have hStep {p q : ℕ[X]} (hp : p.coeff 0 < base) (hq : q.coeff 0 < base)
      (he : p.eval base = q.eval base) : p.coeff 0 = q.coeff 0 ∧
        p.divX.eval base = q.divX.eval base := by
    have hEval (p : ℕ[X]) : p.eval base = base * p.divX.eval base + p.coeff 0 := by
      have h := congrArg (fun q : ℕ[X] => q.eval base) (X_mul_divX_add p)
      simpa only [eval_add, eval_mul, eval_C, eval_X] using h.symm
    have hMod (p : ℕ[X]) (hc : p.coeff 0 < base) : p.eval base % base = p.coeff 0 := by
      rw [hEval, Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hc]
    have hc : p.coeff 0 = q.coeff 0 := by rw [← hMod p hp, ← hMod q hq, he]
    rw [hEval p, hEval q, hc] at he
    exact ⟨hc, Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he)⟩
  ext i
  induction i generalizing p q with
  | zero => exact (hStep (hp 0) (hq 0) he).1
  | succ i ih =>
    have hTail := ih
      (fun j => by rw [coeff_divX]; exact hp (j + 1))
      (fun j => by rw [coeff_divX]; exact hq (j + 1))
      (hStep (hp 0) (hq 0) he).2
    simpa only [coeff_divX] using hTail

private theorem getD_mod_le {base : ℕ} (hb : 0 < base) (cs : List ℕ) (i : ℕ) :
    (cs.map (· % base)).getD i 0 ≤ base - 1 := by
  by_cases h : i < cs.length
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h), List.getElem_map]
    have he := Nat.mod_lt cs[i] hb
    omega
  · rw [List.getD_eq_default]
    · exact Nat.zero_le _
    · simpa only [List.length_map] using le_of_not_gt h

private theorem natural_convolution_le (left right : List ℕ) (bound i : ℕ)
    (hl : ∀ n, left.getD n 0 ≤ bound) (hr : ∀ n, right.getD n 0 ≤ bound) :
    coefficientConvolution left right i ≤ left.length * bound ^ 2 := by
  induction left generalizing i with
  | nil => simp [coefficientConvolution]
  | cons a as ih =>
    have ha : a ≤ bound := hl 0
    have hTail (j : ℕ) : as.getD j 0 ≤ bound := hl (j + 1)
    have hHead (j : ℕ) : a * right.getD j 0 ≤ bound ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul ha (hr j)
    rw [List.length_cons, Nat.add_mul, one_mul]
    cases i with
    | zero =>
      exact (hHead 0).trans (Nat.le_add_left _ _)
    | succ i =>
      change a * right.getD (i + 1) 0 + coefficientConvolution as right i ≤ _
      rw [add_comm]
      exact Nat.add_le_add (ih i hTail) (hHead (i + 1))

/-- An exact evaluation certificate proves the modular Bézout identity
    after bounding every coefficient below the evaluation base. -/
theorem coprime_of_modular_evaluation_certificate
    {prime base quotientBound : ℕ} (hPrime : 0 < prime) (hQuotient : 0 < quotientBound)
    (p q s t quotients : List ℕ)
    (hProductBound : (p.length + q.length) * (prime - 1) ^ 2 < base)
    (hWitnessBound : 1 + prime * (quotientBound - 1) < base)
    (hEval :
      evalNaturalCoefficients base (p.map (· % prime)) *
        evalNaturalCoefficients base (s.map (· % prime)) +
      evalNaturalCoefficients base (q.map (· % prime)) *
        evalNaturalCoefficients base (t.map (· % prime)) =
        1 + prime * evalNaturalCoefficients base (quotients.map (· % quotientBound))) :
    IsCoprime (polynomialOfCoefficients (p.map (Nat.castRingHom (ZMod prime))))
      (polynomialOfCoefficients (q.map (Nat.castRingHom (ZMod prime)))) := by
  let pp := polynomialOfCoefficients (p.map (· % prime))
  let qq := polynomialOfCoefficients (q.map (· % prime))
  let ss := polynomialOfCoefficients (s.map (· % prime))
  let tt := polynomialOfCoefficients (t.map (· % prime))
  let uu := polynomialOfCoefficients (quotients.map (· % quotientBound))
  have hLeft (i : ℕ) : (pp * ss + qq * tt).coeff i < base := by
    change ((polynomialOfCoefficients (p.map (· % prime))) *
        (polynomialOfCoefficients (s.map (· % prime))) +
      (polynomialOfCoefficients (q.map (· % prime))) *
        (polynomialOfCoefficients (t.map (· % prime)))).coeff i < base
    rw [coeff_add, coeff_polynomialOfCoefficients_mul, coeff_polynomialOfCoefficients_mul]
    refine (Nat.add_le_add
      (natural_convolution_le _ _ (prime - 1) i (getD_mod_le hPrime p) (getD_mod_le hPrime s))
      (natural_convolution_le _ _ (prime - 1) i (getD_mod_le hPrime q) (getD_mod_le hPrime t))).trans_lt ?_
    simpa only [List.length_map, add_mul] using hProductBound
  have hRight (i : ℕ) : (1 + C prime * uu).coeff i < base := by
    rw [coeff_add, coeff_one, coeff_C_mul]
    change (if i = 0 then 1 else 0) + prime *
      (polynomialOfCoefficients (quotients.map (· % quotientBound))).coeff i < base
    rw [coeff_polynomialOfCoefficients]
    exact (Nat.add_le_add (by split <;> decide)
      (Nat.mul_le_mul_left _ (getD_mod_le hQuotient quotients i))).trans_lt hWitnessBound
  have hPoly : pp * ss + qq * tt = 1 + C prime * uu := by
    apply natEval_injective_of_coefficient_bound (Nat.zero_lt_of_lt hProductBound) hLeft hRight
    simpa only [pp, qq, ss, tt, uu, eval_add, eval_mul, eval_one, eval_C,
      eval_polynomialOfNaturalCoefficients] using hEval
  let f := Nat.castRingHom (ZMod prime)
  have hMap (cs : List ℕ) :
      (polynomialOfCoefficients (cs.map (· % prime))).map f =
        polynomialOfCoefficients (cs.map f) := by
    rw [map_polynomialOfCoefficients, List.map_map]
    congr 1
    exact List.map_congr_left (fun a _ => ZMod.natCast_mod a prime)
  have hReduction := congrArg (Polynomial.map f) hPoly
  have hCast : f prime = 0 := ZMod.natCast_self prime
  simp only [pp, qq, ss, tt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_C, hMap, hCast, C_0, zero_mul, add_zero] at hReduction
  refine ⟨polynomialOfCoefficients (s.map f), polynomialOfCoefficients (t.map f), ?_⟩
  rw [mul_comm _ (polynomialOfCoefficients (p.map f)),
    mul_comm _ (polynomialOfCoefficients (q.map f))]
  exact hReduction

end SaariVerification
