import SaariVerification.PolynomialSpecialization
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
An explicit polynomial Bézout identity follows from finite coefficient
checks. The coefficient convolution uses the short input as its first
argument so the checker need not inspect the zero tails.
-/
namespace SaariVerification

open Polynomial

variable {R : Type*} [CommSemiring R]

/-- The polynomial with coefficients listed in order of increasing degree. -/
noncomputable def polynomialOfCoefficients : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * polynomialOfCoefficients cs

theorem map_polynomialOfCoefficients {S : Type*} [CommSemiring S]
    (f : R →+* S) (cs : List R) :
    (polynomialOfCoefficients cs).map f = polynomialOfCoefficients (cs.map f) := by
  induction cs with
  | nil => simp [polynomialOfCoefficients]
  | cons c cs ih => simp [polynomialOfCoefficients, Polynomial.map_add, Polynomial.map_mul, ih]

theorem coeff_polynomialOfCoefficients (cs : List R) (i : ℕ) :
    (polynomialOfCoefficients cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [polynomialOfCoefficients]
  | cons c cs ih =>
    cases i with
    | zero => simp [polynomialOfCoefficients]
    | succ i => simp [polynomialOfCoefficients, Polynomial.coeff_X_mul, ih]

theorem leadingCoeff_polynomialOfCoefficients_append (cs : List R) {c : R} (hc : c ≠ 0) :
    (polynomialOfCoefficients (cs ++ [c])).leadingCoeff = c := by
  let p := polynomialOfCoefficients (cs ++ [c])
  have hLead : p.coeff cs.length = c := by
    change (polynomialOfCoefficients (cs ++ [c])).coeff cs.length = c
    rw [coeff_polynomialOfCoefficients, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  have hUpper : p.natDegree ≤ cs.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change (polynomialOfCoefficients (cs ++ [c])).coeff i = 0
    rw [coeff_polynomialOfCoefficients, List.getD_eq_default]
    simpa only [List.length_append, List.length_singleton] using hi
  have hLower : cs.length ≤ p.natDegree := le_natDegree_of_ne_zero (hLead.symm ▸ hc)
  change p.coeff p.natDegree = c
  rwa [hUpper.antisymm hLower]

/-- Coefficient of the product of two polynomials in coefficient-list form. -/
def coefficientConvolution : List R → List R → ℕ → R
  | [], _, _ => 0
  | c :: _, right, 0 => c * right.getD 0 0
  | c :: cs, right, i + 1 =>
    c * right.getD (i + 1) 0 + coefficientConvolution cs right i

theorem coeff_polynomialOfCoefficients_mul (left right : List R) (i : ℕ) :
    ((polynomialOfCoefficients left) * (polynomialOfCoefficients right)).coeff i =
      coefficientConvolution left right i := by
  induction left generalizing i with
  | nil => simp [polynomialOfCoefficients, coefficientConvolution]
  | cons c cs ih =>
    cases i with
    | zero => simp [polynomialOfCoefficients, coefficientConvolution, add_mul, mul_assoc,
        Polynomial.coeff_C_mul, coeff_polynomialOfCoefficients]
    | succ i => simp [polynomialOfCoefficients, coefficientConvolution, add_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_polynomialOfCoefficients, ih]

private theorem coefficientConvolution_eq_zero_of_length (left right : List R) (i : ℕ)
    (hi : left.length + right.length ≤ i) : coefficientConvolution left right i = 0 := by
  induction left generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at hi
    cases i with
    | zero => omega
    | succ i =>
      rw [coefficientConvolution, List.getD_eq_default _ _ (by omega : right.length ≤ i + 1),
        mul_zero, zero_add]
      exact ih i (by omega)

/-- A finite coefficient check proves the Bézout identity for the
    proposed multipliers, so their two polynomials are coprime. -/
theorem coprime_of_bezout_coefficients (p q s t : List R)
    (h : ∀ i : Fin (max (p.length + s.length) (q.length + t.length) + 1),
      coefficientConvolution p s i.val + coefficientConvolution q t i.val =
        if i.val = 0 then 1 else 0) :
    IsCoprime (polynomialOfCoefficients p) (polynomialOfCoefficients q) := by
  refine ⟨polynomialOfCoefficients s, polynomialOfCoefficients t, ?_⟩
  rw [mul_comm _ (polynomialOfCoefficients p), mul_comm _ (polynomialOfCoefficients q)]
  ext i
  rw [coeff_add, coeff_polynomialOfCoefficients_mul, coeff_polynomialOfCoefficients_mul, coeff_one]
  by_cases hi : i < max (p.length + s.length) (q.length + t.length) + 1
  · exact h ⟨i, hi⟩
  · have hp := (le_max_left (p.length + s.length) (q.length + t.length)).trans
      ((Nat.le_succ _).trans (le_of_not_gt hi))
    have hq := (le_max_right (p.length + s.length) (q.length + t.length)).trans
      ((Nat.le_succ _).trans (le_of_not_gt hi))
    rw [coefficientConvolution_eq_zero_of_length _ _ i hp,
      coefficientConvolution_eq_zero_of_length _ _ i hq, zero_add, if_neg (by omega)]

/-- A modular coefficient certificate for two integral polynomials
    gives rational coprimality when their leading coefficients survive. -/
theorem rationalCoprime_of_modular_bezout_coefficients {prime : ℕ} [Fact prime.Prime]
    (p q : List ℤ) (a b : ℤ) (s t : List (ZMod prime))
    (ha : (a : ZMod prime) ≠ 0) (hb : (b : ZMod prime) ≠ 0)
    (h : let p' := (p ++ [a]).map (Int.castRingHom (ZMod prime))
      let q' := (q ++ [b]).map (Int.castRingHom (ZMod prime))
      ∀ i : Fin (max (p'.length + s.length) (q'.length + t.length) + 1),
        coefficientConvolution p' s i.val + coefficientConvolution q' t i.val =
          if i.val = 0 then 1 else 0) :
    IsCoprime ((polynomialOfCoefficients (p ++ [a])).map (algebraMap ℤ ℚ))
      ((polynomialOfCoefficients (q ++ [b])).map (algebraMap ℤ ℚ)) := by
  let φ := Int.castRingHom (ZMod prime)
  have ha₀ : a ≠ 0 := fun h => ha (by simp [h])
  have hb₀ : b ≠ 0 := fun h => hb (by simp [h])
  apply coprime_over_fractionField_of_specialization φ
  · rw [leadingCoeff_polynomialOfCoefficients_append p ha₀]
    exact ha
  · rw [leadingCoeff_polynomialOfCoefficients_append q hb₀]
    exact hb
  · rw [map_polynomialOfCoefficients, map_polynomialOfCoefficients]
    exact coprime_of_bezout_coefficients _ _ s t h

end SaariVerification
