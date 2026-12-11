import SaariVerification.FiniteTriangleAngularCoefficientRows
import SaariVerification.ComputablePolynomial

namespace SaariVerification

open Polynomial

namespace AngularLinearFactor

/-- Synthetic division of ascending coefficient lists by X or X-1. The
remainder and quotient use only addition in the coefficient ring. -/
def divide {S : Type*} [Zero S] [Add S] (one : Bool) : List S → S × List S
  | [] => (0, [])
  | a :: xs =>
    let (r, q) := divide one xs
    (if one then a + r else a, r :: q)

def check {S : Type*} [Zero S] [Add S] [DecidableEq S] (one : Bool) : ℕ → List S → Bool
  | 0, _ => true
  | k+1, xs =>
    let (r, q) := divide one xs
    decide (r = 0) && check one k q

private noncomputable def factor (S : Type*) [CommRing S] (one : Bool) : S[X] := if one then X - 1 else X

private theorem division {S : Type*} [CommRing S] (one : Bool) (xs : List S) :
    polynomialOfCoefficients xs = factor S one * polynomialOfCoefficients (divide one xs).2 +
      C (divide one xs).1 := by
  induction xs with
  | nil => simp [divide, polynomialOfCoefficients]
  | cons a xs ih =>
    obtain ⟨r, qs, eq⟩ : ∃ r qs, divide one xs = (r, qs) := ⟨_, _, rfl⟩
    rw [eq] at ih
    cases one <;> simp only [divide, eq, polynomialOfCoefficients, Bool.false_eq_true, if_false, if_true,
      factor, Prod.fst, Prod.snd, map_add] at *
    all_goals rw [ih]; ring

private theorem dvd_of_check {S : Type*} [CommRing S] [DecidableEq S]
    (one : Bool) (k : ℕ) (xs : List S) (hc : check one k xs = true) :
    factor S one ^ k ∣ polynomialOfCoefficients xs := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, qs, eq⟩ : ∃ r qs, divide one xs = (r, qs) := ⟨_, _, rfl⟩
    simp only [check, eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w, hw⟩ := ih qs hc.2
    refine ⟨w, ?_⟩
    rw [division one xs, eq]
    simp only [hc.1, map_zero, add_zero, hw, pow_succ']
    ring

/-- A closed integer-list calculation verifies divisibility at every value
of the profile root, in any commutative ring. -/
theorem row_dvd {R : Type*} [CommRing R] (a : R) (cs : List (List ℤ)) (one : Bool) (k : ℕ)
    (hc : check one k (cs.map ComputablePolynomial.ofList) = true) :
    (if one then (X - 1 : R[X]) else X) ^ k ∣ triangleAngularExactRow a cs := by
  let f := ComputablePolynomial.eval₂ (Int.castRingHom R) a
  obtain ⟨w, hw⟩ := dvd_of_check one k _ hc
  refine ⟨w.map f, ?_⟩
  have he := congrArg (Polynomial.map f) hw
  rw [Polynomial.map_mul, Polynomial.map_pow, map_polynomialOfCoefficients, List.map_map] at he
  have hf (xs : List ℤ) : f (ComputablePolynomial.ofList xs) =
      (polynomialOfCoefficients xs).eval₂ (Int.castRingHom R) a := by
    change (ComputablePolynomial.toPolynomial _).eval₂ _ _ = _
    rw [ComputablePolynomial.toPolynomial_ofList]
  simp only [Function.comp_def, hf] at he
  cases one <;> simpa only [triangleAngularExactRow, factor, if_true, Bool.false_eq_true, if_false,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] using he

end AngularLinearFactor
end SaariVerification
