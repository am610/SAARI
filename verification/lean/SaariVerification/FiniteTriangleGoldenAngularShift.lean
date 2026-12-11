import SaariVerification.FiniteTriangleAngularChartGeometry
import SaariVerification.FiniteTriangleAngularCoefficientRows

namespace SaariVerification.GoldenAngularShift

open Polynomial

/-- Represent an integer in the golden profile ring by a + bφ.
Multiplication by φ and by φ-1 use only addition and subtraction. -/
def shape : List ℤ → ℤ × ℤ
  | [] => (0, 0)
  | c :: cs => let (r, s) := shape cs; (c+s, r+s)

def value {K : Type*} [Field K] (φ : K) (v : ℤ × ℤ) : K := v.1 + v.2 * φ

theorem shape_value {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (cs : List ℤ) :
    value φ (shape cs) = (polynomialOfCoefficients cs).eval₂ (Int.castRingHom K) φ := by
  induction cs with
  | nil => simp [value, shape, polynomialOfCoefficients]
  | cons c cs ih =>
    rw [polynomialOfCoefficients, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ← ih]
    simp only [shape, value, Int.cast_add, Int.coe_castRingHom]
    linear_combination -(↑(shape cs).2 : K) * hφ

private def divide : List (ℤ × ℤ) → (ℤ × ℤ) × List (ℤ × ℤ)
  | [] => ((0, 0), [])
  | c :: xs =>
    let (r, q) := divide xs
    ((c.1 + r.2 - r.1, c.2 + r.1), r :: q)

def check : ℕ → List (ℤ × ℤ) → Bool
  | 0, _ => true
  | k+1, xs =>
    let (r, q) := divide xs
    decide (r = (0, 0)) && check k q

private noncomputable def poly {K : Type*} [Field K] (φ : K) (xs : List (ℤ × ℤ)) : K[X] :=
  polynomialOfCoefficients (xs.map (value φ))

private theorem division {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (xs : List (ℤ × ℤ)) :
    poly φ xs = (X - C (φ-1)) * poly φ (divide xs).2 + C (value φ (divide xs).1) := by
  induction xs with
  | nil => simp [poly, polynomialOfCoefficients, divide, value]
  | cons c xs ih =>
    obtain ⟨r, qs, eq⟩ : ∃ r qs, divide xs = (r, qs) := ⟨_, _, rfl⟩
    rw [eq] at ih
    have step : value φ (c.1 + r.2 - r.1, c.2 + r.1) = value φ c + (φ-1) * value φ r := by
      simp only [value, Int.cast_sub, Int.cast_add]
      linear_combination -(↑r.2 : K) * hφ
    simp only [divide, eq, Prod.fst, Prod.snd, poly, List.map_cons, polynomialOfCoefficients] at *
    rw [ih, step, map_add, map_mul]
    ring

private theorem dvd_check {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (k : ℕ) (xs : List (ℤ × ℤ)) (hc : check k xs = true) :
    (X - C (φ-1)) ^ k ∣ poly φ xs := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, qs, eq⟩ : ∃ r qs, divide xs = (r, qs) := ⟨_, _, rfl⟩
    simp only [check, eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w, hw⟩ := ih qs hc.2
    refine ⟨w, ?_⟩
    rw [division φ hφ xs, eq]
    simp only [hc.1, value, Prod.fst, Prod.snd, Int.cast_zero, zero_mul, add_zero, map_zero, hw, pow_succ']
    ring

def checkRow (k : ℕ) (cs : List (List ℤ)) : Bool := check k (cs.map shape)

theorem row_dvd {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (cs : List (List ℤ)) (k : ℕ) (hc : checkRow k cs = true) :
    (X - C (φ-1)) ^ k ∣ triangleAngularExactRow φ cs := by
  simpa only [poly, List.map_map, Function.comp_def, shape_value φ hφ, triangleAngularExactRow]
    using dvd_check φ hφ k (cs.map shape) hc

end SaariVerification.GoldenAngularShift
