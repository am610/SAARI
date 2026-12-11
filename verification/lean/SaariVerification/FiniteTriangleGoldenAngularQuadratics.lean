import SaariVerification.FiniteTriangleGoldenAngularShift
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.GoldenAngularQuadratic

open Polynomial GoldenAngularShift

abbrev Pair := ℤ × ℤ

private def plus (a b : Pair) : Pair := (a.1 + b.1, a.2 + b.2)
private def neg (a : Pair) : Pair := (-a.1, -a.2)
private def twice (a : Pair) : Pair := (2 * a.1, 2 * a.2)
private def shift (a : Pair) : Pair := (a.2 - a.1, a.1)

private def update (i : Fin 3) (c u v : Pair) : Pair × Pair :=
  if i = 0 then (plus c (shift v), u)
  else (plus c (neg (shift v)), plus u (twice (if i = 1 then v else shift v)))

private def divide (i : Fin 3) : List Pair → (Pair × Pair) × List Pair
  | [] => (((0, 0), (0, 0)), [])
  | c :: cs =>
    let ((u, v), qs) := divide i cs
    (update i c u v, v :: qs)

private def check (i : Fin 3) : ℕ → List Pair → Bool
  | 0, _ => true
  | k+1, xs =>
    let (r, q) := divide i xs
    decide (r = ((0,0),(0,0))) && check i k q

def checkRow (i : Fin 3) (k : ℕ) (cs : List (List ℤ)) : Bool := check i k (cs.map shape)

private noncomputable def poly {K : Type*} [Field K] (φ : K) (xs : List Pair) : K[X] :=
  polynomialOfCoefficients (xs.map (value φ))

private theorem update_spec {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (c u v : Pair) :
    C (value φ c) + X * (C (value φ u) + X * C (value φ v)) =
      finiteTriangleScaleBoundaryFactor (φ-1) z ⟨i.val+3, by omega⟩ * C (value φ v) +
      (C (value φ (update i c u v).1) + X * C (value φ (update i c u v).2)) := by
  have hs : value φ (shift v) = (φ-1) * value φ v := by
    simp only [value, shift, Int.cast_sub]
    linear_combination -(v.2 : K) * hφ
  have hplus (a b : Pair) : value φ (plus a b) = value φ a + value φ b := by
    simp [value, plus]; ring
  have hneg (a : Pair) : value φ (neg a) = -value φ a := by simp [value, neg, add_comm]
  have htwo (a : Pair) : value φ (twice a) = 2 * value φ a := by
    simp [value, twice]; ring
  fin_cases i
  · change _ = (X^2 - C (φ-1)) * _ + (C (value φ (plus c (shift v))) + X * C (value φ u))
    rw [hplus, hs, map_add, map_mul]
    ring
  · change _ = (X^2 - 2*X + C (φ-1)) * _ +
      (C (value φ (plus c (neg (shift v)))) + X * C (value φ (plus u (twice v))))
    simp only [hplus, hneg, htwo, hs, map_add, map_neg, map_mul, map_ofNat]
    ring
  · change _ = (X^2 - C (2*(φ-1))*X + C (φ-1)) * _ +
      (C (value φ (plus c (neg (shift v)))) + X * C (value φ (plus u (twice (shift v)))))
    simp only [hplus, hneg, htwo, hs, map_add, map_neg, map_mul, map_ofNat]
    ring

private theorem division {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (xs : List Pair) :
    poly φ xs = finiteTriangleScaleBoundaryFactor (φ-1) z ⟨i.val+3, by omega⟩ *
      poly φ (divide i xs).2 +
      (C (value φ (divide i xs).1.1) + X * C (value φ (divide i xs).1.2)) := by
  induction xs with
  | nil => simp [poly, polynomialOfCoefficients, divide, value]
  | cons c cs ih =>
    obtain ⟨⟨u, v⟩, qs, he⟩ : ∃ r qs, divide i cs = (r, qs) := ⟨_, _, rfl⟩
    rw [he] at ih
    change C (value φ c) + X * poly φ cs = _
    simp only [divide, he, Prod.fst, Prod.snd]
    change _ = _ * (C (value φ v) + X * poly φ qs) + _
    rw [ih]
    linear_combination update_spec φ z hφ i c u v

private theorem dvd_check {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (k : ℕ) (xs : List Pair) (hc : check i k xs = true) :
    finiteTriangleScaleBoundaryFactor (φ-1) z ⟨i.val+3, by omega⟩ ^ k ∣ poly φ xs := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, qs, he⟩ : ∃ r qs, divide i xs = (r, qs) := ⟨_, _, rfl⟩
    simp only [check, he, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w, hw⟩ := ih qs hc.2
    refine ⟨w, ?_⟩
    rw [division φ z hφ i xs, he]
    simp only [hc.1, Prod.fst, Prod.snd, value, Int.cast_zero, zero_mul, add_zero, map_zero,
      mul_zero, zero_add, hw, pow_succ', mul_assoc]

theorem row_dvd {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (cs : List (List ℤ)) (k : ℕ) (hc : checkRow i k cs = true) :
    finiteTriangleScaleBoundaryFactor (φ-1) z ⟨i.val+3, by omega⟩ ^ k ∣ triangleAngularExactRow φ cs := by
  simpa only [poly, List.map_map, Function.comp_def, shape_value φ hφ, triangleAngularExactRow]
    using dvd_check φ z hφ i k (cs.map shape) hc

end SaariVerification.GoldenAngularQuadratic
