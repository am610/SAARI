import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-!
The limiting inertia forces a second root of the leading square when
one large component varies and the exterior root constraints hold.
-/
namespace SaariVerification

open Polynomial

/-- The leading square has two distinct roots once one large component
    is nonconstant. If there were a single root, the two exterior affine
    expressions differing by that large component would both be constant. -/
theorem adjacent_leading_square_two_distinct_roots {k : Type*} [Field k] [CharZero k]
    (h l x y B s : k[X]) (a b c d I : k) (ha : a ≠ 0)
    (hh : h = C a * X + C b) (hx : x = C c * X + C d)
    (hB : B = h * s) (hI₀ : I ≠ 0)
    (hInertia : 3 * x * y - h * y - l * x - h * l = C (4 * I))
    (hRoot : ∀ t : k, B.eval t ≠ 0 → x.eval t ≠ 0 ∧ (x - h).eval t ≠ 0) :
    ∃ v w : k, v ≠ w ∧ B.eval v = 0 ∧ B.eval w = 0 := by
  let q := -b / a
  have hEvalH (t : k) : h.eval t = a * t + b := by rw [hh]; simp
  have hEvalX (t : k) : x.eval t = c * t + d := by rw [hx]; simp
  have hEvalDiff (t : k) : (x - h).eval t = (c - a) * t + (d - b) := by
    rw [eval_sub, hEvalX, hEvalH]
    ring
  have hHq : h.eval q = 0 := by
    rw [hEvalH]
    dsimp only [q]
    rw [mul_comm a, div_mul_cancel₀ _ ha, neg_add_cancel]
  have hBq : B.eval q = 0 := by rw [hB, eval_mul, hHq, zero_mul]
  have hXq : x.eval q ≠ 0 := by
    intro hZero
    have h := congrArg (eval q) hInertia
    have he : (4 : k) * I ≠ 0 := mul_ne_zero (by norm_num) hI₀
    apply he
    simpa [hZero, hHq] using h.symm
  have hDiffq : (x - h).eval q ≠ 0 := by
    simpa only [eval_sub, hHq, sub_zero] using hXq
  by_contra! hNo
  have hUnique (v : k) (hv : B.eval v = 0) : v = q := by
    by_contra hn
    exact hNo v q hn hv hBq
  have hSlope (P : k[X]) (u v : k) (he : ∀ t : k, P.eval t = u * t + v)
      (hq : P.eval q ≠ 0) (hP : ∀ t : k, B.eval t ≠ 0 → P.eval t ≠ 0) : u = 0 := by
    by_contra hu
    let t := -v / u
    have ht : P.eval t = 0 := by
      rw [he]
      dsimp only [t]
      rw [mul_comm u, div_mul_cancel₀ _ hu, neg_add_cancel]
    have hBt : B.eval t = 0 := by
      by_contra hNZ
      exact hP t hNZ ht
    exact hq (hUnique t hBt ▸ ht)
  have hc : c = 0 := hSlope x c d hEvalX hXq (fun v hv => (hRoot v hv).1)
  have hca : c - a = 0 :=
    hSlope (x - h) (c - a) (d - b) hEvalDiff hDiffq (fun v hv => (hRoot v hv).2)
  exact ha ((sub_eq_zero.mp hca).symm.trans hc)

/-- A nonzero polynomial of degree at most two with two distinct
    finite roots is a nonzero constant times their two linear factors. -/
theorem polynomial_factor_two_distinct_roots_of_natDegree_le_two {k : Type*} [Field k]
    (B : k[X]) (hB : B ≠ 0) (hDegree : B.natDegree ≤ 2)
    (v w : k) (hvw : v ≠ w) (hv : B.eval v = 0) (hw : B.eval w = 0) :
    ∃ c : k, c ≠ 0 ∧ B = C c * (X - C v) * (X - C w) := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot B v from hv)
  have hwQ : Q.eval w = 0 := by
    have hw' := hw
    rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hw'
    exact (mul_eq_zero.mp hw').resolve_left (sub_ne_zero.mpr hvw.symm)
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr (show IsRoot Q w from hwQ)
  have hS₀ : S ≠ 0 := by
    intro h
    exact hB (by rw [hQ, hS, h, mul_zero, mul_zero])
  have hSdeg : S.natDegree = 0 := by
    rw [hQ, hS, natDegree_mul (X_sub_C_ne_zero v) (mul_ne_zero (X_sub_C_ne_zero w) hS₀),
      natDegree_mul (X_sub_C_ne_zero w) hS₀, natDegree_X_sub_C, natDegree_X_sub_C] at hDegree
    omega
  have hConst := eq_C_of_natDegree_eq_zero hSdeg
  refine ⟨S.coeff 0, ?_, ?_⟩
  · intro h
    exact hS₀ (by rw [hConst, h, C_0])
  · calc
      B = (X - C v) * ((X - C w) * S) := by rw [hQ, hS]
      _ = (X - C v) * ((X - C w) * C (S.coeff 0)) :=
        congrArg (fun T => (X - C v) * ((X - C w) * T)) hConst
      _ = _ := by ring

/-- A nonzero affine leading square cannot cover the roots of two
    varying exterior factors with a fixed nonzero difference. This
    excludes a moving exterior body when the limiting triple is fixed
    and the leading square is affine. -/
theorem adjacent_affine_leading_square_fixed_gap_false {k : Type*} [Field k] [CharZero k]
    (x B : k[X]) (a b h c d : k) (ha : a ≠ 0) (hh : h ≠ 0)
    (hx : x = C a * X + C b) (hB : B = C c * X + C d) (hB₀ : B ≠ 0)
    (hRoots : ∀ t : k, B.eval t ≠ 0 → x.eval t ≠ 0 ∧ (x - C h).eval t ≠ 0) :
    False := by
  let v := -b / a
  let w := (h - b) / a
  have hEval (t : k) : x.eval t = a * t + b := by rw [hx]; simp
  have hv : x.eval v = 0 := by
    rw [hEval]
    dsimp only [v]
    rw [mul_comm a, div_mul_cancel₀ _ ha, neg_add_cancel]
  have hw : x.eval w = h := by
    rw [hEval]
    dsimp only [w]
    rw [mul_comm a, div_mul_cancel₀ _ ha, sub_add_cancel]
  have hvw : v ≠ w := by
    intro he
    exact hh (hw.symm.trans (he ▸ hv))
  have hBv : B.eval v = 0 := by
    by_contra hn
    exact (hRoots v hn).1 hv
  have hBw : B.eval w = 0 := by
    by_contra hn
    apply (hRoots w hn).2
    rw [eval_sub, eval_C, hw, sub_self]
  have hCv : c * v + d = 0 := by simpa [hB] using hBv
  have hCw : c * w + d = 0 := by simpa [hB] using hBw
  have hProduct : c * (v - w) = 0 := by linear_combination hCv - hCw
  have hc : c = 0 := (mul_eq_zero.mp hProduct).resolve_right (sub_ne_zero.mpr hvw)
  have hd : d = 0 := by simpa only [hc, zero_mul, zero_add] using hCv
  exact hB₀ (by simp only [hB, hc, hd, C_0, zero_mul, add_zero])

end SaariVerification
