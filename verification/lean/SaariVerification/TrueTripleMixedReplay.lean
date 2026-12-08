import SaariVerification.TrueTripleSymbolicReplay
import SaariVerification.TrueTripleSymbolicRowsData
import SaariVerification.TrueTripleBranchEquations
import SaariVerification.TrueTripleMixedInertiaElimination

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open scoped BigOperators
open SaariVerification.TrueTripleEliminants

variable {K : Type*} [Field K] [CharZero K]

private theorem root_ne_zero (w : K) (hω : w ^ 2 + w + 1 = 0) : 2 * w + 1 ≠ 0 := by
  have hr : (2 * w + 1) ^ 2 = (-3 : K) := by linear_combination 4 * hω
  intro h
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hr
  norm_num at hr

private theorem root_add_three_ne_zero (w : K) (hω : w ^ 2 + w + 1 = 0) : 3 + (2 * w + 1) ≠ 0 := by
  intro h
  have he : w = -2 := by linear_combination h / 2
  rw [he] at hω
  norm_num at hω


set_option maxHeartbeats 14500000 in
theorem oneNegative_profile_false (A : CartesianSeed K)
    (hω : A.omega ^ 2 + A.omega + 1 = 0) (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1)
    (hI : A.imaginary ^ 2 = -1) (hSigns : A.sign = (![1, 1, -1] : Fin 3 → K))
    (hSix : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond -
      (2 / 27 : K) * (∑ i, A.sign i) = 0)
    (hJets : ∀ n : ℕ, 0 < n → A.replayInertia (Rat.castHom K) n = 0)
    (h8 : inertia ![1, 1, -1] 8 = rational (6 / 7) * p * q - rational (2 / 105) * root * x)
    (h11 : inertia ![1, 1, -1] 11 = rational (8 / 825) * root * spin * y)
    (h10 : inertia ![1, 1, -1] 10 = oneNegative10) (h12 : inertia ![1, 1, -1] 12 = oneNegative12) : False := by
  let signs : Fin 3 → ℤ := ![1, 1, -1]
  have hSign i : (signs i : K) = A.sign i := by
    rw [hSigns]
    fin_cases i <;> norm_num [signs]
  let f := evaluate A hω hUnit hI
  have hMap (n : ℕ) (hn : 0 < n) : f (inertia signs n) = 0 :=
    (evaluate_inertia A hω hUnit hI signs hSign n).trans (hJets n hn)
  have hSix' : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond -
      (2 / 27 : K) * (1 : K) = 0 := by
    rw [hSigns, Fin.sum_univ_three] at hSix
    change _ - (2 / 27 : K) * (1 + 1 + -1) = 0 at hSix
    norm_num at hSix ⊢
    exact hSix
  have hP : A.alongFirst * A.alongSecond = ((2 * A.omega + 1) / 45) * A.offsetX := by
    have he := congrArg f h8
    change f (inertia signs 8) = _ at he
    rw [hMap 8 (by decide)] at he
    simp only [f, map_add, map_sub, map_mul, map_ofNat, evaluate_rational, evaluate_root, evaluate_p,
      evaluate_q, evaluate_x, Rat.cast_div, Rat.cast_ofNat] at he
    linear_combination -(7 / 6 : K) * he
  have hSpin : A.spin * A.offsetY = 0 := by
    have he := congrArg f h11
    change f (inertia signs 11) = _ at he
    rw [hMap 11 (by decide)] at he
    simp only [f, map_mul, map_add, map_ofNat, evaluate_rational, evaluate_root, evaluate_spin,
      evaluate_y, Rat.cast_div, Rat.cast_ofNat] at he
    have hL : ((8 / 825 : K) * (2 * A.omega + 1)) * (A.spin * A.offsetY) = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hL).resolve_left (mul_ne_zero (by norm_num) (root_ne_zero A.omega hω))
  have hc : ((2 * A.omega + 1) / 45) ≠ 0 := div_ne_zero (root_ne_zero A.omega hω) (by norm_num)
  obtain ⟨hnQ, _, _, hBranch⟩ := CartesianSeed.mixed_sign_branches A (1 : K) ((2 * A.omega + 1) / 45) (by norm_num)
    hc hω hUnit hSix' hP hSpin
  have hQ : A.alongSecond = ((3 - (2 * A.omega + 1)) / 12) *
      ((3 / 4 : K) * A.spin ^ 2 - (2 / 27 : K) * (1 : K)) := by
    linear_combination -((3 - (2 * A.omega + 1)) / 12) * hSix' + (A.alongSecond / 3) * hω
  have hF10 : oneNegativeInertia10 A.omega A.offsetX A.alongFirst A.alongSecond A.spin = 0 := by
    have he := congrArg f h10
    change f (inertia signs 10) = _ at he
    rw [hMap 10 (by decide)] at he
    simp only [oneNegative10, f, map_add, map_mul, map_pow, evaluate_rational,
      evaluate_omega, evaluate_x, evaluate_p, evaluate_q, evaluate_spin,
      Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at he
    unfold oneNegativeInertia10
    linear_combination -he
  have hF12 : oneNegativeInertia12 A.omega A.offsetX A.alongFirst A.alongSecond A.spin = 0 := by
    have he := congrArg f h12
    change f (inertia signs 12) = _ at he
    rw [hMap 12 (by decide)] at he
    simp only [oneNegative12, f, map_add, map_mul, map_pow, evaluate_rational,
      evaluate_omega, evaluate_x, evaluate_p, evaluate_q, evaluate_spin,
      Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at he
    unfold oneNegativeInertia12
    linear_combination -he
  rcases hBranch with hs | ⟨hx, _⟩ | ⟨hx, _⟩
  · rw [hs] at hQ hF10 hF12
    exact oneNegativeZeroSpin_inertia_false A.omega A.offsetX A.alongFirst A.alongSecond hω hnQ
      (by linear_combination hP) (by linear_combination hQ) hF10 hF12
  · rw [hx] at hP hF10 hF12
    exact oneNegativePositiveAxis_inertia_false A.omega A.spin A.alongFirst A.alongSecond hω hnQ
      (by linear_combination hP) (by linear_combination hQ) hF10 hF12
  · rw [hx] at hP hF10 hF12
    exact oneNegativeNegativeAxis_inertia_false A.omega A.spin A.alongFirst A.alongSecond hω hnQ
      (by linear_combination hP) (by linear_combination hQ) hF10 hF12

set_option maxHeartbeats 14500000 in
theorem twoNegative_profile_false (A : CartesianSeed K)
    (hω : A.omega ^ 2 + A.omega + 1 = 0) (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1)
    (hI : A.imaginary ^ 2 = -1) (hSigns : A.sign = (![1, -1, -1] : Fin 3 → K))
    (hSix : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond -
      (2 / 27 : K) * (∑ i, A.sign i) = 0)
    (hJets : ∀ n : ℕ, 0 < n → A.replayInertia (Rat.castHom K) n = 0)
    (h8 : inertia ![1, -1, -1] 8 = rational (6 / 7) * p * q - rational (1 / 105) * (3 + root) * x)
    (h11 : inertia ![1, -1, -1] 11 = rational (4 / 825) * (3 + root) * spin * y)
    (h10 : inertia ![1, -1, -1] 10 = twoNegative10) (h12 : inertia ![1, -1, -1] 12 = twoNegative12) : False := by
  let signs : Fin 3 → ℤ := ![1, -1, -1]
  have hSign i : (signs i : K) = A.sign i := by
    rw [hSigns]
    fin_cases i <;> norm_num [signs]
  let f := evaluate A hω hUnit hI
  have hMap (n : ℕ) (hn : 0 < n) : f (inertia signs n) = 0 :=
    (evaluate_inertia A hω hUnit hI signs hSign n).trans (hJets n hn)
  have hSix' : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond -
      (2 / 27 : K) * (-1 : K) = 0 := by
    rw [hSigns, Fin.sum_univ_three] at hSix
    change _ - (2 / 27 : K) * (1 + -1 + -1) = 0 at hSix
    norm_num at hSix ⊢
    exact hSix
  have hP : A.alongFirst * A.alongSecond = ((3 + (2 * A.omega + 1)) / 90) * A.offsetX := by
    have he := congrArg f h8
    change f (inertia signs 8) = _ at he
    rw [hMap 8 (by decide)] at he
    simp only [f, map_add, map_sub, map_mul, map_ofNat, evaluate_rational, evaluate_root, evaluate_p,
      evaluate_q, evaluate_x, Rat.cast_div, Rat.cast_ofNat] at he
    linear_combination -(7 / 6 : K) * he
  have hSpin : A.spin * A.offsetY = 0 := by
    have he := congrArg f h11
    change f (inertia signs 11) = _ at he
    rw [hMap 11 (by decide)] at he
    simp only [f, map_mul, map_add, map_ofNat, evaluate_rational, evaluate_root, evaluate_spin,
      evaluate_y, Rat.cast_div, Rat.cast_ofNat] at he
    have hL : ((4 / 825 : K) * (3 + (2 * A.omega + 1))) * (A.spin * A.offsetY) = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hL).resolve_left (mul_ne_zero (by norm_num) (root_add_three_ne_zero A.omega hω))
  have hc : ((3 + (2 * A.omega + 1)) / 90) ≠ 0 := div_ne_zero (root_add_three_ne_zero A.omega hω) (by norm_num)
  obtain ⟨hnQ, _, _, hBranch⟩ := CartesianSeed.mixed_sign_branches A (-1 : K) ((3 + (2 * A.omega + 1)) / 90) (by norm_num)
    hc hω hUnit hSix' hP hSpin
  have hQ : A.alongSecond = ((3 - (2 * A.omega + 1)) / 12) *
      ((3 / 4 : K) * A.spin ^ 2 - (2 / 27 : K) * (-1 : K)) := by
    linear_combination -((3 - (2 * A.omega + 1)) / 12) * hSix' + (A.alongSecond / 3) * hω
  have hF10 : twoNegativeInertia10 A.omega A.offsetX A.alongFirst A.alongSecond A.spin = 0 := by
    have he := congrArg f h10
    change f (inertia signs 10) = _ at he
    rw [hMap 10 (by decide)] at he
    simp only [twoNegative10, f, map_add, map_mul, map_pow, evaluate_rational,
      evaluate_omega, evaluate_x, evaluate_p, evaluate_q, evaluate_spin,
      Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at he
    unfold twoNegativeInertia10
    linear_combination -he
  have hF12 : twoNegativeInertia12 A.omega A.offsetX A.alongFirst A.alongSecond A.spin = 0 := by
    have he := congrArg f h12
    change f (inertia signs 12) = _ at he
    rw [hMap 12 (by decide)] at he
    simp only [twoNegative12, f, map_add, map_mul, map_pow, evaluate_rational,
      evaluate_omega, evaluate_x, evaluate_p, evaluate_q, evaluate_spin,
      Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at he
    unfold twoNegativeInertia12
    linear_combination -he
  rcases hBranch with hs | ⟨hx, _⟩ | ⟨hx, _⟩
  · rw [hs] at hQ hF10 hF12
    exact twoNegativeZeroSpin_inertia_false A.omega A.offsetX A.alongFirst A.alongSecond hω hnQ
      (by linear_combination hP) (by linear_combination hQ) hF10 hF12
  · rw [hx] at hP hF10 hF12
    exact twoNegativePositiveAxis_inertia_false A.omega A.spin A.alongFirst A.alongSecond hω hnQ
      (by linear_combination hP) (by linear_combination hQ) hF10 hF12
  · rw [hx] at hP hF10 hF12
    exact twoNegativeNegativeAxis_inertia_false A.omega A.spin A.alongFirst A.alongSecond hω hnQ
      (by linear_combination hP) (by linear_combination hQ) hF10 hF12

end SaariVerification.TrueTripleCoefficientTable.Symbolic
