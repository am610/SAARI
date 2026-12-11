import SaariVerification.TrueTripleSymbolicReplay
import SaariVerification.TrueTripleSymbolicRowsData
import SaariVerification.TrueTripleBranchEquations
import SaariVerification.TrueTripleUniformReducedFalse

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open scoped BigOperators
open SaariVerification.TrueTripleEliminants

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 14500000 in
theorem negative_profile_false (A : CartesianSeed K)
    (hω : A.omega ^ 2 + A.omega + 1 = 0) (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1)
    (hI : A.imaginary ^ 2 = -1) (hSigns : A.sign = (![-1, -1, -1] : Fin 3 → K))
    (hSix : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond -
      (2 / 27 : K) * (∑ i, A.sign i) = 0)
    (hJets : ∀ n : ℕ, 0 < n → A.replayInertia (Rat.castHom K) n = 0)
    (h8 : inertia ![-1, -1, -1] 8 = rational (6 / 7) * p * q)
    (hQ12 : (zeroSecondSeed ![-1, -1, -1]).replayInertia rational 12 = negativeZeroQ12)
    (hQ15 : (zeroSecondSeed ![-1, -1, -1]).replayInertia rational 15 = negativeZeroQ15)
    (hP12 : (zeroFirstSolvedSeed ![-1, -1, -1]).replayInertia rational 12 = negativeZeroP12)
    (hP15 : (zeroFirstSolvedSeed ![-1, -1, -1]).replayInertia rational 15 = negativeZeroP15)
    (hP18 : (zeroFirstSolvedSeed ![-1, -1, -1]).replayInertia rational 18 = negativeZeroP18) : False := by
  let signs : Fin 3 → ℤ := ![-1, -1, -1]
  have hSign i : (signs i : K) = A.sign i := by
    rw [hSigns]
    fin_cases i <;> norm_num [signs]
  let f := evaluate A hω hUnit hI
  have hSix' : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond -
      (2 / 9 : K) * (-1 : K) = 0 := by
    rw [hSigns, Fin.sum_univ_three] at hSix
    change _ - (2 / 27 : K) * (-1 + -1 + -1) = 0 at hSix
    linear_combination hSix
  have hEight : A.alongFirst * A.alongSecond = 0 := by
    have he := congrArg f h8
    change f (inertia signs 8) = _ at he
    rw [evaluate_inertia A hω hUnit hI signs hSign, hJets 8 (by decide)] at he
    simp only [f, map_mul, evaluate_rational, evaluate_p, evaluate_q, Rat.cast_div, Rat.cast_ofNat] at he
    linear_combination -(7 / 6 : K) * he
  have hr : (2 * A.omega + 1) ^ 2 = (-3 : K) := by linear_combination 4 * hω
  have hRoot : 2 * A.omega + 1 ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hr
    norm_num at hr
  rcases CartesianSeed.uniform_sign_modes A (-1 : K) (by norm_num) hω hSix' hEight with
    ⟨hQ, hSpinSq, hSp⟩ | ⟨hP, _⟩
  · have hMap (n : ℕ) (hn : 0 < n) : f ((zeroSecondSeed signs).replayInertia rational n) = 0 :=
      (evaluate_zeroSecond_inertia A hω hUnit hI signs hSign hQ n).trans (hJets n hn)
    have hW12 := congrArg f hQ12
    have hW15 := congrArg f hQ15
    change f ((zeroSecondSeed signs).replayInertia rational 12) = _ at hW12
    change f ((zeroSecondSeed signs).replayInertia rational 15) = _ at hW15
    rw [hMap 12 (by decide)] at hW12
    rw [hMap 15 (by decide)] at hW15
    simp only [negativeZeroQ12, negativeZeroQ15, f, map_add, map_mul, map_pow, evaluate_rational, evaluate_omega,
      evaluate_x, evaluate_y, evaluate_spin, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at hW12 hW15
    have h12 : ((5 / 2673 : K) * (2 * A.omega + 1)) * (A.offsetX * (5 * A.offsetX ^ 2 - 3)) = 0 := by
      linear_combination -hW12 + (-1 / 54 : K) * hSpinSq
    have h15 : ((-2 / 567 : K) * (2 * A.omega + 1)) * (A.spin * A.offsetY * (5 * A.offsetX ^ 2 - 1)) = 0 := by
      linear_combination -hW15
    exact CartesianSeed.uniform_zero_mode_false A hSp hUnit
      ((mul_eq_zero.mp h12).resolve_left (mul_ne_zero (by norm_num) hRoot))
      ((mul_eq_zero.mp h15).resolve_left (mul_ne_zero (by norm_num) hRoot))
  · have hQ : A.alongSecond = ((3 - (2 * A.omega + 1)) / 12) *
        ((3 / 4 : K) * A.spin ^ 2 - (2 / 9 : K) * (signs 0 : K)) := by
      rw [show (signs 0 : ℤ) = -1 by decide]
      norm_num only [Int.cast_ofNat, Int.cast_one, Int.cast_neg]
      linear_combination -((3 - (2 * A.omega + 1)) / 12) * hSix' + (A.alongSecond / 3) * hω
    have hMap (n : ℕ) (hn : 0 < n) : f ((zeroFirstSolvedSeed signs).replayInertia rational n) = 0 :=
      (evaluate_zeroFirstSolved_inertia A hω hUnit hI signs hSign hP hQ n).trans (hJets n hn)
    let z := -(2 * A.omega + 1) * A.offsetX / 3
    have hx : A.offsetX = (2 * A.omega + 1) * z := by
      dsimp only [z]
      linear_combination (A.offsetX / 3) * hr
    have hF12 : allNegativeInertia12 z (A.spin ^ 2) = 0 := by
      have he := congrArg f hP12
      change f ((zeroFirstSolvedSeed signs).replayInertia rational 12) = _ at he
      rw [hMap 12 (by decide)] at he
      simp only [negativeZeroP12, f, map_add, map_mul, map_pow, evaluate_rational, evaluate_omega, evaluate_x,
        evaluate_y, evaluate_spin, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at he
      rw [hx] at he
      unfold allNegativeInertia12
      linear_combination -he - ((400 / 2673 : K) * A.omega ^ 2 * z ^ 3
      + (400 / 2673 : K) * A.omega * z ^ 3
      + (2 / 33 : K) * A.spin ^ 2 * z ^ 2
      + (-200 / 2673 : K) * z ^ 3
      + (16 / 891 : K) * z ^ 2
      + (-20 / 891 : K) * z) * hω
    have hF15 : (((-2 / 59535 : K)) * (2 * A.omega + 1)) * (A.spin * A.offsetY * (513 * (A.spin ^ 2) * z - 1575 * z ^ 2 - 152 * (-1 : K) * z - 105)) = 0 := by
      have he := congrArg f hP15
      change f ((zeroFirstSolvedSeed signs).replayInertia rational 15) = _ at he
      rw [hMap 15 (by decide)] at he
      simp only [negativeZeroP15, f, map_add, map_mul, map_pow, evaluate_rational, evaluate_omega, evaluate_x,
        evaluate_y, evaluate_spin, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at he
      rw [hx] at he
      linear_combination -he - ((-80 / 567 : K) * A.omega * A.offsetY * A.spin * z ^ 2
      + (-40 / 567 : K) * A.offsetY * A.spin * z ^ 2) * hω
    have hF18 : allNegativeInertia18 z (A.spin ^ 2) = 0 := by
      have he := congrArg f hP18
      change f ((zeroFirstSolvedSeed signs).replayInertia rational 18) = _ at he
      rw [hMap 18 (by decide)] at he
      simp only [negativeZeroP18, f, map_add, map_mul, map_pow, evaluate_rational, evaluate_omega, evaluate_x,
        evaluate_y, evaluate_spin, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at he
      rw [hx] at he
      unfold allNegativeInertia18
      linear_combination -he - ((-392 / 765 : K) * A.omega ^ 4 * A.spin ^ 2 * z ^ 5
      + (9856 / 20655 : K) * A.omega ^ 4 * z ^ 6
      + (-781376 / 4771305 : K) * A.omega ^ 4 * z ^ 5
      + (-784 / 765 : K) * A.omega ^ 3 * A.spin ^ 2 * z ^ 5
      + (19712 / 20655 : K) * A.omega ^ 3 * z ^ 6
      + (-1562752 / 4771305 : K) * A.omega ^ 3 * z ^ 5
      + (-1 / 11880 : K) * A.omega ^ 2 * A.spin ^ 6 * z ^ 3
      + (-77 / 765 : K) * A.omega ^ 2 * A.spin ^ 4 * z ^ 4
      + (-1 / 13365 : K) * A.omega ^ 2 * A.spin ^ 4 * z ^ 3
      + (-98 / 255 : K) * A.omega ^ 2 * A.spin ^ 2 * z ^ 5
      + (-651268 / 11133045 : K) * A.omega ^ 2 * A.spin ^ 2 * z ^ 4
      + (-1675216 / 6134535 : K) * A.omega ^ 2 * A.spin ^ 2 * z ^ 3
      + (2464 / 6885 : K) * A.omega ^ 2 * z ^ 6
      + (-195344 / 1590435 : K) * A.omega ^ 2 * z ^ 5
      + (-51452032 / 300592215 : K) * A.omega ^ 2 * z ^ 4
      + (-11313056 / 3478281345 : K) * A.omega ^ 2 * z ^ 3
      + (-1 / 11880 : K) * A.omega * A.spin ^ 6 * z ^ 3
      + (-77 / 765 : K) * A.omega * A.spin ^ 4 * z ^ 4
      + (-1 / 13365 : K) * A.omega * A.spin ^ 4 * z ^ 3
      + (98 / 765 : K) * A.omega * A.spin ^ 2 * z ^ 5
      + (-651268 / 11133045 : K) * A.omega * A.spin ^ 2 * z ^ 4
      + (-1675216 / 6134535 : K) * A.omega * A.spin ^ 2 * z ^ 3
      + (-2464 / 20655 : K) * A.omega * z ^ 6
      + (195344 / 4771305 : K) * A.omega * z ^ 5
      + (-51452032 / 300592215 : K) * A.omega * z ^ 4
      + (-11313056 / 3478281345 : K) * A.omega * z ^ 3
      + (201 / 598400 : K) * A.spin ^ 8 * z ^ 2
      + (1 / 23760 : K) * A.spin ^ 6 * z ^ 3
      + (67 / 168300 : K) * A.spin ^ 6 * z ^ 2
      + (1 / 79200 : K) * A.spin ^ 6 * z
      + (77 / 1530 : K) * A.spin ^ 4 * z ^ 4
      + (1 / 26730 : K) * A.spin ^ 4 * z ^ 3
      + (-86951 / 1514700 : K) * A.spin ^ 4 * z ^ 2
      + (1 / 89100 : K) * A.spin ^ 4 * z
      + (-343 / 1530 : K) * A.spin ^ 2 * z ^ 5
      + (325634 / 11133045 : K) * A.spin ^ 2 * z ^ 4
      + (837608 / 6134535 : K) * A.spin ^ 2 * z ^ 3
      + (-34770182 / 1502961075 : K) * A.spin ^ 2 * z ^ 2
      + (1314293 / 20448450 : K) * A.spin ^ 2 * z
      + (4312 / 20655 : K) * z ^ 6
      + (-48836 / 681615 : K) * z ^ 5
      + (25726016 / 300592215 : K) * z ^ 4
      + (5656528 / 3478281345 : K) * z ^ 3
      + (476765864 / 40579949025 : K) * z ^ 2
      + (24625364 / 5797135575 : K) * z) * hω
    have h15 := (mul_eq_zero.mp hF15).resolve_left (mul_ne_zero (by norm_num) hRoot)
    apply allNegative_uniform_inertia_false A.omega A.offsetX A.offsetY A.spin hω hUnit hF12 hF18
    linear_combination h15

end SaariVerification.TrueTripleCoefficientTable.Symbolic
