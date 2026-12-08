import SaariVerification.FiniteTriangleProfilePolynomials
import SaariVerification.FinitePolynomialIrreducibility
import SaariVerification.PolynomialModularListReplay
import Mathlib.Algebra.Polynomial.Reverse

namespace SaariVerification

open Polynomial CoefficientList

private instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private noncomputable abbrev P {p : ℕ} := polynomialOfCoefficients (R := ZMod p)
private abbrev mulList {p : ℕ} := CoefficientList.mul (A := ZMod p) (· + ·) (· * ·) 0
private abbrev addList {p : ℕ} := CoefficientList.add (A := ZMod p) (· + ·)

private theorem coprime_of_list_replay {p : ℕ} (f g s t : List (ZMod p))
    (h : trim 0 (addList (mulList f s) (mulList g t)) = [1]) : IsCoprime (P f) (P g) := by
  have hEq := congrArg P h
  simp only [polynomialOfCoefficients_listTrim, polynomialOfCoefficients_listAdd,
    polynomialOfCoefficients_listMul] at hEq
  exact ⟨P s, P t, by simpa [polynomialOfCoefficients, mul_comm] using hEq⟩

private def frobeniusList {p : ℕ} (n : ℕ) : List (ZMod p) := [0, -1] ++ List.replicate n 0 ++ [1]

private theorem polynomialOfCoefficients_shift {p : ℕ} (n : ℕ) :
    P (List.replicate n (0 : ZMod p) ++ [1]) = X ^ n := by
  induction n with
  | zero => simp [polynomialOfCoefficients]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, polynomialOfCoefficients, map_zero,
      zero_add, ih, pow_succ']

private theorem polynomialOfCoefficients_frobenius {p : ℕ} (n : ℕ) :
    P (frobeniusList (p := p) n) = X ^ (n + 2) - X := by
  simp only [frobeniusList, List.cons_append, List.nil_append, polynomialOfCoefficients,
    map_zero, zero_add, map_neg, map_one, polynomialOfCoefficients_shift]
  rw [pow_add]
  ring

private theorem frobenius_coprime_of_list_replay {p : ℕ} (f s t : List (ZMod p)) (n : ℕ)
    (h : trim 0 (addList (mulList f s) (mulList (frobeniusList n) t)) = [1]) :
    IsCoprime (P f) (X ^ (n + 2) - X) := by
  rw [← polynomialOfCoefficients_frobenius]
  exact coprime_of_list_replay f (frobeniusList n) s t h

private theorem natDegree_of_last_one {p : ℕ} [Fact (Nat.Prime p)] (cs : List (ZMod p)) :
    (P (cs ++ [1])).natDegree = cs.length := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_polynomialOfCoefficients_le _ _ (by simp)
  · rw [coeff_polynomialOfCoefficients, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    exact one_ne_zero

private theorem reflect_of_list_reverse {p : ℕ} (cs : List (ZMod p)) (n : ℕ) (hn : cs.length = n + 1) :
    (P cs).reflect n = P cs.reverse := by
  ext i
  rw [coeff_reflect, coeff_polynomialOfCoefficients, coeff_polynomialOfCoefficients]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [hn]; omega),
      List.getElem_reverse]
    congr 1
    omega
  · rw [revAt_eq_self_of_lt (by omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by simp [hn]; omega)]

private def left5List : List (ZMod 5) := [1, 4, 0, 0, 0, 2] ++ [1]

noncomputable def left5 : (ZMod 5)[X] := P left5List

theorem left5_monic : left5.Monic :=
  leadingCoeff_polynomialOfCoefficients_append _ (by decide)

theorem left5_degree : left5.natDegree = 6 :=
  natDegree_of_last_one _

theorem left5_irreducible : Irreducible left5 := by
  apply irreducible_of_frobenius_coprime _ left5_monic (by rw [left5_degree]; decide)
  intro k hk hBound
  rw [left5_degree] at hBound
  interval_cases k
  · exact frobenius_coprime_of_list_replay left5List [1, 1, 2, 2, 1] [0, 1, 0, 4, 1, 4] 3 (by decide +kernel)
  · exact frobenius_coprime_of_list_replay left5List [1, 0, 2, 4, 0, 0, 1, 2, 2, 3, 3, 1, 1, 0, 2, 3, 3, 0, 4, 0, 2, 3, 0, 2, 3] [4, 2, 2, 1, 2, 2] 23 (by decide +kernel)
  · exact frobenius_coprime_of_list_replay left5List [1, 2, 2, 0, 2, 0, 1, 0, 3, 4, 2, 0, 4, 3, 2, 4, 2, 4, 4, 2, 2, 4, 4, 2, 4, 3, 3, 1, 3, 3, 3, 4, 4, 2, 3, 4, 3, 1, 3, 0, 4, 4, 4, 2, 4, 1, 4, 2, 4, 4, 3, 4, 1, 1, 4, 4, 3, 2, 4, 0, 3, 3, 1, 1, 2, 1, 2, 2, 4, 4, 0, 0, 4, 4, 2, 3, 3, 0, 3, 0, 2, 3, 0, 4, 1, 2, 4, 1, 3, 2, 2, 2, 1, 4, 2, 1, 0, 1, 2, 4, 0, 4, 2, 2, 2, 3, 0, 2, 1, 0, 2, 4, 0, 1, 0, 1, 1, 2, 0, 4, 2, 4, 4, 2, 4] [1, 0, 3, 2, 0, 1] 123 (by decide +kernel)

private def right5List : List (ZMod 5) := [1, 2, 0, 0, 0, 4] ++ [1]

noncomputable def right5 : (ZMod 5)[X] := P right5List

theorem right5_monic : right5.Monic :=
  leadingCoeff_polynomialOfCoefficients_append _ (by decide)

theorem right5_degree : right5.natDegree = 6 :=
  natDegree_of_last_one _

theorem right5_irreducible : Irreducible right5 := by
  apply irreducible_of_frobenius_coprime _ right5_monic (by rw [right5_degree]; decide)
  intro k hk hBound
  rw [right5_degree] at hBound
  interval_cases k
  · exact frobenius_coprime_of_list_replay right5List [1, 1, 2, 2, 1] [3, 4, 1, 0, 4, 4] 3 (by decide +kernel)
  · exact frobenius_coprime_of_list_replay right5List [1, 0, 3, 3, 2, 0, 1, 1, 3, 3, 2, 2, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 2, 0, 3] [2, 3, 4, 3, 3, 2] 23 (by decide +kernel)
  · exact frobenius_coprime_of_list_replay right5List [1, 2, 1, 1, 0, 1, 0, 4, 2, 0, 1, 2, 0, 3, 2, 2, 2, 4, 0, 4, 2, 1, 0, 1, 2, 4, 1, 2, 2, 2, 3, 1, 4, 2, 1, 4, 0, 3, 2, 0, 3, 0, 3, 3, 2, 4, 4, 0, 0, 4, 4, 2, 2, 1, 2, 1, 1, 3, 3, 0, 4, 2, 3, 4, 4, 1, 1, 4, 3, 4, 4, 2, 4, 1, 4, 2, 4, 4, 4, 0, 3, 1, 3, 4, 3, 2, 4, 4, 3, 3, 3, 1, 3, 3, 4, 2, 4, 4, 2, 2, 4, 4, 2, 4, 2, 3, 4, 0, 2, 4, 3, 0, 1, 0, 2, 0, 2, 2, 0, 2, 4, 4, 2, 4, 4] [4, 0, 3, 2, 0, 1] 123 (by decide +kernel)

private def reciprocal19List : List (ZMod 19) := [1, 5] ++ [1]

noncomputable def reciprocal19 : (ZMod 19)[X] := P reciprocal19List

theorem reciprocal19_monic : reciprocal19.Monic :=
  leadingCoeff_polynomialOfCoefficients_append _ (by decide)

theorem reciprocal19_degree : reciprocal19.natDegree = 2 :=
  natDegree_of_last_one _

theorem reciprocal19_irreducible : Irreducible reciprocal19 := by
  apply irreducible_of_frobenius_coprime _ reciprocal19_monic (by rw [reciprocal19_degree]; decide)
  intro k hk hBound
  rw [reciprocal19_degree] at hBound
  interval_cases k
  · exact frobenius_coprime_of_list_replay reciprocal19List [1, 2, 7, 1, 7, 2, 2, 7, 1, 7, 2, 2, 7, 1, 7, 2, 2, 7, 1] [7, 18] 17 (by decide +kernel)

theorem independent_profile_mod5 :
    (triangleProfilePolynomial true).map (Int.castRingHom (ZMod 5)) = left5 * right5 := by
  rw [triangleProfilePolynomial, if_pos rfl, map_polynomialOfCoefficients, left5, right5,
    ← polynomialOfCoefficients_listMul]
  congr 1

theorem left5_reflect : left5.reflect 6 = right5 := by
  rw [left5, reflect_of_list_reverse _ 6 (by decide)]
  exact congrArg P (by decide : left5List.reverse = right5List)

theorem right5_reflect : right5.reflect 6 = left5 := by
  rw [right5, reflect_of_list_reverse _ 6 (by decide)]
  exact congrArg P (by decide : right5List.reverse = left5List)

theorem left5_ne_right5 : left5 ≠ right5 := by
  intro h
  have hc := congrArg (fun p : (ZMod 5)[X] => p.coeff 1) h
  change (P left5List).coeff 1 = (P right5List).coeff 1 at hc
  simp only [coeff_polynomialOfCoefficients] at hc
  exact (by decide : left5List.getD 1 0 ≠ right5List.getD 1 0) hc

theorem reciprocal19_reflect : reciprocal19.reflect 2 = reciprocal19 := by
  rw [reciprocal19, reflect_of_list_reverse _ 2 (by decide)]
  exact congrArg P (by decide : reciprocal19List.reverse = reciprocal19List)

private def quotient19List : List (ZMod 19) := [1, 1, 7, 12, 4, 11, 4, 12, 7, 1, 1]

private theorem profile19_factor :
    (triangleProfilePolynomial true).map (Int.castRingHom (ZMod 19)) = reciprocal19 * P quotient19List := by
  rw [triangleProfilePolynomial, if_pos rfl, map_polynomialOfCoefficients, reciprocal19,
    ← polynomialOfCoefficients_listMul]
  congr 1

theorem reciprocal19_dvd :
    reciprocal19 ∣ (triangleProfilePolynomial true).map (Int.castRingHom (ZMod 19)) :=
  ⟨P quotient19List, profile19_factor⟩

theorem reciprocal19_sq_not_dvd :
    ¬ reciprocal19 ^ 2 ∣ (triangleProfilePolynomial true).map (Int.castRingHom (ZMod 19)) := by
  rw [profile19_factor, pow_two, mul_dvd_mul_iff_left reciprocal19_irreducible.ne_zero]
  have hC := coprime_of_list_replay reciprocal19List quotient19List [9, 1, 4, 18, 14, 0, 18, 6, 8] [11] (by decide +kernel)
  intro hD
  exact reciprocal19_irreducible.not_isUnit (hC.isUnit_of_dvd' dvd_rfl hD)

end SaariVerification
