import SaariVerification.FiniteTriangleProfileModularFactors
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace SaariVerification

open Polynomial

private instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem monic_eq_of_dvd_of_same_degree {R : Type*} [CommRing R] [Nontrivial R]
    {p q : R[X]} (hp : p.Monic) (hq : q.Monic) (hDegree : p.natDegree = q.natDegree) (hD : p ∣ q) :
    p = q := by
  obtain ⟨r, rfl⟩ := hD
  have hr := hp.of_mul_monic_left hq
  rw [hp.natDegree_mul hr] at hDegree
  rw [hr.natDegree_eq_zero_iff_eq_one.mp (by omega), mul_one]

private theorem reflect_degree_le {R : Type*} [CommRing R] {p : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) : (p.reflect n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_reflect, revAt_eq_self_of_lt hi]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)

private theorem reflect_monic_of_constant_one {R : Type*} [CommRing R] {p : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (h0 : p.coeff 0 = 1) : (p.reflect n).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one n (reflect_degree_le hp)
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]

private theorem reflect_invol {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (p.reflect n).reflect n = p := by
  ext i
  simp

private theorem reflect_dvd_of_monic {R : Type*} [CommRing R] [Nontrivial R] {p q : R[X]}
    (m n : ℕ) (hp : p.Monic) (hpm : p.natDegree = m) (hqm : q.natDegree ≤ n) (hmn : m ≤ n)
    (hq : q ≠ 0) (hD : p ∣ q) : p.reflect m ∣ q.reflect n := by
  obtain ⟨r, rfl⟩ := hD
  have hr := right_ne_zero_of_mul hq
  rw [hp.natDegree_mul' hr, hpm] at hqm
  refine ⟨r.reflect (n - m), ?_⟩
  conv_lhs => rw [← Nat.add_sub_of_le hmn]
  exact reflect_mul p r hpm.le (by omega)

private theorem profile_reflect : (triangleProfilePolynomial true).reflect 12 = triangleProfilePolynomial true := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ 12
  · rw [revAt_le hi, triangleProfilePolynomial, if_pos rfl, coeff_polynomialOfCoefficients,
      coeff_polynomialOfCoefficients]
    interval_cases i <;> rfl
  · rw [revAt_eq_self_of_lt (by omega)]

private theorem factors_mod5_of_left_dvd (a b : (ZMod 5)[X])
    (ha : a.Monic) (hb : b.Monic) (hb₀ : b.natDegree ≠ 0)
    (h : a * b = left5 * right5) (hd : left5 ∣ a) : a = left5 ∧ b = right5 := by
  obtain ⟨c, rfl⟩ := hd
  have hc := left5_monic.of_mul_monic_left ha
  have hProd : c * b = right5 := mul_left_cancel₀ left5_monic.ne_zero (by simpa only [mul_assoc] using h)
  rcases right5_irreducible.isUnit_or_isUnit hProd.symm with hu | hu
  · have he : c = 1 := hc.eq_one_of_isUnit hu
    subst c
    simpa only [mul_one, one_mul, true_and] using hProd
  · exact (hb₀ (hb.natDegree_eq_zero_iff_eq_one.mpr (hb.eq_one_of_isUnit hu))).elim

private theorem factors_mod5 (a b : (ZMod 5)[X]) (ha : a.Monic) (hb : b.Monic)
    (ha₀ : a.natDegree ≠ 0) (hb₀ : b.natDegree ≠ 0) (h : a * b = left5 * right5) :
    (a = left5 ∧ b = right5) ∨ (a = right5 ∧ b = left5) := by
  have hd : left5 ∣ a * b := ⟨right5, h⟩
  rcases left5_irreducible.prime.dvd_mul.mp hd with hd | hd
  · exact Or.inl (factors_mod5_of_left_dvd a b ha hb hb₀ h hd)
  · rw [mul_comm a b] at h
    obtain ⟨hB, hA⟩ := factors_mod5_of_left_dvd b a hb ha ha₀ h hd
    exact Or.inr ⟨hA, hB⟩

private theorem constant_one_of_mod5 (a b : ℤ[X])
    (hConstant : a.coeff 0 * b.coeff 0 = 1) (hRed : (a.map (Int.castRingHom (ZMod 5))).coeff 0 = 1) :
    a.coeff 0 = 1 := by
  have hUnit : IsUnit (a.coeff 0) := isUnit_iff_dvd_one.mpr ⟨b.coeff 0, hConstant.symm⟩
  rcases Int.isUnit_eq_one_or hUnit with he | he
  · exact he
  · rw [coeff_map, he] at hRed
    exact ((by decide : (Int.castRingHom (ZMod 5)) (-1) ≠ 1) hRed).elim

set_option maxHeartbeats 6800000 in
/-- Modulo five the only proper factors are distinct reciprocal
sextics. Modulo nineteen a self-reciprocal irreducible factor occurs
once, which rules out a reciprocal factorization over the integers. -/
theorem independent_triangle_profile_irreducible : Irreducible (triangleProfilePolynomial true) := by
  classical
  let H := triangleProfilePolynomial true
  have hH : H.Monic := triangleProfilePolynomial_monic true
  have hDegree : H.natDegree = 12 := triangleProfilePolynomial_natDegree true
  apply hH.irreducible_iff_natDegree.mpr
  refine ⟨by intro he; rw [he, natDegree_one] at hDegree; contradiction, ?_⟩
  intro a b ha hb hab
  by_contra! hn
  let f := Int.castRingHom (ZMod 5)
  have hRed : a.map f * b.map f = left5 * right5 := by
    rw [← Polynomial.map_mul, hab]
    exact independent_profile_mod5
  have hClass := factors_mod5 (a.map f) (b.map f) (ha.map f) (hb.map f)
    (by rw [ha.natDegree_map]; exact hn.1) (by rw [hb.natDegree_map]; exact hn.2) hRed
  have haDegree : a.natDegree = 6 := by
    rw [← ha.natDegree_map f]
    rcases hClass with h | h
    · simpa only [h.1] using left5_degree
    · simpa only [h.1] using right5_degree
  have hbDegree : b.natDegree = 6 := by
    rw [← hb.natDegree_map f]
    rcases hClass with h | h
    · simpa only [h.2] using right5_degree
    · simpa only [h.2] using left5_degree
  have hC : a.coeff 0 * b.coeff 0 = 1 := by
    rw [← mul_coeff_zero, hab]
    change (triangleProfilePolynomial true).coeff 0 = (1 : ℤ)
    rw [triangleProfilePolynomial, if_pos rfl, coeff_polynomialOfCoefficients]
    rfl
  have haC : a.coeff 0 = 1 := by
    apply constant_one_of_mod5 a b hC
    rcases hClass with h | h
    · rw [h.1, left5, coeff_polynomialOfCoefficients]
      rfl
    · rw [h.1, right5, coeff_polynomialOfCoefficients]
      rfl
  let a' := a.reflect 6
  have ha'M : a'.Monic := reflect_monic_of_constant_one haDegree.le haC
  have ha'Degree : a'.natDegree = 6 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (reflect_degree_le haDegree.le)
    change (a.reflect 6).coeff 6 ≠ 0
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, haC]
    exact one_ne_zero
  have ha'Red : a'.map f = if a.map f = left5 then right5 else left5 := by
    classical
    change (a.reflect 6).map f = _
    rw [← reflect_map]
    rcases hClass with h | h
    · rw [h.1, if_pos rfl, left5_reflect]
    · rw [h.1, if_neg left5_ne_right5.symm, right5_reflect]
  have ha'Irr : Irreducible a' := by
    apply Monic.irreducible_of_irreducible_map f a' ha'M
    rw [ha'Red]
    split_ifs
    · exact right5_irreducible
    · exact left5_irreducible
  have ha'D : a' ∣ H := by
    refine ⟨b.reflect 6, ?_⟩
    change H = a.reflect 6 * b.reflect 6
    rw [← reflect_mul a b haDegree.le hbDegree.le, hab]
    exact profile_reflect.symm
  have hEq : a' = b := by
    rw [← hab] at ha'D
    rcases ha'Irr.prime.dvd_mul.mp ha'D with he | he
    · have heq := monic_eq_of_dvd_of_same_degree ha'M ha (ha'Degree.trans haDegree.symm) he
      have hm := congrArg (Polynomial.map f) heq
      rw [ha'Red] at hm
      rcases hClass with h | h
      · rw [h.1, if_pos rfl] at hm
        exact (left5_ne_right5 hm.symm).elim
      · rw [h.1, if_neg left5_ne_right5.symm] at hm
        exact (left5_ne_right5 hm).elim
    · exact monic_eq_of_dvd_of_same_degree ha'M hb (ha'Degree.trans hbDegree.symm) he
  let g := Int.castRingHom (ZMod 19)
  let A := a.map g
  have hAM : A.Monic := ha.map g
  have hADegree : A.natDegree = 6 := (ha.natDegree_map g).trans haDegree
  have hA0 : A.coeff 0 = 1 := by
    rw [show A = a.map g from rfl, coeff_map, haC, map_one]
  have h19 : A * A.reflect 6 = H.map g := by
    rw [show A = a.map g from rfl, reflect_map, ← Polynomial.map_mul]
    have he : a * a.reflect 6 = H := by
      change a * a' = H
      rwa [hEq]
    exact congrArg (Polynomial.map g) he
  have hD : reciprocal19 ∣ A * A.reflect 6 := h19 ▸ reciprocal19_dvd
  have both : reciprocal19 ∣ A ∧ reciprocal19 ∣ A.reflect 6 := by
    rcases reciprocal19_irreducible.prime.dvd_mul.mp hD with he | he
    · refine ⟨he, ?_⟩
      simpa only [reciprocal19_reflect] using reflect_dvd_of_monic 2 6 reciprocal19_monic
        reciprocal19_degree hADegree.le (by decide) hAM.ne_zero he
    · refine ⟨?_, he⟩
      simpa only [reciprocal19_reflect, reflect_invol] using reflect_dvd_of_monic 2 6 reciprocal19_monic
        reciprocal19_degree (reflect_degree_le hADegree.le) (by decide)
        (reflect_monic_of_constant_one hADegree.le hA0).ne_zero he
  apply reciprocal19_sq_not_dvd
  rw [← h19, pow_two]
  exact mul_dvd_mul both.1 both.2

theorem independent_triangle_profile_rational_irreducible :
    Irreducible ((triangleProfilePolynomial true).map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (triangleProfilePolynomial_monic true).isPrimitive).mp
    independent_triangle_profile_irreducible

end SaariVerification
