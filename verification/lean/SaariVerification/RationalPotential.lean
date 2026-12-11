import Mathlib.FieldTheory.RatFunc.Degree

/-!
In a constant sum of reciprocal polynomials, the reciprocal terms with
nonconstant denominators sum to zero. Their sum, if nonzero, has negative
rational-function degree, whereas a nonzero constant has degree zero.
-/
namespace SaariVerification

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

private theorem intDegree_sum_lt_zero {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (h : ∀ i ∈ s, (f i).intDegree < 0) (hne : (∑ i ∈ s, f i) ≠ 0) :
    (∑ i ∈ s, f i).intDegree < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at *
    have hfa : (f a).intDegree < 0 := h a (Finset.mem_insert_self a s)
    have hfa_ne : f a ≠ 0 := by
      intro h0
      rw [h0, RatFunc.intDegree_zero] at hfa
      exact (lt_irrefl 0) hfa
    by_cases htail : (∑ i ∈ s, f i) = 0
    · rwa [htail, add_zero]
    · have hs : (∑ i ∈ s, f i).intDegree < 0 :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) htail
      exact (RatFunc.intDegree_add_le htail hne).trans_lt (max_lt hfa hs)

private theorem intDegree_reciprocal_poly_lt_zero (p : Polynomial K) (hn : 0 < p.natDegree) :
    ((algebraMap (Polynomial K) (RatFunc K) p)⁻¹).intDegree < 0 := by
  let a := algebraMap (Polynomial K) (RatFunc K) p
  have hp : p ≠ 0 := by intro h; simp [h] at hn
  have ha : a ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := K))).mpr hp
  have hprod := RatFunc.intDegree_mul (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha, RatFunc.intDegree_one] at hprod
  have hdeg : a.intDegree = (p.natDegree : ℤ) := RatFunc.intDegree_polynomial
  rw [hdeg] at hprod
  have hpos : (0 : ℤ) < p.natDegree := by exact_mod_cast hn
  change a⁻¹.intDegree < 0
  omega

/-- The summands with nonconstant polynomial denominators in a constant
    reciprocal sum cancel among themselves. -/
theorem nonconstant_reciprocal_sum_eq_zero {ι : Type*} [Fintype ι]
    (p : ι → Polynomial K) (c : K)
    (hsum : (∑ i, (algebraMap (Polynomial K) (RatFunc K) (p i))⁻¹) = RatFunc.C c) :
    (∑ i ∈ Finset.univ.filter (fun i => 0 < (p i).natDegree),
        (algebraMap (Polynomial K) (RatFunc K) (p i))⁻¹) = 0 := by
  classical
  let f (i : ι) := (algebraMap (Polynomial K) (RatFunc K) (p i))⁻¹
  let S := Finset.univ.filter (fun i => 0 < (p i).natDegree)
  let T := Finset.univ.filter (fun i => ¬0 < (p i).natDegree)
  have hconst : (∑ i ∈ T, f i) = RatFunc.C (∑ i ∈ T, ((p i).coeff 0)⁻¹) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hdeg := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
    dsimp only [f]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C, map_inv₀]
    simp
  have hpartition : (∑ i ∈ S, f i) + (∑ i ∈ T, f i) = ∑ i, f i :=
    Finset.sum_filter_add_sum_filter_not _ _ f
  have hdegree_eq : (∑ i ∈ S, f i) = RatFunc.C (c - ∑ i ∈ T, ((p i).coeff 0)⁻¹) := by
    rw [hsum, hconst] at hpartition
    rw [map_sub]
    exact eq_sub_of_add_eq hpartition
  change (∑ i ∈ S, f i) = 0
  by_contra hne
  have hlt := intDegree_sum_lt_zero S f (fun i hi =>
    intDegree_reciprocal_poly_lt_zero (p i) (Finset.mem_filter.mp hi).2) hne
  rw [hdegree_eq, RatFunc.intDegree_C] at hlt
  exact (lt_irrefl 0) hlt

end
end SaariVerification
