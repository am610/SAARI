import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic

/-!
Field trace separates a relation among square roots into relations within
each square class. The trace of a square root outside the base field is
zero because some automorphism negates it.
-/
namespace SaariVerification

open scoped BigOperators

noncomputable section

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] in
private theorem trace_zero_of_sq_mem_bot (r : L)
    (hsq : r ^ 2 ∈ (⊥ : IntermediateField K L)) (hr : r ∉ (⊥ : IntermediateField K L)) :
    Algebra.trace K L r = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[K] L, σ r ≠ r := by
    by_contra! h
    apply hr
    rw [← InfiniteGalois.fixedField_bot]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr (fun σ _ => h σ)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hsq
  have he : (σ r) ^ 2 = r ^ 2 := by rw [← map_pow, ← ha, σ.commutes]
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hσ
  have ht := Algebra.trace_eq_of_algEquiv σ r
  rw [hneg, map_neg] at ht
  have hz : 2 * Algebra.trace K L r = 0 := by linear_combination -ht
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- If a sum of elements whose squares lie in the base field is zero, the
    part lying in any one square class is zero. An element has the class
    represented by `a` if its ratio to `a` lies in the base field. -/
theorem sum_squareClass_eq_zero {ι : Type*} (s : Finset ι) (z : ι → L)
    (hz : ∀ i ∈ s, z i ^ 2 ∈ (⊥ : IntermediateField K L))
    (hsum : ∑ i ∈ s, z i = 0) (a : L) (ha : a ≠ 0)
    (ha₂ : a ^ 2 ∈ (⊥ : IntermediateField K L))
    [DecidablePred (fun i => z i / a ∈ (⊥ : IntermediateField K L))] :
    ∑ i ∈ s.filter (fun i => z i / a ∈ (⊥ : IntermediateField K L)), z i = 0 := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let n := (Module.finrank K L : L)
  have hnpos : 0 < Module.finrank K L := Module.finrank_pos
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  have ht (i : ι) (hi : i ∈ s) :
      algebraMap K L (Algebra.trace K L (z i / a)) =
        if z i / a ∈ (⊥ : IntermediateField K L) then n * (z i / a) else 0 := by
    by_cases h : z i / a ∈ (⊥ : IntermediateField K L)
    · rw [if_pos h]
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h
      rw [← hc, Algebra.trace_algebraMap, nsmul_eq_mul, map_mul, map_natCast]
    · rw [if_neg h, trace_zero_of_sq_mem_bot (z i / a) _ h, map_zero]
      rw [div_pow]
      exact (⊥ : IntermediateField K L).div_mem (hz i hi) ha₂
  have hsumTrace : ∑ i ∈ s, algebraMap K L (Algebra.trace K L (z i / a)) = 0 := by
    rw [← map_sum, ← map_sum]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, zero_mul, map_zero, map_zero]
  have he := (Finset.sum_congr rfl ht).symm.trans hsumTrace
  rw [← Finset.sum_filter, ← Finset.mul_sum] at he
  have hzero := (mul_eq_zero.mp he).resolve_left hn
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (inv_ne_zero ha)

/-- A square-root sum that evaluates termwise to positive real values can
    lie in the base field only when every summand is in that field. -/
theorem squareClass_mem_base_of_positive_sum {ι : Type*} [Fintype ι] (R : Subring L)
    (ev : R →+* ℂ) (z : ι → R) (c : R)
    (hz : ∀ i, (z i : L) ^ 2 ∈ (⊥ : IntermediateField K L))
    (hc : (c : L) ∈ (⊥ : IntermediateField K L)) (hcne : (c : L) ≠ 0)
    (hsum : ∑ i, z i = c) (hpos : ∀ i, 0 < (ev (z i)).re) (i : ι) :
    (z i : L) ∈ (⊥ : IntermediateField K L) := by
  classical
  by_contra h
  let a := (z i : L)
  let z' (j : Option ι) : R := j.elim (-c) z
  have ha : a ≠ 0 := by
    intro ha
    have he : z i = 0 := Subtype.ext ha
    simpa [he] using hpos i
  have hsq (j : Option ι) (_ : j ∈ Finset.univ) :
      (z' j : L) ^ 2 ∈ (⊥ : IntermediateField K L) := by
    cases j with
    | none =>
      change ((-c : R) : L) ^ 2 ∈ (⊥ : IntermediateField K L)
      rw [Subring.coe_neg, pow_two]
      have hneg := (⊥ : IntermediateField K L).neg_mem hc
      exact (⊥ : IntermediateField K L).mul_mem hneg hneg
    | some j => exact hz j
  have hsum' : ∑ j : Option ι, (z' j : L) = 0 := by
    change ∑ j : Option ι, R.subtype (z' j) = 0
    rw [← map_sum, Fintype.sum_option]
    simp [z', hsum]
  let S := Finset.univ.filter (fun j : Option ι => (z' j : L) / a ∈ (⊥ : IntermediateField K L))
  have hsome : some i ∈ S := by
    change some i ∈ Finset.univ.filter
      (fun j : Option ι => (z' j : L) / a ∈ (⊥ : IntermediateField K L))
    simp [z', ← show a = (z i : L) from rfl, div_self ha, IntermediateField.one_mem]
  have hnone : none ∉ S := by
    intro hn
    have hm : -(c : L) / a ∈ (⊥ : IntermediateField K L) :=
      (Finset.mem_filter.mp hn).2
    apply h
    have he : -(c : L) / (-(c : L) / a) = a := by
      field_simp [hcne, ha]
    change a ∈ (⊥ : IntermediateField K L)
    rw [← he]
    exact (⊥ : IntermediateField K L).div_mem ((⊥ : IntermediateField K L).neg_mem hc) hm
  have hzero : ∑ j ∈ S, (z' j : L) = 0 :=
    sum_squareClass_eq_zero Finset.univ (fun j => (z' j : L)) hsq hsum' a ha (hz i)
  have hzeroR : ∑ j ∈ S, z' j = 0 := by
    apply Subtype.ext
    change R.subtype (∑ j ∈ S, z' j) = R.subtype 0
    rwa [map_sum, map_zero]
  have hreal : ∑ j ∈ S, (ev (z' j)).re = 0 := by
    simpa only [map_sum, map_zero, Complex.re_sum, Complex.zero_re] using
      congrArg (fun x => (ev x).re) hzeroR
  have hterm (j : Option ι) (hj : j ∈ S) : 0 < (ev (z' j)).re := by
    cases j with
    | none => exact False.elim (hnone hj)
    | some k => exact hpos k
  exact (Finset.sum_pos hterm ⟨_, hsome⟩).ne' hreal

end

section Adjoin

open Polynomial

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

omit [CharZero K] in
private theorem normal_adjoin_singleton_of_sq_mem_bot (x : L)
    (hx : x ^ 2 ∈ (⊥ : IntermediateField K L)) :
    Normal K (IntermediateField.adjoin K {x}) := by
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx
  let E := IntermediateField.adjoin K ({x} : Set L)
  let y : E := ⟨x, IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  let p : K[X] := X ^ 2 - C a
  have hp : p ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have hy : algebraMap K E a = y ^ 2 := by
    apply Subtype.ext
    exact ha
  have hf : p.map (algebraMap K E) = (X - C y) * (X - C (-y)) := by
    simp only [p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      hy, map_pow, map_neg]
    ring
  have hs : p.Splits (algebraMap K E) := by
    apply (splits_id_iff_splits _).mp
    rw [hf]
    exact splits_mul _ (splits_X_sub_C _) (splits_X_sub_C _)
  have hroot (r : L) : r ∈ p.rootSet L ↔ r = x ∨ r = -x := by
    rw [mem_rootSet_of_ne hp]
    simp only [p, map_sub, map_pow, aeval_X, aeval_C, ha, sub_eq_zero]
    exact sq_eq_sq_iff_eq_or_eq_neg
  have hgen : E = IntermediateField.adjoin K (p.rootSet L) := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (by
        intro r hr
        rw [Set.mem_singleton_iff] at hr
        subst r
        exact IntermediateField.subset_adjoin K _ ((hroot x).mpr (Or.inl rfl)))
    · exact IntermediateField.adjoin_le_iff.mpr (by
        intro r hr
        rcases (hroot r).mp hr with rfl | rfl
        · exact y.property
        · exact E.neg_mem y.property)
  letI : p.IsSplittingField K E := IntermediateField.isSplittingField_iff.mpr ⟨hs, hgen⟩
  exact Normal.of_isSplittingField p

/-- Adjoining a family of square roots of base-field elements gives a
    Galois extension in characteristic zero. -/
theorem isGalois_adjoin_square_roots {ι : Type*} (x : ι → L)
    (hx : ∀ i, (x i) ^ 2 ∈ (⊥ : IntermediateField K L)) :
    IsGalois K (IntermediateField.adjoin K (Set.range x)) := by
  have he : Set.range x = ⋃ i, ({x i} : Set L) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    exact exists_congr (fun i => eq_comm)
  rw [he, IntermediateField.adjoin_iUnion]
  letI : ∀ i, Normal K (IntermediateField.adjoin K ({x i} : Set L)) :=
    fun i => normal_adjoin_singleton_of_sq_mem_bot (x i) (hx i)
  let E : IntermediateField K L := ⨆ i, IntermediateField.adjoin K ({x i} : Set L)
  change IsGalois K E
  letI hN : Normal K E := IntermediateField.normal_iSup K L _
  letI : Algebra.IsAlgebraic K E := hN.toIsAlgebraic
  exact isGalois_iff.mpr ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, hN⟩

end Adjoin
end SaariVerification
