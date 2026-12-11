import SaariVerification.NormalizedProjectivePole

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 185000 in
set_option maxHeartbeats 3900000 in
/-- If poles of the complementary group exclude poles outside the
group at every normalized place, its partial potential is a constant.
The total potential supplies cancellation at any such place. -/
theorem partial_potential_constant_of_normalized_pole_separation {k K L : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [FiniteDimensional K L]
    {ι : Type*} [Fintype ι] (ℓ : ι → K) (coords : Option ι → K)
    (hOne : coords none = 1) (hGen : IntermediateField.adjoin k (Set.range coords) = ⊤)
    (P : Finset ι) (U : k) (hU : ∑ i, (ℓ i)⁻¹ = algebraMap k K U)
    (hSeparate : ∀ j, coords j ≠ 0 →
      let R := projectiveChartRing k coords j
      let C := integralClosure R L
      ∀ (p : Ideal C) (hp : p.IsPrime), letI := hp
      p ≠ ⊥ → IsDiscreteValuationRing (Localization.AtPrime p) →
      let A := Localization.AtPrime p
      ∀ f : A →+* L,
        (∀ a : C, f (algebraMap C A a) = algebraMap C L a) →
        (∃ i ∈ P, algebraMap K L ((ℓ i)⁻¹) ∉ Set.range (f : A → L)) →
        ∀ i, i ∉ P → algebraMap K L ((ℓ i)⁻¹) ∈ Set.range (f : A → L)) :
    (∑ i ∈ P, (ℓ i)⁻¹) ∈ Set.range (algebraMap k K) := by
  classical
  by_contra hConst
  obtain ⟨j, hj, p, hp, hp₀, hDvr, _, f, hf, hPole⟩ :=
    exists_normalized_projective_discrete_pole (L := L) coords hOne hGen hConst
  letI : p.IsPrime := hp
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let v (i : ι) := algebraMap K L ((ℓ i)⁻¹)
  have hSum (T : Finset ι) (h : ∀ i ∈ T, v i ∈ Set.range (f : A → L)) :
      (∑ i ∈ T, v i) ∈ Set.range (f : A → L) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by rw [Finset.sum_empty]; exact map_zero f⟩
    | @insert i T hi ih =>
      obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self _ _)
      obtain ⟨b, hb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      refine ⟨a + b, ?_⟩
      change f (a + b) = _
      rw [map_add, ha, hb, Finset.sum_insert hi]
  have hMember : ∃ i ∈ P, v i ∉ Set.range (f : A → L) := by
    by_contra! h
    apply hPole
    rw [map_sum]
    exact hSum P h
  have hOther : (∑ i ∈ Finset.univ \ P, v i) ∈ Set.range (f : A → L) := by
    apply hSum
    intro i hi
    exact hSeparate j hj p hp hp₀ hDvr f hf hMember i (Finset.mem_sdiff.mp hi).2
  have hTotal : (∑ i, v i) ∈ Set.range (f : A → L) := by
    change (∑ i, algebraMap K L ((ℓ i)⁻¹)) ∈ Set.range (f : A → L)
    rw [← map_sum, hU]
    refine ⟨algebraMap C A (algebraMap R C (algebraMap k R U)), ?_⟩
    rw [hf, ← IsScalarTower.algebraMap_apply R C L, IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply k R K]
  have hSplit : (∑ i ∈ Finset.univ \ P, v i) + (∑ i ∈ P, v i) = ∑ i, v i :=
    Finset.sum_sdiff (Finset.subset_univ P)
  have hDiff : (∑ i ∈ P, v i) = (∑ i, v i) - ∑ i ∈ Finset.univ \ P, v i := by
    linear_combination hSplit
  apply hPole
  rw [map_sum]
  change (∑ i ∈ P, v i) ∈ Set.range (f : A → L)
  rw [hDiff]
  obtain ⟨a, ha⟩ := hTotal
  obtain ⟨b, hb⟩ := hOther
  exact ⟨a - b, (map_sub f a b).trans (congrArg₂ Sub.sub ha hb)⟩

end SaariVerification
