import Mathlib.Algebra.Field.Basic

namespace SaariVerification

/-- In a cluster whose pairwise squared lengths vanish, distinct pairs
with nonzero separation have a common circular component. The other
circular component separates every pair in the cluster. -/
theorem circular_cluster_injective_column {F ι : Type*} [Field F] (x y : ι → F)
    (hZero : ∀ i j, (x i - x j) * (y i - y j) = 0)
    (hDistinct : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j) :
    Function.Injective x ∨ Function.Injective y := by
  classical
  have hyEq {a b : ι} (h : x a ≠ x b) : y a = y b :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hZero a b)).resolve_left (sub_ne_zero.mpr h))
  by_cases h : ∃ a b, x a ≠ x b
  · obtain ⟨a, b, hab⟩ := h
    have hy (c : ι) : y c = y a := by
      by_cases hca : x c = x a
      · have hcb : x c ≠ x b := by rwa [hca]
        exact (hyEq hcb).trans (hyEq hab).symm
      · exact hyEq hca
    refine Or.inl fun i j hij => ?_
    by_contra hne
    exact ((hDistinct i j hne).resolve_left (not_not_intro hij)) ((hy i).trans (hy j).symm)
  · refine Or.inr fun i j hij => ?_
    by_contra hne
    exact h ⟨i, j, (hDistinct i j hne).resolve_right (not_not_intro hij)⟩

end SaariVerification
