import SaariVerification.FiniteAlternatingPathInfinityTerms

namespace SaariVerification

open scoped LaurentSeries BigOperators

/-- A coefficient bound gives a Laurent term, including when the coefficient at the bound vanishes. -/
theorem LaurentTermAt.of_coeffs {K : Type*} [Field K] {f : K⸨X⸩} {n : ℤ}
    (h : ∀ l < n, f.coeff l = 0) : LaurentTermAt f n (f.coeff n) := by
  refine ⟨?_, rfl⟩
  by_cases hZero : f = 0
  · simp [hZero]
  rw [← HahnSeries.order_eq_orderTop_of_ne hZero, WithTop.coe_le_coe]
  exact le_of_not_gt (fun hl => HahnSeries.coeff_order_ne_zero hZero (h _ hl))

/-- A sum of Laurent terms with a common lower bound has the sum of
their boundary coefficients at that exponent. -/
theorem LaurentTermAt.finset_sum {K ι : Type*} [Field K] (S : Finset ι)
    {f : ι → K⸨X⸩} {v : ι → K} {p : ℤ} (h : ∀ i ∈ S, LaurentTermAt (f i) p (v i)) :
    LaurentTermAt (∑ i ∈ S, f i) p (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨by simp, by simp⟩
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The Laurent support bound and first force coefficient follow from
the corresponding data for the positions and inverse signed lengths. -/
theorem laurent_newton_force_term {K ι : Type*} [Field K] [Fintype ι]
    (X : ι → K⸨X⸩) (W : ι → ι → K⸨X⸩) (p q : ℤ) (x : ι → K) (w : ι → ι → K)
    (hX : ∀ i, LaurentTermAt (X i) p (x i)) (hW : ∀ i j, LaurentTermAt (W i j) q (w i j))
    (i : ι) : LaurentTermAt (∑ j, (X j - X i) * W i j ^ 3) (p + 3 * q)
      (∑ j, (x j - x i) * w i j ^ 3) :=
  LaurentTermAt.finset_sum Finset.univ (fun j _ => ((hX j).sub (hX i)).mul (hW i j).cube)

end SaariVerification
