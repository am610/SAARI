import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def signedSum (w : ι → R) (sign : ι → Bool) : R :=
  ∑ i, if sign i then -w i else w i

def signedSumNorm (w : ι → R) (U : R) : R :=
  ∏ sign : ι → Bool, (U - signedSum w sign)

def signedSumOmittedProduct (w : ι → R) (U : R) (sign : ι → Bool) : R :=
  ∏ other ∈ Finset.univ.erase sign, (U - signedSum w other)

def signedSumNormDerivative (w : ι → R) (U : R) : R :=
  ∑ sign : ι → Bool, signedSumOmittedProduct w U sign

def signedSumRecoveryNumerator (w : ι → R) (U : R) (i : ι) : R :=
  ∑ sign : ι → Bool, (if sign i then -w i else w i) * signedSumOmittedProduct w U sign

variable {S : Type*} [CommRing S]

omit [DecidableEq ι] in
theorem map_signedSum (f : R →+* S) (w : ι → R) (sign : ι → Bool) :
    f (signedSum w sign) = signedSum (f ∘ w) sign := by
  simp only [signedSum, map_sum, apply_ite f, map_neg, Function.comp_apply]

theorem map_signedSumNorm (f : R →+* S) (w : ι → R) (U : R) :
    f (signedSumNorm w U) = signedSumNorm (f ∘ w) (f U) := by
  simp only [signedSumNorm, map_prod, map_sub, map_signedSum]

theorem map_signedSumNormDerivative (f : R →+* S) (w : ι → R) (U : R) :
    f (signedSumNormDerivative w U) = signedSumNormDerivative (f ∘ w) (f U) := by
  simp only [signedSumNormDerivative, signedSumOmittedProduct, map_sum, map_prod, map_sub, map_signedSum]

theorem map_signedSumRecoveryNumerator (f : R →+* S) (w : ι → R) (U : R) (i : ι) :
    f (signedSumRecoveryNumerator w U i) = signedSumRecoveryNumerator (f ∘ w) (f U) i := by
  simp only [signedSumRecoveryNumerator, signedSumOmittedProduct, map_sum, map_prod, map_mul, map_sub,
    map_signedSum, apply_ite f, map_neg, Function.comp_apply]

private theorem signedSumOmittedProduct_eq_zero (w : ι → R) {sign : ι → Bool}
    (h : sign ≠ fun _ => false) :
    signedSumOmittedProduct w (∑ i, w i) sign = 0 := by
  unfold signedSumOmittedProduct
  have hMem : (fun _ : ι => false) ∈ (Finset.univ : Finset (ι → Bool)).erase sign :=
    Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
  apply Finset.prod_eq_zero hMem
  simp [signedSum]

private theorem signedSumNormDerivative_at_sum (w : ι → R) :
    signedSumNormDerivative w (∑ i, w i) = signedSumOmittedProduct w (∑ i, w i) (fun _ => false) := by
  unfold signedSumNormDerivative
  apply Finset.sum_eq_single (fun _ => false)
  · exact fun sign _ h => signedSumOmittedProduct_eq_zero w h
  · simp

/-- On the fixed-sum level the weighted sum of omitted products
recovers each coordinate after multiplication by the norm derivative. -/
theorem signedSumRecoveryNumerator_at_sum (w : ι → R) (i : ι) :
    signedSumRecoveryNumerator w (∑ j, w j) i = w i * signedSumNormDerivative w (∑ j, w j) := by
  rw [signedSumNormDerivative_at_sum]
  unfold signedSumRecoveryNumerator
  calc
    _ = (if (fun _ : ι => false) i then -w i else w i) *
      signedSumOmittedProduct w (∑ j, w j) (fun _ => false) := by
      apply Finset.sum_eq_single (fun _ => false)
      · intro sign _ h
        rw [signedSumOmittedProduct_eq_zero w h, mul_zero]
      · simp
    _ = _ := rfl

omit [DecidableEq ι] in
theorem signedSum_strictly_lt_of_positive (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (sign : ι → Bool) (h : sign ≠ fun _ => false) : signedSum w sign < ∑ i, w i := by
  have hSome : ∃ i, sign i = true := by
    by_contra! hn
    exact h (funext fun i => Bool.eq_false_of_not_eq_true (hn i))
  obtain ⟨i, hi⟩ := hSome
  unfold signedSum
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : sign j = true
    · simpa [hj] using (neg_le_self (hw j).le)
    · simp [hj]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa [hi] using (neg_lt_self (hw i))

/-- Every other signed sum is smaller at a positive point. Consequently
the fixed-sum root of the norm polynomial is simple there. -/
theorem signedSumNormDerivative_positive (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    0 < signedSumNormDerivative w (∑ i, w i) := by
  rw [signedSumNormDerivative_at_sum]
  unfold signedSumOmittedProduct
  apply Finset.prod_pos
  intro sign hSign
  exact sub_pos.mpr (signedSum_strictly_lt_of_positive w hw sign (Finset.mem_erase.mp hSign).1)

def signChange (ε : ι → Bool) (w : ι → R) (i : ι) : R :=
  if ε i then -w i else w i

private def signChangeEquiv (ε : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun s i := Bool.xor (s i) (ε i)
  invFun s i := Bool.xor (s i) (ε i)
  left_inv s := by
    funext i
    change Bool.xor (Bool.xor (s i) (ε i)) (ε i) = s i
    cases hs : s i <;> cases he : ε i <;> simp [hs, he]
  right_inv s := by
    funext i
    change Bool.xor (Bool.xor (s i) (ε i)) (ε i) = s i
    cases hs : s i <;> cases he : ε i <;> simp [hs, he]

omit [Fintype ι] [DecidableEq ι] in
private theorem signChange_apply_twice (ε s : ι → Bool) (w : ι → R) (i : ι) :
    signChange s (signChange ε w) i = signChange (signChangeEquiv ε s) w i := by
  cases hs : s i <;> cases he : ε i <;> simp [signChange, signChangeEquiv, hs, he]

omit [DecidableEq ι] in
private theorem signedSum_signChange (ε s : ι → Bool) (w : ι → R) :
    signedSum (signChange ε w) s = signedSum w (signChangeEquiv ε s) := by
  unfold signedSum
  exact Finset.sum_congr rfl fun i _ => signChange_apply_twice ε s w i

private theorem signedSumOmittedProduct_signChange (ε s : ι → Bool) (w : ι → R) (U : R) :
    signedSumOmittedProduct (signChange ε w) U s =
      signedSumOmittedProduct w U (signChangeEquiv ε s) := by
  let e := signChangeEquiv ε
  unfold signedSumOmittedProduct
  refine Finset.prod_bij (fun u _ => e u) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩
  · intro p _ q _ h
    exact e.injective h
  · intro u hu
    refine ⟨e.symm u, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply u⟩
    intro he
    exact (Finset.mem_erase.mp hu).1 ((e.apply_symm_apply u).symm.trans (congrArg e he))
  · intro u _
    rw [signedSum_signChange]

theorem signedSumNorm_signChange (ε : ι → Bool) (w : ι → R) (U : R) :
    signedSumNorm (signChange ε w) U = signedSumNorm w U := by
  simp only [signedSumNorm, signedSum_signChange]
  exact Equiv.prod_comp (signChangeEquiv ε) (fun s => U - signedSum w s)

theorem signedSumNormDerivative_signChange (ε : ι → Bool) (w : ι → R) (U : R) :
    signedSumNormDerivative (signChange ε w) U = signedSumNormDerivative w U := by
  simp only [signedSumNormDerivative, signedSumOmittedProduct_signChange]
  exact Equiv.sum_comp (signChangeEquiv ε) (signedSumOmittedProduct w U)

theorem signedSumRecoveryNumerator_signChange (ε : ι → Bool) (w : ι → R) (U : R) (i : ι) :
    signedSumRecoveryNumerator (signChange ε w) U i = signedSumRecoveryNumerator w U i := by
  change (∑ s : ι → Bool, signChange s (signChange ε w) i * signedSumOmittedProduct (signChange ε w) U s) =
    ∑ s : ι → Bool, signChange s w i * signedSumOmittedProduct w U s
  simp only [signChange_apply_twice, signedSumOmittedProduct_signChange]
  exact Equiv.sum_comp (signChangeEquiv ε) (fun s => signChange s w i * signedSumOmittedProduct w U s)

end SaariVerification
