import SaariVerification.SignedSumRecovery
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace SaariVerification

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At the positive-sign sum, the derivative of the norm along a path
is the derivative of the all-positive factor times the other factors. -/
theorem signedSumNorm_hasDerivAt (w : ℝ → ι → ℝ) (v : ι → ℝ)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (v i) 0) :
    let U := ∑ i, w 0 i
    HasDerivAt (fun t => signedSumNorm (w t) U)
      (-(∑ i, v i) * signedSumOmittedProduct (w 0) U (fun _ => false)) 0 := by
  intro U
  let plus : ι → Bool := fun _ => false
  let factor (s : ι → Bool) (t : ℝ) := U - signedSum (w t) s
  have hFactor (s : ι → Bool) : HasDerivAt (factor s) (-signedSum v s) 0 := by
    have hi (i : ι) : HasDerivAt (fun t => if s i then -(w t i) else w t i)
        (if s i then -v i else v i) 0 := by
      cases hs : s i <;> simp [hs, hw, (hw i).neg]
    exact (HasDerivAt.sum (fun i _ => hi i)).const_sub U
  have hRest := HasDerivAt.finset_prod (u := Finset.univ.erase plus) (fun s _ => hFactor s)
  have hProd := (hFactor plus).mul hRest
  have hFn : (fun t => factor plus t * ∏ s ∈ Finset.univ.erase plus, factor s t) =
      fun t => signedSumNorm (w t) U := by
    funext t
    exact Finset.mul_prod_erase Finset.univ (fun s => factor s t) (Finset.mem_univ plus)
  have hp : factor plus 0 = 0 := by simp [factor, plus, U, signedSum]
  have hv : signedSum v plus = ∑ i, v i := by simp [signedSum, plus]
  rw [hFn, hp, hv, zero_mul, add_zero] at hProd
  exact hProd

/-- A nonzero variation of positive potential gives a nonzero
variation of the signed norm at the same real shape. -/
theorem signedSumNorm_nonzero_derivative (w : ℝ → ι → ℝ) (v : ι → ℝ)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (v i) 0) (hpos : ∀ i, 0 < w 0 i)
    (hv : (∑ i, v i) ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => signedSumNorm (w t) (∑ i, w 0 i)) d 0 := by
  let U := ∑ i, w 0 i
  let p := signedSumOmittedProduct (w 0) U (fun _ => false)
  have hp : 0 < p := by
    apply Finset.prod_pos
    intro s hs
    exact sub_pos.mpr (signedSum_strictly_lt_of_positive (w 0) hpos s (Finset.mem_erase.mp hs).1)
  exact ⟨-(∑ i, v i) * p, mul_ne_zero (neg_ne_zero.mpr hv) hp.ne', signedSumNorm_hasDerivAt w v hw⟩

end SaariVerification
