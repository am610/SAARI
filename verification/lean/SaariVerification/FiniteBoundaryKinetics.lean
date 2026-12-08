import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
At a finite limiting shape, vanishing shape velocities would make the
limiting inertial velocity a rigid rotation. The conserved inertia,
angular momentum and kinetic energy then contradict the strict
angular-momentum inequality of a nonrigid physical orbit.
-/
namespace SaariVerification

open scoped BigOperators

/-- The strict angular inequality excludes a finite shape whose shape
    velocity vanishes in the residue field. -/
theorem finite_boundary_no_zero_shape_velocity {k A K F ι : Type*}
    [Field k] [CommRing A] [Field K] [Field F] [Algebra k A] [Algebra k K] [Fintype ι]
    (f : A →ₐ[k] K) (hf : Function.Injective f) (r : A →+* F)
    (x y dx dy : ι → A) (ω : K) (I L U : k) (hI₀ : I ≠ 0) (hStrict : I * U ≠ L ^ 2)
    (hI : (∑ i : ι, ((f (x i)) ^ 2 + (f (y i)) ^ 2)) = algebraMap k K I)
    (hL : (∑ i : ι, (f (x i) * (f (dy i) + ω * f (x i)) -
      f (y i) * (f (dx i) - ω * f (y i)))) = algebraMap k K L)
    (hU : (∑ i : ι, ((f (dx i) - ω * f (y i)) ^ 2 + (f (dy i) + ω * f (x i)) ^ 2)) =
      algebraMap k K U)
    (hDX : ∀ i, r (dx i) = 0) (hDY : ∀ i, r (dy i) = 0) : False := by
  let P : A := ∑ i, ((x i) ^ 2 + (y i) ^ 2)
  let Q : A := ∑ i, (x i * dy i - y i * dx i)
  have hP : f P = algebraMap k K I := by
    simpa only [P, map_sum, map_add, map_pow] using hI
  have hQ : f Q + ω * f P = algebraMap k K L := by
    rw [← hL]
    simp only [Q, P, map_sum, map_add, map_sub, map_mul, map_pow, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let w : A := (algebraMap k A L - Q) * algebraMap k A I⁻¹
  have hw : f w = ω := by
    have hNonzero : algebraMap k K I ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hI₀
    simp only [w, map_mul, map_sub, f.commutes, map_inv₀, ← div_eq_mul_inv]
    apply (div_eq_iff hNonzero).mpr
    rw [hP] at hQ
    linear_combination -hQ
  have hPA : P = algebraMap k A I := hf (hP.trans (f.commutes I).symm)
  have hQA : Q + w * P = algebraMap k A L := by
    apply hf
    simpa only [map_add, map_mul, hw, f.commutes] using hQ
  have hTA : (∑ i, ((dx i - w * y i) ^ 2 + (dy i + w * x i) ^ 2)) = algebraMap k A U := by
    apply hf
    simpa only [map_sum, map_add, map_sub, map_mul, map_pow, hw, f.commutes] using hU
  let c : k →+* F := r.comp (algebraMap k A)
  have hIP : r P = c I := congrArg r hPA
  have hLQ : r w * r P = c L := by
    have hq : r Q = 0 := by simp [Q, hDX, hDY]
    have h := congrArg r hQA
    simpa only [map_add, map_mul, hq, zero_add] using h
  have hUP : r w ^ 2 * r P = c U := by
    calc
      r w ^ 2 * r P = r (∑ i, ((dx i - w * y i) ^ 2 + (dy i + w * x i) ^ 2)) := by
        simp only [P, map_sum, map_pow, map_add, map_sub, map_mul, hDX, hDY,
          zero_sub, zero_add, neg_sq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = c U := congrArg r hTA
  apply hStrict
  apply c.injective
  rw [map_mul, map_pow, ← hIP, ← hUP, ← hLQ]
  ring

end SaariVerification
