import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace SaariVerification

open Polynomial

private theorem polynomial_eq_of_eval_eq_on_set {K : Type*} [CommRing K] [IsDomain K]
    (p q : K[X]) (points : Finset K)
    (hp : p.natDegree < points.card) (hq : q.natDegree < points.card)
    (h : ∀ x ∈ points, p.eval x = q.eval x) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - q) points
  · intro x hx
    rw [eval_sub, h x hx, sub_self]
  · exact (natDegree_sub_le p q).trans_lt (max_lt hp hq)

/-- A grid verifies a bivariate polynomial identity whenever both
coordinate degree bounds are smaller than the corresponding grid sizes. -/
theorem bivariate_eq_of_eval_eq_on_grid {K : Type*} [CommRing K] [IsDomain K]
    (p q : K[X][X]) (scales angles : Finset K)
    (hpAngle : p.natDegree < angles.card) (hqAngle : q.natDegree < angles.card)
    (hpScale : ∀ i, (p.coeff i).natDegree < scales.card)
    (hqScale : ∀ i, (q.coeff i).natDegree < scales.card)
    (h : ∀ x ∈ scales, ∀ y ∈ angles, p.eval₂ (evalRingHom x) y = q.eval₂ (evalRingHom x) y) : p = q := by
  have hSlice (x : K) (hx : x ∈ scales) : p.map (evalRingHom x) = q.map (evalRingHom x) := by
    apply polynomial_eq_of_eval_eq_on_set _ _ angles (natDegree_map_le.trans_lt hpAngle)
      (natDegree_map_le.trans_lt hqAngle)
    intro y hy
    simpa only [eval_map] using h x hx y hy
  apply Polynomial.ext
  intro i
  apply polynomial_eq_of_eval_eq_on_set _ _ scales (hpScale i) (hqScale i)
  intro x hx
  have he := congrArg (fun r : K[X] => r.coeff i) (hSlice x hx)
  simpa only [coeff_map, coe_evalRingHom] using he

end SaariVerification
