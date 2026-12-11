import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 6300000 in
/-- When only the incident exterior force has a pole, its residue
is split between the triple center and the relative positions. -/
theorem attached_exterior_force_terms (j : ℤ) (hj : j < 0) (E : Fin 3 → K⸨X⸩) (c : K)
    (hE₀ : LaurentTermAt (E 0) j c)
    (hE₁ : LaurentTermAt (E 1) 0 ((E 1).coeff 0))
    (hE₂ : LaurentTermAt (E 2) 0 ((E 2).coeff 0)) :
    LaurentTermAt (- (∑ i, E i) / 3) j (-c / 3) ∧
      ∀ i, LaurentTermAt (E i - (∑ a, E a) / 3) j (c * (![2 / 3, -1 / 3, -1 / 3] : Fin 3 → K) i) := by
  have hSum : LaurentTermAt (∑ i, E i) j c := by
    rw [Fin.sum_univ_three]
    simpa only [add_zero] using (hE₀.add (hE₁.earlier hj)).add (hE₂.earlier hj)
  have hThree : LaurentTermAt (3 : K⸨X⸩) 0 (3 : K) := by
    simpa only [← HahnSeries.C_apply, map_ofNat] using LaurentTermAt.const (3 : K)
  have hMean : LaurentTermAt ((∑ i, E i) / 3) j (c / 3) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    simpa only [neg_zero, add_zero] using hSum.mul (hThree.inv (by norm_num))
  refine ⟨by simpa only [neg_div] using hMean.neg, fun i => ?_⟩
  fin_cases i
  · have h := hE₀.sub hMean
    change LaurentTermAt (E 0 - (∑ a, E a) / 3) j (c * (2 / 3))
    convert h using 1
    ring
  · have h := (hE₁.earlier hj).sub hMean
    change LaurentTermAt (E 1 - (∑ a, E a) / 3) j (c * (-1 / 3))
    convert h using 1
    ring
  · have h := (hE₂.earlier hj).sub hMean
    change LaurentTermAt (E 2 - (∑ a, E a) / 3) j (c * (-1 / 3))
    convert h using 1
    ring

end

end SaariVerification
