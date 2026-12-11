import SaariVerification.FiniteTransverseTriangleNormalizedShape

namespace SaariVerification

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 4400000 in
/-- Every noncubic proportional reciprocal profile becomes the golden
profile after a permutation of its edges and a common scaling. -/
theorem transverse_triangle_golden_profile_relabel {K : Type*} [Field K]
    (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) (hSum : ∑ i, z i = 0) :
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    q ^ 3 + 8 * s ^ 2 = 0 →
    ∃ (p : Equiv.Perm (Fin 3)) (φ : K), φ ^ 2 = φ + 1 ∧
      z (p 1) / z (p 0) = 1 - φ ∧ z (p 2) / z (p 0) = φ - 2 := by
  intro q s hGold
  let r := z 1 / z 0
  have hR : -(1 + r + r ^ 2) ^ 3 + 8 * (r * (1 + r)) ^ 2 = 0 :=
    (transverse_triangle_normalized_reciprocal_polynomial z (hz 0) hSum).1 hGold
  have hFactor : (r ^ 2 - r - 1) * (r ^ 2 + r - 1) * (r ^ 2 + 3 * r + 1) = 0 := by
    linear_combination -hR
  have hMake (p : Equiv.Perm (Fin 3)) (hp : (z (p 1) / z (p 0)) ^ 2 - z (p 1) / z (p 0) - 1 = 0) :
      ∃ φ : K, φ ^ 2 = φ + 1 ∧ z (p 1) / z (p 0) = 1 - φ ∧ z (p 2) / z (p 0) = φ - 2 := by
    let R := z (p 1) / z (p 0)
    let φ := 1 - R
    have hPerm : (∑ i, z (p i)) = 0 := (Equiv.sum_comp p z).trans hSum
    have hThird : z (p 2) / z (p 0) = -1 - R := by
      rw [Fin.sum_univ_three] at hPerm
      have hZ : z (p 2) = -z (p 0) - z (p 1) := by linear_combination hPerm
      rw [hZ, sub_div, neg_div, div_self (hz _)]
    have hp' : R ^ 2 - R - 1 = 0 := hp
    refine ⟨φ, ?_, ?_, ?_⟩
    · dsimp only [φ]; linear_combination hp'
    · dsimp only [φ]; change R = 1 - (1 - R); ring
    · dsimp only [φ]; rw [hThird]; ring
  rcases mul_eq_zero.mp hFactor with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨Equiv.refl _, hMake (Equiv.refl _) h⟩
    · let p := Equiv.swap (0 : Fin 3) 1
      have hp : z (p 1) / z (p 0) = r⁻¹ := by
        rw [show p 1 = 0 from by decide, show p 0 = 1 from by decide]
        exact (inv_div _ _).symm
      refine ⟨p, hMake p ?_⟩
      rw [hp]
      have hr : r ≠ 0 := div_ne_zero (hz 1) (hz 0)
      have hs : r ^ 2 * r⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hr, one_pow]
      have he : r ^ 2 * r⁻¹ = r := by
        rw [pow_two, mul_assoc, mul_inv_cancel₀ hr, mul_one]
      have hZero : r ^ 2 * (r⁻¹ ^ 2 - r⁻¹ - 1) = 0 := by
        rw [mul_sub, mul_sub, hs, he, mul_one]
        linear_combination -h
      exact (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hr)
  · let p := Equiv.swap (1 : Fin 3) 2
    have hp : z (p 1) / z (p 0) = -1 - r := by
      rw [show p 1 = 2 from by decide, show p 0 = 0 from by decide]
      rw [Fin.sum_univ_three] at hSum
      have hZ : z 2 = -z 0 - z 1 := by linear_combination hSum
      rw [hZ, sub_div, neg_div, div_self (hz 0)]
    refine ⟨p, hMake p ?_⟩
    rw [hp]
    linear_combination h

end

end SaariVerification
