import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

namespace SaariVerification

set_option maxHeartbeats 6100000 in
/-- A true-triple similarity and uniformizer rescaling can make
the inertia, first inner signed length and first circular difference
take their normalized values. The time multiplier's square is then
forced by the leading acceleration. -/
theorem exists_true_triple_similarity_scales {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    (I a β δ : K) (hI : I ≠ 0) (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hLeading : a ^ 2 * β ^ 3 = 3 / 2) :
    ∃ h c p : Kˣ,
      ((h : K) ^ 2) ^ 2 * I = 3 / 4 ∧
      (h : K) ^ 2 * (c : K) ^ 2 * β = 1 ∧
      (p : K) * (c : K) ^ 2 * δ = 1 ∧
      (((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(3 : ℤ)))) ^ 2 = 3 / 2 := by
  obtain ⟨h, hh⟩ := IsAlgClosed.exists_pow_nat_eq ((3 / 4 : K) / I) (n := 4) (by decide)
  have hh₀ : h ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (4 : ℕ) ≠ 0)] at hh
    exact div_ne_zero (by norm_num) hI hh.symm
  let c₂ := (h ^ 2 * β)⁻¹
  have hc₂ : c₂ ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hh₀) hβ)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq c₂ (n := 2) (by decide)
  have hc₀ : c ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
    exact hc₂ hc.symm
  let p := (c ^ 2 * δ)⁻¹
  have hp : p ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hc₀) hδ)
  refine ⟨Units.mk0 h hh₀, Units.mk0 c hc₀, Units.mk0 p hp, ?_, ?_, ?_, ?_⟩
  · change (h ^ 2) ^ 2 * I = _
    rw [← pow_mul, show (2 * 2 : ℕ) = 4 by decide, hh, div_mul_cancel₀ _ hI]
  · change h ^ 2 * c ^ 2 * β = 1
    rw [hc]
    change h ^ 2 * (h ^ 2 * β)⁻¹ * β = 1
    rw [mul_comm (h ^ 2), mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hh₀) hβ)]
  · change (c ^ 2 * δ)⁻¹ * c ^ 2 * δ = 1
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc₀) hδ)]
  · change ((h ^ 3)⁻¹ * (a * c ^ (-(3 : ℤ)))) ^ 2 = _
    rw [zpow_neg]
    rw [show c ^ (3 : ℤ) = c ^ (3 : ℕ) from zpow_natCast c (3 : ℕ)]
    have hRep : β = (h ^ 2 * c ^ 2)⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hh₀) (pow_ne_zero 2 hc₀))).2
      calc
        _ = (h ^ 2 * β) * c ^ 2 := by ring
        _ = _ := hc ▸ mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 hh₀) hβ)
    calc
      _ = a ^ 2 * ((h ^ 2 * c ^ 2)⁻¹) ^ 3 := by
        rw [mul_inv_rev]
        simp only [mul_pow, ← inv_pow, ← pow_mul]
        ring
      _ = _ := by rw [← hRep, hLeading]

end SaariVerification
