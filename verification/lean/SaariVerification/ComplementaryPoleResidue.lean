import SaariVerification.DVRUniformizerOrder

namespace SaariVerification

set_option maxHeartbeats 3400000 in
/-- At a pole of one length in a pair with constant partial potential,
the complementary length is a unit. Its first correction is determined
by the principal coefficient of the polar length. -/
theorem complementary_length_of_pole {k A F : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) {z : A} (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (n : ℕ) (hn : 0 < n) (u : Aˣ) (x y : F) (C : k) (hC : C ≠ 0)
    (hx : x = f z ^ (-(n : ℤ)) * f (u : A)) (hSum : x⁻¹ + y⁻¹ = algebraMap k F C) :
    let ρ := IsLocalRing.residue A
    let c := algebraMap k A C⁻¹
    ∃ v : Aˣ, f (v : A) = y ∧ ρ (v : A) = ρ c ∧
      (v : A) - c = z ^ n * ((↑u⁻¹ : A) * (v : A) * c) := by
  intro ρ c
  let a := algebraMap k A C
  let r := a - z ^ n * (↑u⁻¹ : A)
  have hRec : x⁻¹ = f z ^ n * f (↑u⁻¹ : A) := by
    rw [hx, zpow_neg, zpow_natCast, map_units_inv, mul_inv, inv_inv]
  have he : f r = y⁻¹ := by
    simp only [r, a, map_sub, map_mul, map_pow, f.commutes, ← hRec]
    linear_combination -hSum
  have hR : ρ r = algebraMap k (IsLocalRing.ResidueField A) C := by
    change ρ (a - z ^ n * (↑u⁻¹ : A)) = _
    rw [map_sub, map_mul, map_pow, (IsLocalRing.residue_eq_zero_iff _).mpr hzM, zero_pow hn.ne', zero_mul, sub_zero]
    rfl
  have hUnit : IsUnit r := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [hR]
    exact (map_ne_zero_iff _ (algebraMap k (IsLocalRing.ResidueField A)).injective).mpr hC)
  let v := hUnit.unit⁻¹
  have hv : f (v : A) = y := by
    rw [show (v : A) = (↑hUnit.unit⁻¹ : A) from rfl, map_units_inv, IsUnit.unit_spec, he, inv_inv]
  have hV : r * (v : A) = 1 := by
    rw [← IsUnit.unit_spec hUnit]
    exact Units.mul_inv _
  have hAc : a * c = 1 := by
    change algebraMap k A C * algebraMap k A C⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hC, map_one]
  refine ⟨v, hv, ?_, ?_⟩
  · rw [show (v : A) = (↑hUnit.unit⁻¹ : A) from rfl, map_units_inv, IsUnit.unit_spec, hR, ← map_inv₀]
    rfl
  · dsimp only [r] at hV
    linear_combination c * hV - (v : A) * hAc

end SaariVerification
