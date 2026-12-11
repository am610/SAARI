import SaariVerification.SharedRadicandPole

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 5900000 in
/-- In the varying affine four-pole shape, the exterior inverse-length
sum has a pole at the coefficient place where the large edge specializes
to the negative of the constant exterior factor. -/
theorem infinity_adjacent_exterior_reciprocals_not_regular
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (h l x y c : A) (hc : IsUnit c) (hl : IsUnit l)
    (hX : 3 * x - h = c) (hY : (3 * y - l) * c = 4 * h * l)
    (hh : IsLocalRing.residue A h = -IsLocalRing.residue A c)
    (r : Fin 4 → A) (hr : ∀ i, r i ≠ 0)
    (hSq : ∀ i, r i ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → A) i) :
    (∑ i, (f (r i))⁻¹) ∉ f.range := by
  intro hRegular
  let ρ := IsLocalRing.residue A
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hcρ : ρ c ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hc
  have hlρ : ρ l ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hl
  have hhρ : ρ h = -ρ c := hh
  have hhNe : ρ h ≠ 0 := by rw [hhρ]; exact neg_ne_zero.mpr hcρ
  have hxρ : ρ x = 0 := by
    have he := congrArg ρ hX
    simp only [map_sub, map_mul, map_ofNat, hhρ] at he
    have hMul : (3 : K) * ρ x = 0 := by linear_combination he
    exact (mul_eq_zero.mp hMul).resolve_left (by norm_num)
  have hyρ : ρ y = -ρ l := by
    have he := congrArg ρ hY
    simp only [map_sub, map_mul, map_ofNat, hhρ] at he
    have hMul : (3 * ρ c) * (ρ y + ρ l) = 0 := by linear_combination he
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hMul).resolve_left (mul_ne_zero (by norm_num) hcρ))
  have hUnit₀ : IsUnit (r 0) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro hZero
    have h0 : r 0 ^ 2 = -(h * l) := hSq 0
    have he := congrArg ρ h0
    simp only [map_pow, map_neg, map_mul, show ρ (r 0) = 0 from hZero, zero_pow (by decide : 2 ≠ 0)] at he
    exact (neg_ne_zero.mpr (mul_ne_zero hhNe hlρ)) he.symm
  have hUnit₂ : IsUnit (r 2) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro hZero
    have h2 : r 2 ^ 2 = (x - h) * y := hSq 2
    have he := congrArg ρ h2
    simp only [map_pow, map_sub, map_mul, show ρ (r 2) = 0 from hZero,
      zero_pow (by decide : 2 ≠ 0), hxρ, zero_sub, hyρ] at he
    exact (mul_ne_zero (neg_ne_zero.mpr hhNe) (neg_ne_zero.mpr hlρ)) he.symm
  have hInv (a : Fin 4) (ha : IsUnit (r a)) : (f (r a))⁻¹ ∈ f.range :=
    ⟨↑ha.unit⁻¹, by rw [map_units_inv, ha.unit_spec]⟩
  have hSum : (∑ i, (f (r i))⁻¹) =
      ((f (r 1))⁻¹ + (f (r 3))⁻¹) + ((f (r 0))⁻¹ + (f (r 2))⁻¹) := by
    rw [Fin.sum_univ_four]
    ring
  have hPair : (f (r 1))⁻¹ + (f (r 3))⁻¹ ∈ f.range := by
    have he := f.range.sub_mem hRegular (f.range.add_mem (hInv 0 hUnit₀) (hInv 2 hUnit₂))
    rwa [hSum, add_sub_cancel_right] at he
  have hMax : x ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.residue_eq_zero_iff _).mp hxρ
  have hLead := shared_radicand_residue_eq_of_regular_reciprocals f hf hz (r 1) (r 3) x y (y - l)
    (hr 1) (hr 3) hMax (hSq 1) (hSq 3) hPair
  change ρ y = ρ (y - l) at hLead
  rw [map_sub] at hLead
  exact hlρ (by linear_combination hLead)

end SaariVerification
