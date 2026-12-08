import SaariVerification.FiniteBinaryBoundary

/-!
Two signed reciprocal terms which vanish over a common radicand
factor cannot cancel unless the complementary factors have equal residues.
-/
namespace SaariVerification

open scoped BigOperators

/-- The only reciprocal term of a regular finite sum whose
    coefficient could vanish at a place also has a unit coefficient. -/
theorem isUnit_of_regular_reciprocal_sum_of_others_units {A F E : Type*}
    [CommRing A] [Field F] [Fintype E] [DecidableEq E]
    (f : A →+* F) (hf : Function.Injective f) (r : E → A)
    (e₀ : E) (hr : r e₀ ≠ 0) (hOthers : ∀ e, e ≠ e₀ → IsUnit (r e))
    (hRegular : (∑ e, (f (r e))⁻¹) ∈ f.range) : IsUnit (r e₀) := by
  have hRest : (∑ e ∈ Finset.univ.erase e₀, (f (r e))⁻¹) ∈ f.range := by
    apply f.range.sum_mem
    intro e he
    let u := (hOthers e (Finset.mem_erase.mp he).1).unit
    have hu : (u : A) = r e := (hOthers e (Finset.mem_erase.mp he).1).unit_spec
    exact ⟨(↑u⁻¹ : A), by rw [map_units_inv f u, hu]⟩
  have hSingle := f.range.sub_mem hRegular hRest
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ e₀), add_sub_cancel_left] at hSingle
  obtain ⟨a, ha⟩ := hSingle
  have hOne : r e₀ * a = 1 := by
    apply hf
    change f a = (f (r e₀))⁻¹ at ha
    rw [map_mul, map_one, ha, mul_inv_cancel₀ ((map_ne_zero_iff f hf).mpr hr)]
  exact ⟨⟨r e₀, a, hOne, (mul_comm _ _).trans hOne⟩, rfl⟩

/-- A shared factor of two nonzero squares forces equality of the
    complementary factor residues if the signed reciprocal sum is regular. -/
theorem shared_radicand_residue_eq_of_regular_reciprocals {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (r t x a b : A) (hr : r ≠ 0) (ht : t ≠ 0)
    (hMax : x ∈ IsLocalRing.maximalIdeal A) (hR : r ^ 2 = x * a) (hT : t ^ 2 = x * b)
    (hRegular : (f r)⁻¹ + (f t)⁻¹ ∈ f.range) :
    IsLocalRing.residue A a = IsLocalRing.residue A b := by
  let ρ := IsLocalRing.residue A
  have hZero : ρ r = 0 := by
    have hx : ρ x = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hMax
    have hrSq := congrArg ρ hR
    rw [map_pow, map_mul, hx, zero_mul] at hrSq
    exact (pow_eq_zero_iff (n := 2) (by decide)).mp hrSq
  have hrMax : r ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.residue_eq_zero_iff _).mp hZero
  obtain ⟨n, u, v, _, hu, hv, hOpp⟩ :=
    binary_boundary_common_order f hf hz hr ht hrMax hRegular
  have hEq : r ^ 2 * b = t ^ 2 * a := by rw [hR, hT, mul_assoc, mul_comm a b, ← mul_assoc]
  rw [hu, hv, mul_pow, mul_pow, mul_assoc, mul_assoc] at hEq
  have hUnitEq : (u : A) ^ 2 * b = (v : A) ^ 2 * a :=
    mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hz.ne_zero)) hEq
  have hRes := congrArg ρ hUnitEq
  simp only [map_mul, map_pow] at hRes
  change ρ (v : A) = -ρ (u : A) at hOpp
  rw [hOpp, neg_sq] at hRes
  have hNonzero : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  exact (mul_left_cancel₀ (pow_ne_zero _ hNonzero) hRes).symm

end SaariVerification
