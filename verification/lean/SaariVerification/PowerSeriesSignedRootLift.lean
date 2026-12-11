import SaariVerification.PowerSeriesLocalCoefficients
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
A unit signed length in a finite Newtonian jet extends to an exact
signed square root of any chosen formal lift of its squared length.
-/
namespace SaariVerification

open scoped BigOperators PowerSeries
open PowerSeries

private noncomputable def signedSeriesRootCoeff {K : Type*} [Field K]
    (g : K⟦X⟧) (β : K) : ℕ → K
  | 0 => β
  | n + 1 =>
    (coeff K (n + 1) g -
      ∑ i ∈ (Finset.range n).attach,
        have _hi : i.val < n := Finset.mem_range.mp i.property
        signedSeriesRootCoeff g β (i.val + 1) * signedSeriesRootCoeff g β (n - i.val)) / (2 * β)
termination_by n => n
decreasing_by all_goals omega

set_option maxHeartbeats 1600000 in
/-- A prescribed nonzero root of the constant coefficient determines
an exact formal square root with that sign. -/
theorem exists_signed_power_series_square_root {K : Type*} [Field K] [CharZero K]
    (g : K⟦X⟧) (β : K) (hβ : β ≠ 0) (hSq : β ^ 2 = constantCoeff K g) :
    ∃ b : K⟦X⟧, constantCoeff K b = β ∧ b ^ 2 = g := by
  let b : K⟦X⟧ := mk (signedSeriesRootCoeff g β)
  have h0 : coeff K 0 b = β := by
    rw [show b = mk (signedSeriesRootCoeff g β) from rfl, coeff_mk, signedSeriesRootCoeff]
  refine ⟨b, (coeff_zero_eq_constantCoeff_apply _).symm.trans h0, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, h0, hSq,
      coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [powerSeries_coeff_square_split b n, h0]
    have hb : coeff K (n + 1) b = (coeff K (n + 1) g -
        ∑ i ∈ Finset.range n, coeff K (i + 1) b * coeff K (n - i) b) / (2 * β) := by
      simp only [b, coeff_mk]
      rw [signedSeriesRootCoeff.eq_2]
      exact congrArg (fun s => (coeff K (n + 1) g - s) / (2 * β))
        (Finset.sum_attach (Finset.range n)
          (fun i => signedSeriesRootCoeff g β (i + 1) * signedSeriesRootCoeff g β (n - i)))
    rw [hb, ← mul_div_assoc, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hβ), sub_add_cancel]

set_option maxHeartbeats 1300000 in
/-- If the squared value already comes from a unit signed length in a
finite jet, the formal root with its residue sign maps to that length. -/
theorem signed_power_series_square_root_over_jet {k K Q : Type*}
    [CommRing k] [Field K] [CharZero K] [Algebra k K] [CommRing Q] [Algebra k Q]
    (π : Q →ₐ[k] K) (φ : K⟦X⟧ →ₐ[k] Q) (hSurj : Function.Surjective φ)
    (hπ : ∀ g, π (φ g) = constantCoeff K g)
    (g : K⟦X⟧) (u : Qˣ) (hSq : (u : Q) ^ 2 = φ g) :
    ∃ b : K⟦X⟧, φ b = (u : Q) ∧ constantCoeff K b = π (u : Q) ∧ b ^ 2 = g := by
  let β := π (u : Q)
  have hβ : β ≠ 0 := (u.map π.toMonoidHom).ne_zero
  have hβSq : β ^ 2 = constantCoeff K g := by
    rw [← hπ, ← hSq, map_pow]
  obtain ⟨b, hb, hBg⟩ := exists_signed_power_series_square_root g β hβ hβSq
  obtain ⟨c, hc⟩ := hSurj (u : Q)
  have hC : constantCoeff K c = β := (hπ c).symm.trans (congrArg π hc)
  have hUnit : IsUnit (b + c) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [map_add, hb, hC, ← two_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hβ)
  have hEq : (φ b - φ c) * φ (b + c) = 0 := by
    have he : φ b ^ 2 = φ c ^ 2 := by rw [← map_pow, hBg, hc, hSq]
    rw [map_add]
    linear_combination he
  have hDiff : φ b - φ c = 0 := (hUnit.map φ.toRingHom).mul_right_cancel (hEq.trans (zero_mul _).symm)
  exact ⟨b, (sub_eq_zero.mp hDiff).trans hc, hb, hBg⟩

end SaariVerification
