import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
Finite coefficient regularity for products, signed length squares, and
reciprocals of unit signed lengths.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

/-- All coefficients through degree `N` lie in the indicated local ring image. -/
def RegularPowerSeriesCoefficients {A F : Type*} [CommRing A] [Field F]
    (f : A →+* F) (φ : F⟦X⟧) (N : ℕ) : Prop :=
  ∀ n, n ≤ N → coeff F n φ ∈ f.range

namespace RegularPowerSeriesCoefficients

variable {A F : Type*} [CommRing A] [Field F]
  {f : A →+* F} {φ ψ : F⟦X⟧} {N : ℕ}

theorem sub (hφ : RegularPowerSeriesCoefficients f φ N) (hψ : RegularPowerSeriesCoefficients f ψ N) :
    RegularPowerSeriesCoefficients f (φ - ψ) N := by
  intro n hn
  rw [map_sub]
  exact f.range.sub_mem (hφ n hn) (hψ n hn)

theorem mul (hφ : RegularPowerSeriesCoefficients f φ N) (hψ : RegularPowerSeriesCoefficients f ψ N) :
    RegularPowerSeriesCoefficients f (φ * ψ) N := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply f.range.sum_mem
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  exact f.range.mul_mem (hφ _ (by omega)) (hψ _ (by omega))

end RegularPowerSeriesCoefficients

private theorem powerSeries_coeff_mul_split {F : Type*} [Field F] (a b : F⟦X⟧) (n : ℕ) :
    coeff F n (a * b) = coeff F 0 a * coeff F n b +
      ∑ i ∈ Finset.range n, coeff F (i + 1) a * coeff F (n - (i + 1)) b := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  ac_rfl

/-- Split the next product coefficient into the two endpoint terms and
    the convolution of coefficients of lower degree. -/
theorem powerSeries_coeff_product_endpoints {F : Type*} [Field F] (a b : F⟦X⟧) (n : ℕ) :
    coeff F (n + 1) (a * b) = coeff F 0 a * coeff F (n + 1) b +
      coeff F (n + 1) a * coeff F 0 b +
      ∑ i ∈ Finset.range n, coeff F (i + 1) a * coeff F (n - i) b := by
  rw [powerSeries_coeff_mul_split a b (n + 1), Finset.sum_range_succ]
  simp only [Nat.add_sub_add_right, Nat.sub_self]
  ac_rfl

/-- In a signed square, the two terms containing the highest coefficient
    combine into twice the constant coefficient times that coefficient. -/
theorem powerSeries_coeff_square_split {F : Type*} [Field F] (a : F⟦X⟧) (n : ℕ) :
    coeff F (n + 1) (a ^ 2) = (2 * coeff F 0 a) * coeff F (n + 1) a +
      ∑ i ∈ Finset.range n, coeff F (i + 1) a * coeff F (n - i) a := by
  rw [pow_two, powerSeries_coeff_product_endpoints]
  ring

set_option maxHeartbeats 1500000 in
/-- Regular coefficients of the square and a unit constant coefficient
    force regular coefficients of the signed length through the same degree. -/
theorem powerSeries_signed_square_root_coefficients_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (hTwo : IsUnit (2 : A))
    (r : F⟦X⟧) (u : Aˣ) (hUnit : coeff F 0 r = f (u : A)) (N : ℕ)
    (hSquare : RegularPowerSeriesCoefficients f (r ^ 2) N) : RegularPowerSeriesCoefficients f r N := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => exact ⟨(u : A), hUnit.symm⟩
    | succ n =>
      let T := ∑ i ∈ Finset.range n, coeff F (i + 1) r * coeff F (n - i) r
      have hT : T ∈ f.range := by
        apply f.range.sum_mem
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact f.range.mul_mem (ih (i + 1) (by omega) (by omega)) (ih (n - i) (by omega) (by omega))
      have hEq : coeff F (n + 1) (r ^ 2) = (2 * coeff F 0 r) * coeff F (n + 1) r + T :=
        powerSeries_coeff_square_split r n
      let w := hTwo.unit * u
      have hw : f (w : A) = 2 * coeff F 0 r := by
        rw [Units.val_mul, hTwo.unit_spec, map_mul, map_ofNat, hUnit]
      have hMain : f (w : A) * coeff F (n + 1) r = coeff F (n + 1) (r ^ 2) - T := by
        rw [hw, hEq, add_sub_cancel_right]
      have hw₀ : f (w : A) ≠ 0 := (w.map f.toMonoidHom).ne_zero
      have hFactor : f (↑w⁻¹ : A) * (f (w : A) * coeff F (n + 1) r) = coeff F (n + 1) r := by
        rw [map_units_inv, ← mul_assoc, inv_mul_cancel₀ hw₀, one_mul]
      rw [← hFactor, hMain]
      exact f.range.mul_mem ⟨(↑w⁻¹ : A), rfl⟩ (f.range.sub_mem (hSquare _ hn) hT)

set_option maxHeartbeats 1500000 in
/-- Reciprocal coefficients through a finite degree are regular if the
    signed length has regular coefficients and a unit constant coefficient. -/
theorem powerSeries_reciprocal_coefficients_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (r : F⟦X⟧) (u : Aˣ)
    (hUnit : coeff F 0 r = f (u : A)) (N : ℕ) (hR : RegularPowerSeriesCoefficients f r N) :
    RegularPowerSeriesCoefficients f r⁻¹ N := by
  have huF : f (u : A) ≠ 0 := (u.map f.toMonoidHom).ne_zero
  have hConst : constantCoeff F r = f (u : A) := by
    simpa only [coeff_zero_eq_constantCoeff] using hUnit
  have hProduct := PowerSeries.mul_inv_cancel r (by rw [hConst]; exact huF)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n = 0
    · refine ⟨(↑u⁻¹ : A), ?_⟩
      rw [hz, coeff_zero_eq_constantCoeff, constantCoeff_inv, hConst, map_units_inv]
    · let T := ∑ i ∈ Finset.range n, coeff F (i + 1) r * coeff F (n - (i + 1)) r⁻¹
      have hT : T ∈ f.range := by
        apply f.range.sum_mem
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact f.range.mul_mem (hR (i + 1) (by omega)) (ih (n - (i + 1)) (by omega) (by omega))
      have hEq : f (u : A) * coeff F n r⁻¹ + T = 0 := by
        have he := congrArg (coeff F n) hProduct
        rw [powerSeries_coeff_mul_split, hUnit, coeff_one, if_neg hz] at he
        exact he
      have hFactor : f (↑u⁻¹ : A) * (f (u : A) * coeff F n r⁻¹) = coeff F n r⁻¹ := by
        rw [map_units_inv, ← mul_assoc, inv_mul_cancel₀ huF, one_mul]
      rw [← hFactor, eq_neg_of_add_eq_zero_left hEq]
      exact f.range.mul_mem ⟨(↑u⁻¹ : A), rfl⟩ (f.range.neg_mem hT)

end SaariVerification
