import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

namespace SaariVerification

noncomputable section

open scoped PowerSeries

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 2100000 in
/-- Every power series with constant coefficient one has a unit root
of any positive integral degree over a characteristic-zero field. -/
theorem powerSeries_exists_unit_root_of_constantCoeff_one {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 0 < N) (x : K⟦X⟧) (hx : PowerSeries.constantCoeff K x = 1) :
    ∃ u : K⟦X⟧ˣ, (u : K⟦X⟧) ^ N = x := by
  let B := PowerSeries.binomialSeries K (R := K)
  have hB₀ : B 0 = 1 := by
    ext n
    rw [PowerSeries.binomialSeries_coeff, Ring.choose_zero_ite, PowerSeries.coeff_one]
    cases n <;> simp [smul_eq_mul]
  have hB₁ : B 1 = 1 + (PowerSeries.X : K⟦X⟧) := by
    ext n
    have he : Ring.choose (1 : K) n = (Nat.choose 1 n : K) := by
      simpa only [Nat.cast_one] using (Ring.choose_natCast (R := K) 1 n)
    rw [PowerSeries.binomialSeries_coeff, he, smul_eq_mul, mul_one, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases n with _ | _ | n <;> simp [Nat.choose_eq_zero_of_lt]
  let a := (N : K)⁻¹
  have hAdd (r s : K) : B (r + s) = B r * B s := PowerSeries.binomialSeries_add r s
  have hPower (m : ℕ) : B ((m : K) * a) = B a ^ m := by
    induction m with
    | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using hB₀
    | succ m hm =>
      have he : ((m + 1 : ℕ) : K) * a = (m : K) * a + a := by rw [Nat.cast_add, Nat.cast_one]; ring
      change B ((↑(m + 1) : K) * a) = _
      rw [he, hAdd, hm, pow_succ]
  have hBPow : B a ^ N = 1 + (PowerSeries.X : K⟦X⟧) := by
    have he := hPower N
    rw [show (N : K) * a = 1 from mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), hB₁] at he
    exact he.symm
  let τ : Unit → MvPowerSeries Unit K := fun _ => x - 1
  have hτ : MvPowerSeries.HasSubst τ := MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    intro u
    change PowerSeries.constantCoeff K (x - 1) = 0
    rw [map_sub, map_one, hx, sub_self])
  let Φ : K⟦X⟧ →ₐ[K] K⟦X⟧ := MvPowerSeries.substAlgHom hτ
  have hΦ : Φ (PowerSeries.X : K⟦X⟧) = x - 1 := MvPowerSeries.substAlgHom_X hτ ()
  let y := Φ (B a)
  have hy : y ^ N = x := by
    change Φ (B a) ^ N = x
    rw [← map_pow, hBPow, map_add, map_one, hΦ]
    ring
  have hxU : IsUnit x := PowerSeries.isUnit_iff_constantCoeff.mpr (hx.symm ▸ isUnit_one)
  have hyU : IsUnit y := (isUnit_pow_iff hN.ne').mp (hy.symm ▸ hxU)
  exact ⟨hyU.unit, hyU.unit_spec.symm ▸ hy⟩

end

end SaariVerification
