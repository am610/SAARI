import SaariVerification.TransverseTaylorSeries
import SaariVerification.LocalRotationApproximation
import SaariVerification.ScaledLogLaurentDerivation

/-!
The Taylor map extends to the local fraction field. Its derivation
formula works with a residue field of any transcendence degree.
-/

namespace SaariVerification

open scoped PowerSeries LaurentSeries

noncomputable section

/-- The ordinary Laurent Euler derivative of a power series is its
power-series derivative multiplied by the uniformizer. -/
theorem laurentEuler_of_powerSeries {k K : Type*}
    [Field k] [Field K] [Algebra k K] (F : K⟦X⟧) :
    laurentEulerWithCoefficients (0 : Derivation k K K) (F : K⸨X⸩) =
      HahnSeries.single 1 1 * (PowerSeries.derivative K F : K⸨X⸩) := by
  apply HahnSeries.ext
  funext i
  have hShift (g : K⸨X⸩) : (HahnSeries.single 1 1 * g).coeff i = g.coeff (i - 1) := by
    calc
      _ = (HahnSeries.single 1 1 * g).coeff (i - 1 + 1) := by congr 1; omega
      _ = _ := by rw [HahnSeries.coeff_single_mul_add, one_mul]
  rw [laurentEulerWithCoefficients_coeff, Derivation.zero_apply, add_zero, hShift]
  cases i with
  | negSucc n =>
    rw [PowerSeries.coeff_coe, if_pos (Int.negSucc_lt_zero _), mul_zero,
      PowerSeries.coeff_coe, if_pos (by omega)]
  | ofNat n =>
    cases n with
    | zero =>
      rw [show Int.ofNat 0 = 0 from rfl, Int.cast_zero, zero_mul,
        PowerSeries.coeff_coe, if_pos (by omega)]
    | succ n =>
      change (((n + 1 : ℕ) : ℤ) : K) * (F : K⸨X⸩).coeff ((n + 1 : ℕ) : ℤ) =
        (PowerSeries.derivative K F : K⸨X⸩).coeff (((n + 1 : ℕ) : ℤ) - 1)
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
        LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_derivative, Int.cast_natCast, Nat.cast_succ, mul_comm]

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 7500000 in
/-- A regular transverse scaling gives a Laurent chart with
constant series coefficients, for arbitrary residue dimension. -/
theorem exists_transverse_taylor_laurent_chart {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (Dtime : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ)
    (hRegular : ∀ a : A, (algebraMap A F z) ^ m * Dtime (algebraMap A F a) ∈ (algebraMap A F).range)
    (u : Aˣ) (hTransverse : (algebraMap A F z) ^ m * Dtime (algebraMap A F z) = algebraMap A F (u : A)) :
    let K := IsLocalRing.ResidueField A
    let t : K⸨X⸩ := HahnSeries.single 1 1
    ∃ (P : A →ₐ[k] K⟦X⟧) (g : F →ₐ[k] K⸨X⸩),
      P z = PowerSeries.X ∧
      (∀ a, PowerSeries.constantCoeff K (P a) = IsLocalRing.residue A a) ∧
      (∀ a, g (algebraMap A F a) = (P a : K⸨X⸩)) ∧
      ∀ x, g (Dtime x) = (t ^ (-(m + 1)) * (P (u : A) : K⸨X⸩)) *
        laurentEulerWithCoefficients (0 : Derivation k K K) (g x) := by
  intro K t
  letI : CharZero K := Algebra.charZero_of_charZero k K
  letI : Module k K⸨X⸩ := Algebra.toModule
  let f : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  have hf : Function.Injective f := IsFractionRing.injective A F
  let δ := regularDerivationRestrict f hf (f z ^ m • Dtime) hRegular
  have hδ (a : A) : f (δ a) = f z ^ m * Dtime (f a) :=
    regularDerivationRestrict_apply f hf (f z ^ m • Dtime) hRegular a
  have hδz : δ z = (u : A) := hf ((hδ z).trans hTransverse)
  let d : Derivation k A A := (↑u⁻¹ : A) • δ
  have hdu (a : A) : (u : A) * d a = δ a := by
    change (u : A) * ((↑u⁻¹ : A) * δ a) = δ a
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hdz : d z = 1 := by
    change (↑u⁻¹ : A) * δ z = 1
    rw [hδz, Units.inv_mul]
  have hzM : z ∈ IsLocalRing.maximalIdeal A :=
    hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  let P := transverseTaylor d
  have hPz : P z = PowerSeries.X := transverseTaylor_parameter d hzR hdz
  have hPInj : Function.Injective P := by
    apply (injective_iff_map_eq_zero P.toRingHom).mpr
    intro a ha
    by_contra h
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h hz
    change P a = 0 at ha
    rw [hv, map_mul, map_pow, hPz] at ha
    exact (mul_ne_zero (v.map P.toMonoidHom).ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)) ha
  let inclusion : K⟦X⟧ →ₐ[k] K⸨X⸩ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ K
      commutes' := fun _ => rfl }
  let h := inclusion.comp P
  have hh : Function.Injective h := (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp hPInj
  let g : F →ₐ[k] K⸨X⸩ := IsFractionRing.liftAlgHom hh
  have hg (a : A) : g (f a) = (P a : K⸨X⸩) := IsFractionRing.lift_algebraMap (K := F) hh a
  have hgZ : g (f z) = t := by rw [hg, hPz, PowerSeries.coe_X]
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let factor := t ^ (-(m + 1)) * (P (u : A) : K⸨X⸩)
  let E := laurentEulerWithCoefficients (0 : Derivation k K K)
  let E' := scaledLaurentEuler factor (0 : Derivation k K K)
  have hMonomial : t ^ m * t ^ (-(m + 1)) * t = 1 := by
    calc
      _ = t ^ m * t ^ (-(m + 1)) * t ^ (1 : ℤ) := by rw [zpow_one]
      _ = t ^ (m + -(m + 1) + 1) := by rw [zpow_add₀ ht, zpow_add₀ ht]
      _ = _ := by rw [show m + -(m + 1) + 1 = 0 by omega, zpow_zero]
  have hTransport (a : A) : g (Dtime (f a)) = E' (g (f a)) := by
    apply mul_left_cancel₀ (zpow_ne_zero _ ht)
    have hS : t ^ m * g (Dtime (f a)) = (P (u : A) : K⸨X⸩) * (P (d a) : K⸨X⸩) := by
      have he := congrArg g ((hδ a).symm.trans (congrArg f (hdu a).symm))
      rw [map_mul, map_zpow₀, hgZ, hg, map_mul, PowerSeries.coe_mul] at he
      exact he
    rw [hS]
    change _ = t ^ m * (factor * E (g (f a)))
    have hDeriv : PowerSeries.derivative K (P a) = P (d a) := transverseTaylor_derivative d a
    rw [hg, laurentEuler_of_powerSeries, hDeriv]
    change _ = t ^ m * ((t ^ (-(m + 1)) * (P (u : A) : K⸨X⸩)) *
      (t * (P (d a) : K⸨X⸩)))
    calc
      _ = (t ^ m * t ^ (-(m + 1)) * t) * ((P (u : A) : K⸨X⸩) * (P (d a) : K⸨X⸩)) := by
        rw [hMonomial, one_mul]
      _ = _ := by ring
  refine ⟨P, g, hPz, transverseTaylor_constantCoeff d, hg, ?_⟩
  intro x
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (A := A) x
  change g (Dtime x) = E' (g x)
  change f a / f b = x at he
  rw [← he, Dtime.leibniz_div, map_div₀, E'.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_inv₀, map_pow, hTransport]

end

end SaariVerification
