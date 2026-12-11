import SaariVerification.LaurentCoefficientMap
import SaariVerification.TransversePhysicalTimeParameter

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 6900000 in
/-- Reexpansion in physical time preserves the coefficient field, the
constant coefficient of every regular series, and the order of the parameter. -/
theorem exists_transverse_physical_time_reexpansion {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation k K K)
    let E := scaledLaurentEuler
      (t ^ (-(N : ℤ)) * algebraMap K L (PowerSeries.constantCoeff K (c : A)))
      (0 : Derivation k K K)
    ∃ (P : A →ₐ[K] A) (g : L →ₐ[K] L),
      (∃ u : Aˣ, P PowerSeries.X = PowerSeries.X * (u : A)) ∧
      (∀ a, PowerSeries.constantCoeff K (P a) = PowerSeries.constantCoeff K a) ∧
      (∀ (a : A), g (a : L) = (P a : L)) ∧
      ∀ x, g (D x) = E (g x) := by
  intro A L t D E
  let F := IsLocalRing.ResidueField A
  let s : F⸨X⸩ := HahnSeries.single 1 1
  let ρ := PowerSeries.constantCoeff K
  let e : F ≃+* K := PowerSeries.residueFieldOfPowerSeries
  have he (p : A) : e (IsLocalRing.residue A p) = ρ p := rfl
  let b : F →ₐ[K] K :=
    { e.toRingHom with
      commutes' := fun a => by
        change e (IsLocalRing.residue A (PowerSeries.C K a)) = a
        rw [he, PowerSeries.constantCoeff_C] }
  obtain ⟨z, P, g, hz, hzP, hConst, hLocal, hD⟩ :=
    exists_transverse_physical_time_parameter N hN c
  let P' := (PowerSeries.mapAlgHom b).comp P
  let f := laurentSeriesMapAlgHom b
  let g' := f.comp g
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible A hz PowerSeries.X_irreducible
  have hAssoc : P' PowerSeries.X = PowerSeries.X * (u.map P'.toMonoidHom : A) := by
    change z * (u : A) = PowerSeries.X at hu
    have hzP' : P' z = PowerSeries.X := by
      change PowerSeries.map b.toRingHom (P z) = PowerSeries.X
      rw [hzP, PowerSeries.map_X]
    calc
      P' PowerSeries.X = P' (z * (u : A)) := congrArg P' hu.symm
      _ = _ := by rw [map_mul, hzP']; rfl
  have hρ (a : A) : ρ (P' a) = ρ a := by
    change ρ (PowerSeries.map b.toRingHom (P a)) = ρ a
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hConst]
    exact he a
  have hReg (a : A) : g' (a : L) = (P' a : L) := by
    change f (g (algebraMap A L a)) = _
    rw [hLocal]
    exact laurentSeriesMap_powerSeries b.toRingHom (P a)
  have hEuler (x : F⸨X⸩) :
      f (laurentEulerWithCoefficients (0 : Derivation K F F) x) =
        laurentEulerWithCoefficients (0 : Derivation k K K) (f x) := by
    apply HahnSeries.ext
    funext j
    change (laurentSeriesMap b.toRingHom
      (laurentEulerWithCoefficients (0 : Derivation K F F) x)).coeff j =
        (laurentEulerWithCoefficients (0 : Derivation k K K)
          (laurentSeriesMap b.toRingHom x)).coeff j
    simp only [laurentSeriesMap_coeff, laurentEulerWithCoefficients_coeff, Derivation.zero_apply,
      add_zero, zero_add, map_mul, map_intCast]
  have hs : f s = t := by
    change laurentSeriesMap b.toRingHom (HahnSeries.single 1 1) = HahnSeries.single 1 1
    rw [laurentSeriesMap_single, map_one]
  have hSource (x : L) :
      D x = scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L))
        (0 : Derivation K K K) x := by
    rw [scaledLaurentEuler_apply, scaledLaurentEuler_apply]
    congr 1
  refine ⟨P', g', ⟨u.map P'.toMonoidHom, hAssoc⟩, hρ, hReg, fun x => ?_⟩
  change f (g (D x)) = E (f (g x))
  rw [hSource, hD, map_mul, map_mul, map_zpow₀, hs, f.commutes, hEuler,
    scaledLaurentEuler_apply]

end

end SaariVerification
