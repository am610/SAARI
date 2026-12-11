import SaariVerification.LaurentParameterRescale

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

/-- Ground-field constants in Laurent series agree with Hahn constants. -/
theorem laurent_algebraMap_eq_hahn_constant {k K : Type*}
    [Field k] [Field K] [Algebra k K] (u : k) :
    algebraMap k K⸨X⸩ u = (HahnSeries.C (algebraMap k K u) : K⸨X⸩) := by
  change HahnSeries.ofPowerSeries ℤ K (algebraMap k K⟦X⟧ u) = _
  rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 7500000 in
/-- Euler differentiation with zero coefficient derivation has the
same action after taking the coefficient field as the ground field. -/
theorem laurentEuler_zero_change_ground {k K : Type*}
    [Field k] [Field K] [Algebra k K] (x : K⸨X⸩) :
    laurentEulerWithCoefficients (0 : Derivation k K K) x =
      laurentEulerWithCoefficients (0 : Derivation K K K) x := by
  ext j
  rw [laurentEulerWithCoefficients_coeff, laurentEulerWithCoefficients_coeff,
    Derivation.zero_apply, Derivation.zero_apply]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 8500000 in
/-- Change the parameter and time scale together, keeping the
coefficient field constant for the new physical derivative. -/
theorem laurent_similarity_time_rescale {k K : Type*}
    [Field k] [Field K] [Algebra k K] (N : ℤ) (a timeScale : K) (c : Kˣ) (x : K⸨X⸩) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let B : K →+* L := HahnSeries.C
    let φ := laurentParameterRescale c
    let D := scaledLaurentEuler (t ^ (-N) * B a) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-N) * B (timeScale * (a * (c : K) ^ (-N)))) (0 : Derivation K K K)
    E (φ x) = B timeScale * φ (D x) := by
  intro L t B φ D E
  have h : φ (D x) = scaledLaurentEuler (t ^ (-N) * B (a * (c : K) ^ (-N)))
      (0 : Derivation k K K) (φ x) := laurentParameterRescale_monomial_time_derivation (k := k) c N a x
  rw [h]
  change (t ^ (-N) * B (timeScale * (a * (c : K) ^ (-N)))) *
      laurentEulerWithCoefficients (0 : Derivation K K K) (φ x) =
    B timeScale * ((t ^ (-N) * B (a * (c : K) ^ (-N))) * laurentEulerWithCoefficients (0 : Derivation k K K) (φ x))
  rw [laurentEuler_zero_change_ground (k := k), map_mul B]
  ring

end

end SaariVerification
