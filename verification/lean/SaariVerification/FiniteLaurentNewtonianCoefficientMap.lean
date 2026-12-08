import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.LaurentCoefficientMap

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4300 in
set_option maxHeartbeats 11100000 in
/-- An embedding of the coefficient fields transports an exact
monomial-time Newtonian system and all its finite chart residues. -/
theorem exists_coefficient_map {k K M : Type*} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] (φ : K →ₐ[k] M) (N : ℤ) (a : K) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let t' : M⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t' ^ (-N) * HahnSeries.C (φ a)) (0 : Derivation k M M)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      ∃ T : FiniteLaurentNewtonianSystem k M E I J U,
        (∀ i, T.x i = PowerSeries.map φ.toRingHom (S.x i) ∧ T.y i = PowerSeries.map φ.toRingHom (S.y i)) ∧
        ∀ i j, T.length i j = PowerSeries.map φ.toRingHom (S.length i j) := by
  intro t t' D E S
  let A := K⟦X⟧
  let B := M⟦X⟧
  let f := HahnSeries.ofPowerSeries ℤ K
  let g := HahnSeries.ofPowerSeries ℤ M
  let ψ := laurentSeriesMapAlgHom φ
  let ρ := PowerSeries.map φ.toRingHom
  let x := ρ ∘ S.x
  let y := ρ ∘ S.y
  let R (i j : Fin 4) := ρ (S.length i j)
  have hCompat (v : A) : ψ (f v) = g (ρ v) := laurentSeriesMap_powerSeries φ.toRingHom v
  have hInj : Function.Injective ρ := by
    intro p q hp
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    apply laurentSeriesMap_injective φ.toRingHom φ.injective
    change ψ (f p) = ψ (f q)
    rw [hCompat, hCompat, hp]
  have ht : ψ t = t' := by
    change laurentSeriesMap φ.toRingHom (HahnSeries.single 1 1) = t'
    rw [laurentSeriesMap_single, φ.toRingHom.map_one]
  have hc (u : K) : ψ (HahnSeries.C u) = HahnSeries.C (φ u) := by
    change laurentSeriesMap φ.toRingHom (HahnSeries.C u) = _
    simp only [HahnSeries.C_apply, laurentSeriesMap_single]
    rfl
  have hLinear (v : K⸨X⸩) : ψ (D v) = E (ψ v) := by
    have hEuler : laurentEulerWithCoefficients (0 : Derivation k M M) (ψ v) =
        ψ (laurentEulerWithCoefficients (0 : Derivation k K K) v) :=
      laurentSeriesMap_euler_compatible φ.toRingHom (0 : Derivation k K K)
        (0 : Derivation k M M) (fun _ => by simp only [Derivation.zero_apply, map_zero]) v
    change ψ (scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K) v) =
      scaledLaurentEuler (t' ^ (-N) * HahnSeries.C (φ a)) (0 : Derivation k M M) (ψ v)
    simp only [scaledLaurentEuler_apply, map_mul ψ, map_zpow₀ ψ, ht, hc, hEuler]
  have hPositions (q : Fin 4 → A)
      (hQ : ∀ i, D (D (f (q i))) = ∑ j, (f (q j) - f (q i)) * (f (S.length i j))⁻¹ ^ 3) (i : Fin 4) :
      E (E (g (ρ (q i)))) = ∑ j, (g (ρ (q j)) - g (ρ (q i))) * (g (R i j))⁻¹ ^ 3 := by
    have h := congrArg ψ (hQ i)
    change ψ (D (D (f (q i)))) = ψ (∑ j, (f (q j) - f (q i)) * (f (S.length i j))⁻¹ ^ 3) at h
    simpa only [hLinear, map_sum ψ, map_mul ψ, map_sub ψ, map_inv₀ ψ, map_pow ψ, hCompat, R] using h
  have hCentered (q : Fin 4 → A) (hQ : ∑ i, q i = 0) : ∑ i, ρ (q i) = 0 := by
    rw [← map_sum ρ, hQ, map_zero ρ]
  have hMoment : (∑ i, g (x i) * g (y i)) = algebraMap k M⸨X⸩ I := by
    have h := congrArg ψ S.moment
    change ψ (∑ i, f (S.x i) * f (S.y i)) = ψ (algebraMap k K⸨X⸩ I) at h
    simpa only [map_sum ψ, map_mul ψ, ψ.commutes, hCompat, Function.comp_apply, x, y] using h
  have hAngular : (∑ i, (g (x i) * E (g (y i)) - E (g (x i)) * g (y i))) = algebraMap k M⸨X⸩ J := by
    have h := congrArg ψ S.angular
    change ψ (∑ i, (f (S.x i) * D (f (S.y i)) - D (f (S.x i)) * f (S.y i))) = ψ (algebraMap k K⸨X⸩ J) at h
    simpa only [map_sum ψ, map_mul ψ, map_sub ψ, ψ.commutes, hCompat, hLinear, Function.comp_apply, x, y] using h
  have hKinetic : (∑ i, E (g (x i)) * E (g (y i))) = algebraMap k M⸨X⸩ U := by
    have h := congrArg ψ S.kinetic
    change ψ (∑ i, D (f (S.x i)) * D (f (S.y i))) = ψ (algebraMap k K⸨X⸩ U) at h
    simpa only [map_sum ψ, map_mul ψ, ψ.commutes, hCompat, hLinear, Function.comp_apply, x, y] using h
  have hPotential : (∑ i : Fin 6, (g (R (fourPairs i).1 (fourPairs i).2))⁻¹) = algebraMap k M⸨X⸩ U := by
    have h := congrArg ψ S.potential
    change ψ (∑ i : Fin 6, (f (S.length (fourPairs i).1 (fourPairs i).2))⁻¹) = ψ (algebraMap k K⸨X⸩ U) at h
    simpa only [map_sum ψ, map_inv₀ ψ, ψ.commutes, hCompat, R] using h
  let T : FiniteLaurentNewtonianSystem k M E I J U :=
    { x := x
      y := y
      length := R
      length_symm := fun i j => congrArg ρ (S.length_symm i j)
      length_ne_zero := fun i j hij => (map_ne_zero_iff ρ hInj).mpr (S.length_ne_zero i j hij)
      length_sq := fun i j => by
        dsimp only [x, y, R, Function.comp_apply]
        rw [← map_sub ρ, ← map_sub ρ, ← map_mul ρ, S.length_sq, map_pow ρ]
      acceleration_x := hPositions S.x S.acceleration_x
      acceleration_y := hPositions S.y S.acceleration_y
      centered_x := hCentered S.x S.centered_x
      centered_y := hCentered S.y S.centered_y
      moment := hMoment
      angular := hAngular
      kinetic := hKinetic
      potential := hPotential }
  exact ⟨T, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
