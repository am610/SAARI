import SaariVerification.InfinityAdjacentTimedNewtonExclusion
import SaariVerification.PowerSeriesSignedRootLift

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

set_option synthInstance.maxHeartbeats 260000 in
set_option maxRecDepth 4300 in
set_option maxHeartbeats 18500000 in
/-- A horizontal finite jet gives the timed coefficient series needed
to contradict the paired exterior pole in the tangent four-pole case. -/
theorem infinity_adjacent_tangent_jet_false
    {k A B F Q : Type*} [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [CommRing Q] [Algebra k Q]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Field F] [Algebra k F] [Algebra B F] [IsFractionRing B F] [IsScalarTower k B F]
    (D : Derivation k A A) (d : Derivation k F F)
    (z : A) {w : B} (hw : Irreducible w) (m s n : ℕ) (hs : 0 < s)
    (c : Fin 6 → A) (b : Fin 2 → Aˣ) (ext : A) (U : k) (u τ : Bˣ)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (π : Q →ₐ[k] F)
    (φ : F⟦X⟧ →ₐ[k] Q) (Dq : Derivation k Q Q)
    (hSurj : Function.Surjective φ) (hZ : φ X = q z) :
    let f := algebraMap B F
    let δ : Derivation k F F := (f (τ : B))⁻¹ • d
    let N := s + n + 1
    let force (i : Fin 6) :=
      if i = 4 then z ^ s * (0 - c 1 * (↑(b 1)⁻¹ : A) ^ 3)
      else if i = 5 then z ^ s * (0 - c 0 * (↑(b 0)⁻¹ : A) ^ 3)
      else 0
    (∀ a, π (q a) = ρ a) → (∀ a, π (φ a) = constantCoeff F a) →
    (∀ a, φ a = 0 ↔ (X : F⟦X⟧) ^ N ∣ a) →
    (∀ a, Dq (q a) = q (D a)) →
    (∀ a, Dq (φ a) = q (D (c 0)) * φ (powerSeriesCoefficientDerivation δ a)) →
    (∀ j : ℤ, j < 0 → ∀ a : Bˣ, ∃ b : Bˣ,
      d (f w ^ j * f (a : B)) = f w ^ (j - (m + 1 : ℕ)) * f (b : B)) →
    (∀ i, ρ (c i) ∈ f.range) → (∀ i, ρ (D (c i)) ∈ f.range) →
    (∀ i, d (ρ (c i)) ∈ f.range) → (∀ i, d (ρ (D (c i))) ∈ f.range) →
    ρ (D (c 0)) = f (τ : B) → ρ (b 0 : A) = f (u : B) → ρ (b 1 : A) = -f (u : B) →
    (b 0 : A) ^ 2 = c 0 * c 4 → (b 1 : A) ^ 2 = c 1 * c 5 →
    (∀ i, z ^ N ∣ D (D (c i)) - force i) →
    z ^ N ∣ c 0 * c 4 - c 1 * c 5 -
      z ^ s * (((b 0 : A) - (b 1 : A)) * (b 0 : A) * (b 1 : A) * (algebraMap k A U - z ^ n * ext)) →
    ρ ext ∉ f.range → False := by
  intro f δ N force hRes hπ hZero hDq hDeriv hStep hP₀ hV₀ hDP₀ hDV₀ hτ hU hV
    hSquare₀ hSquare₁ hAcc hPot hExt
  letI : CharZero F := Algebra.charZero_of_charZero k F
  choose p hp using fun i : Fin 6 => hSurj (q (c i))
  choose v hv using fun i : Fin 6 => hSurj (q (D (c i)))
  obtain ⟨g, hg⟩ := hSurj (q ext)
  have hP (i : Fin 6) : coeff F 0 (p i) = ρ (c i) := by
    rw [coeff_zero_eq_constantCoeff_apply, ← hπ, hp, hRes]
  have hV' (i : Fin 6) : coeff F 0 (v i) = ρ (D (c i)) := by
    rw [coeff_zero_eq_constantCoeff_apply, ← hπ, hv, hRes]
  have hG : coeff F 0 g = ρ ext := by
    rw [coeff_zero_eq_constantCoeff_apply, ← hπ, hg, hRes]
  have hSq₀ : ((b 0).map q.toMonoidHom : Qˣ).val ^ 2 = φ (p 0 * p 4) := by
    change q (b 0 : A) ^ 2 = _
    rw [← map_pow, hSquare₀, map_mul, ← hp 0, ← hp 4, map_mul]
  have hSq₁ : ((b 1).map q.toMonoidHom : Qˣ).val ^ 2 = φ (p 1 * p 5) := by
    change q (b 1 : A) ^ 2 = _
    rw [← map_pow, hSquare₁, map_mul, ← hp 1, ← hp 5, map_mul]
  obtain ⟨r₀, hr₀, hR₀, hS₀⟩ := signed_power_series_square_root_over_jet π φ hSurj hπ
    (p 0 * p 4) ((b 0).map q.toMonoidHom) hSq₀
  obtain ⟨r₁, hr₁, hR₁, hS₁⟩ := signed_power_series_square_root_over_jet π φ hSurj hπ
    (p 1 * p 5) ((b 1).map q.toMonoidHom) hSq₁
  let r : Fin 2 → F⟦X⟧ := ![r₀, r₁]
  have hr (i : Fin 2) : φ (r i) = q (b i : A) := by
    fin_cases i
    · exact hr₀
    · exact hr₁
  have hR (i : Fin 2) : constantCoeff F (r i) = ρ (b i : A) := by
    rw [← hπ, hr, hRes]
  have hInv (i : Fin 2) : φ (r i)⁻¹ = q (↑(b i)⁻¹ : A) := by
    have hRne : constantCoeff F (r i) ≠ 0 := by
      rw [hR]
      exact ((b i).map ρ.toMonoidHom).ne_zero
    have hu : IsUnit (q (b i : A)) := (b i).isUnit.map q
    apply hu.mul_right_cancel
    rw [← hr, ← map_mul, PowerSeries.inv_mul_cancel _ hRne, map_one, hr, ← map_mul, Units.inv_mul, map_one]
  have hZN : q z ^ N = 0 := by
    rw [← hZ, ← map_pow]
    exact (hZero _).mpr (dvd_refl _)
  have hVan : ∀ a : A, z ^ N ∣ a → q a = 0 := by
    rintro _ ⟨a, rfl⟩
    rw [map_mul, map_pow, hZN, zero_mul]
  let E := powerSeriesCoefficientDerivation δ
  let T : Derivation k F⟦X⟧ F⟦X⟧ := v 0 • E
  have hMap (a : F⟦X⟧) : φ (T a) = Dq (φ a) := by
    change φ (v 0 * E a) = _
    rw [map_mul, hv, hDeriv]
  have hForceMap (i : Fin 6) : φ (infinityAdjacentDelayedForce s p r i) = q (force i) := by
    simp only [infinityAdjacentDelayedForce, force]
    split_ifs <;> simp only [map_mul, map_sub, map_pow, map_zero, hZ, hp, hInv]
  have hPosition (i : Fin 6) : (X : F⟦X⟧) ^ N ∣ T (p i) - v i := by
    apply (hZero _).mp
    rw [map_sub, hMap, hp, hDq, hv, sub_self]
  have hAcceleration (i : Fin 6) : (X : F⟦X⟧) ^ N ∣ T (v i) - infinityAdjacentDelayedForce s p r i := by
    apply (hZero _).mp
    rw [map_sub, hMap, hv, hDq, hForceMap, ← map_sub]
    exact hVan _ (hAcc i)
  let V := algebraMap k B U
  have hUmap : φ (C F (f V)) = q (algebraMap k A U) := by
    rw [← IsScalarTower.algebraMap_apply k B F U, ← PowerSeries.algebraMap_apply, φ.commutes, q.commutes]
  have hPotential : (X : F⟦X⟧) ^ N ∣ p 0 * p 4 - p 1 * p 5 -
      X ^ s * ((r 0 - r 1) * r 0 * r 1 * (C F (f V) - X ^ n * g)) := by
    apply (hZero _).mp
    simp only [map_sub, map_mul, map_pow, hp, hZ, hr, hUmap, hg]
    simpa only [map_sub, map_mul, map_pow] using hVan _ hPot
  exact infinity_adjacent_timed_newton_series_false d hw m s n hs u τ V g p v r
    (transverse_coefficient_constant_regular d hw m hStep) hStep
    (fun i => by rw [hP]; exact hP₀ i) (fun i => by rw [hV']; exact hV₀ i)
    (fun i => by rw [hP]; exact hDP₀ i) (fun i => by rw [hV']; exact hDV₀ i)
    ((hV' 0).trans hτ) (by rw [coeff_zero_eq_constantCoeff_apply, hR, hU])
    (by rw [coeff_zero_eq_constantCoeff_apply, hR, hV]) hS₀ hS₁
    hPosition hAcceleration hPotential (by rwa [hG])

end SaariVerification
