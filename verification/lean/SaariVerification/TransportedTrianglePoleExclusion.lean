import SaariVerification.FiniteTriangleSeriesTransport
import SaariVerification.FiniteTriangleTimedRecurrence

/-!
The divided Newtonian identities contradict the exterior pole after
transporting the finite jet to an appropriate coefficient field.
-/
namespace SaariVerification

open scoped BigOperators PowerSeries
open PowerSeries

universe u

set_option maxHeartbeats 3100000 in
/-- A differential coefficient extension at the exterior pole rules
out the horizontal divided triangle equations. -/
theorem horizontal_triangle_false_of_transported_pole {k A R B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] [Field F] [Algebra k F] [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (L N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (b r : Fin 3 → Aˣ)
    (hMoving : IsUnit (D (c (.inl 1) - c (.inl 0))))
    (hSq : ∀ i, (b i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * a i)
    (U : k)
    (hPotential : (∑ i, (↑(b i)⁻¹ : A)) + z ^ N * (∑ j, (↑(r j)⁻¹ : A)) = z ^ N * algebraMap k A U)
    (E : Derivation k R R) (hE : Function.Surjective E) (P : Derivation k F F)
    (g : IsLocalRing.ResidueField A →ₐ[k] R) (j : R →ₐ[k] F)
    (t : B) (ht : Irreducible t) (m : ℕ)
    (hPoleStep : ∀ n : ℤ, n < 0 → ∀ u : Bˣ, ∃ v : Bˣ,
      P ((algebraMap B F t) ^ n * algebraMap B F (u : B)) =
        (algebraMap B F t) ^ (n - (m + 1 : ℕ)) * algebraMap B F (v : B))
    (τ : Bˣ) (u : Fin 3 → Bˣ) :
    let x := c (.inl 1) - c (.inl 0)
    let δ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A) :=
      (IsLocalRing.residue A (D x))⁻¹ • d
    let ε : Derivation k F F := (algebraMap B F (τ : B))⁻¹ • P
    let ρ := fun a : A => j (g (IsLocalRing.residue A a))
    (Algebra.trdeg (derivationConstantSubfield δ) (IsLocalRing.ResidueField A) ≤ 1) →
    (∀ a, E (g a) = g (δ a)) → (∀ a, ε (j a) = j (E a)) →
    (∀ a, P (j (g a)) = j (g (d a))) →
    ρ (D x) = algebraMap B F (τ : B) →
    (∀ i, ρ (c i) ∈ (algebraMap B F).range) →
    (∀ i, ρ (D (c i)) ∈ (algebraMap B F).range) →
    (∀ i, ρ (b i : A) = algebraMap B F (u i : B)) →
    (∀ i, algebraMap B F t ^ (2 * (m + 1)) * ρ (a i) ∈ (algebraMap B F).range) →
    (∑ i, (ρ (r i : A))⁻¹) ∉ (algebraMap B F).range → False := by
  intro x δ ε ρ hDim hg hj hPhys hRate hPos hVel hUnits hBound hPole
  obtain ⟨q, v, ell, hq, hv, hEll, hSquare, hPosition, hAcceleration, hPot⟩ :=
    horizontal_triangle_series_in_coefficient_extension D d hd hz hDz L N c b r
      hMoving hSq a hForce U hPotential E hE ε g j hj hDim hg
  let f := algebraMap B F
  have hDρ (y : A) : P (ρ y) = ρ (D y) := by
    change P (j (g (IsLocalRing.residue A y))) = j (g (IsLocalRing.residue A (D y)))
    rw [hPhys, hd]
  have hQ₀ (i : Fin 3 ⊕ Fin 3) : coeff F 0 (q i) ∈ f.range := by
    rw [coeff_zero_eq_constantCoeff_apply, hq]
    exact hPos i
  have hV₀ (i : Fin 3 ⊕ Fin 3) : coeff F 0 (v i) ∈ f.range := by
    rw [coeff_zero_eq_constantCoeff_apply, hv]
    exact hVel i
  have hDP₀ (i : Fin 3 ⊕ Fin 3) : P (coeff F 0 (q i)) ∈ f.range := by
    rw [coeff_zero_eq_constantCoeff_apply, hq, hDρ]
    exact hVel i
  have hU₀ (i : Fin 3) : coeff F 0 (ell i) = f (u i : B) := by
    rw [coeff_zero_eq_constantCoeff_apply, hEll]
    exact hUnits i
  have hτ : coeff F 0 (v (.inl 1) - v (.inl 0)) = f (τ : B) := by
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hv, hv]
    change ρ (D (c (.inl 1))) - ρ (D (c (.inl 0))) = f (τ : B)
    have he := hRate
    change j (g (IsLocalRing.residue A (D (c (.inl 1) - c (.inl 0))))) = f (τ : B) at he
    simpa only [map_sub] using he
  have hTime (y : F) : f (τ : B) * ε y = P y := by
    change f (τ : B) * ((f (τ : B))⁻¹ * P y) = P y
    have hτ₀ : f (τ : B) ≠ 0 := (τ.map f.toMonoidHom).ne_zero
    rw [← mul_assoc, mul_inv_cancel₀ hτ₀, one_mul]
  have hTwo : IsUnit (2 : B) := by
    rw [← map_ofNat (algebraMap k B) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hDV₀ (i : Fin 3 ⊕ Fin 3) : P (coeff F 0 (v i)) ∈ f.range := by
    have h := PowerSeries.X_pow_dvd_iff.mp (hAcceleration i) 0 (by omega)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply, map_mul] at h
    simp only [← coeff_zero_eq_constantCoeff_apply, powerSeriesCoefficientDerivation_coeff] at h
    rw [hτ, hTime, map_add, coeff_C_mul_X_pow, if_neg hN.ne, add_zero, coeff_X_pow_mul'] at h
    rw [h]
    by_cases hL : L = 0
    · rw [hL, if_pos le_rfl, Nat.zero_sub]
      exact triangle_power_series_force_coefficients_regular hTwo q ell u hU₀ hSquare 0
        (fun i n hn => Nat.le_zero.mp hn ▸ hQ₀ i) i 0 le_rfl
    · rw [if_neg (fun hn => hL (Nat.le_zero.mp hn))]
      exact f.range.zero_mem
  have hBalance : (∑ i, coeff F N ((ell i)⁻¹)) + (∑ i, (ρ (r i : A))⁻¹) =
      f (algebraMap k B U) := by
    have h := PowerSeries.X_pow_dvd_iff.mp hPot N (by omega)
    rw [map_sub, sub_eq_zero, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow] at h
    simpa only [map_sum, if_pos rfl, IsScalarTower.algebraMap_apply k B F] using h
  exact triangle_timed_system_false_at_pole P ht m hPoleStep τ L N q v ell u
    hQ₀ hV₀ hDP₀ hDV₀ hU₀ hSquare (fun i => ρ (a i)) hBound hτ hPosition hAcceleration
    (algebraMap k B U) (∑ i, (ρ (r i : A))⁻¹) hPole hBalance

end SaariVerification
