import SaariVerification.FiniteTriangleTimedRecurrence

namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

noncomputable section

/-- In the critical tangent four-pole comparison only the two divided
small components have a force at the required degrees. -/
def infinityAdjacentDelayedForce {F : Type*} [Field F]
    (s : ℕ) (p : Fin 6 → F⟦X⟧) (r : Fin 2 → F⟦X⟧) (i : Fin 6) : F⟦X⟧ :=
  if i = 4 then X ^ s * (0 - p 1 * (r 1)⁻¹ ^ 3)
  else if i = 5 then X ^ s * (0 - p 0 * (r 0)⁻¹ ^ 3)
  else 0

set_option maxHeartbeats 7200000 in
/-- A positive small-component force delay makes the next coefficient
regular whenever the lower position coefficients are regular. -/
theorem infinity_adjacent_delayed_force_coefficient_regular {A F : Type*} [CommRing A] [Field F]
    (f : A →+* F) (hTwo : IsUnit (2 : A)) (s n : ℕ) (hs : 0 < s)
    (p : Fin 6 → F⟦X⟧) (r : Fin 2 → F⟦X⟧) (u : Fin 2 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (r i) = f (u i : A))
    (hSquare₀ : r 0 ^ 2 = p 0 * p 4) (hSquare₁ : r 1 ^ 2 = p 1 * p 5)
    (hLower : ∀ i, RegularPowerSeriesCoefficients f (p i) n) (i : Fin 6) :
    coeff F (n + 1) (infinityAdjacentDelayedForce s p r i) ∈ f.range := by
  have hZero : RegularPowerSeriesCoefficients f 0 n := by
    intro j _
    rw [map_zero]
    exact f.range.zero_mem
  have hInv (i : Fin 2) (hSq : RegularPowerSeriesCoefficients f (r i ^ 2) n) :
      RegularPowerSeriesCoefficients f ((r i)⁻¹ ^ 3) n := by
    have h := powerSeries_reciprocal_coefficients_regular f (r i) (u i) (hLeading i) n
      (powerSeries_signed_square_root_coefficients_regular f hTwo (r i) (u i) (hLeading i) n hSq)
    simpa only [pow_succ, pow_zero, one_mul] using (h.mul h).mul h
  have hI₀ : RegularPowerSeriesCoefficients f ((r 0)⁻¹ ^ 3) n := by
    apply hInv 0
    rw [hSquare₀]
    exact (hLower 0).mul (hLower 4)
  have hI₁ : RegularPowerSeriesCoefficients f ((r 1)⁻¹ ^ 3) n := by
    apply hInv 1
    rw [hSquare₁]
    exact (hLower 1).mul (hLower 5)
  have hShift (q : F⟦X⟧) (hq : RegularPowerSeriesCoefficients f q n) :
      coeff F (n + 1) ((X : F⟦X⟧) ^ s * q) ∈ f.range := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact hq _ (by omega)
    · exact f.range.zero_mem
  unfold infinityAdjacentDelayedForce
  split_ifs
  · exact hShift _ (hZero.sub ((hLower 1).mul hI₁))
  · exact hShift _ (hZero.sub ((hLower 0).mul hI₀))
  · rw [map_zero]
    exact f.range.zero_mem

set_option maxHeartbeats 8200000 in
/-- The timed recurrence makes the four large coordinates and both
divided small coordinates regular through a finite coefficient degree. -/
theorem infinity_adjacent_timed_coefficients_regular
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field F] [Algebra k A] [Algebra k F]
    [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (s N : ℕ) (hs : 0 < s) (τ : Aˣ) (p v : Fin 6 → F⟦X⟧)
    (r : Fin 2 → F⟦X⟧) (u : Fin 2 → Aˣ) (piv : Fin 6) :
    let f := algebraMap A F
    let rate := v piv
    let E := powerSeriesCoefficientDerivation ((f (τ : A))⁻¹ • D)
    let force := infinityAdjacentDelayedForce s p r
    (∀ i, coeff F 0 (p i) ∈ f.range) → (∀ i, coeff F 0 (v i) ∈ f.range) →
    (∀ i, D (coeff F 0 (p i)) ∈ f.range) → (∀ i, D (coeff F 0 (v i)) ∈ f.range) →
    (∀ i, coeff F 0 (r i) = f (u i : A)) → r 0 ^ 2 = p 0 * p 4 → r 1 ^ 2 = p 1 * p 5 →
    coeff F 0 rate = f (τ : A) →
    (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (p i) - v i) →
    (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) - force i) →
    ∀ j, j ≤ N → ∀ i, coeff F j (p i) ∈ f.range ∧
      (j < N → coeff F j (v i) ∈ f.range) := by
  intro f rate E force hP₀ hV₀ hDP₀ hDV₀ hLeading hSquare₀ hSquare₁ hτ hPosition hAcceleration
  let χ (i : Fin 6) : A := if i = piv then 1 else 0
  have hRate (n : ℕ) : (∑ i, f (χ i) * coeff F n (v i)) = coeff F n rate := by
    rw [Finset.sum_eq_single piv]
    · simp [χ, rate]
    · intro i _ hi
      simp [χ, hi]
    · simp
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hCoeff := timed_position_velocity_coefficients_regular_of_pole_step D hz m hPoleStep τ N p v force rate χ hRate
    hP₀ hV₀ hDP₀ hDV₀ ?_ (fun _ => 0) (by simp) hτ hPosition
    (fun i => by simpa only [map_zero, zero_mul, add_zero] using hAcceleration i)
  · intro j hj i
    obtain ⟨hP, hV⟩ := hCoeff j hj i
    exact ⟨hP, fun h => (hV h).1⟩
  · intro n _ hLower
    have hRegular (i : Fin 6) : coeff F (n + 1) (force i) ∈ f.range :=
      infinity_adjacent_delayed_force_coefficient_regular f hTwo s n hs p r u hLeading hSquare₀ hSquare₁ hLower i
    choose a ha using hRegular
    exact ⟨fun _ _ => 0, a, fun i => by simpa using (ha i).symm⟩

end

end SaariVerification
