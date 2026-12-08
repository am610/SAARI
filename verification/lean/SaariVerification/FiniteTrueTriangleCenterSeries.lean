import SaariVerification.FiniteTrueTriangleSeries

namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

set_option maxHeartbeats 4400000 in
/-- The regularity recurrence also applies to the two center components,
whose accelerations contribute only above the coefficient degree in
question. Indices on the left are the four divided positions. -/
theorem finite_true_triangle_timed_centers_regular {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (g j δ N : ℕ) (hj : 0 < j) (hδ : 0 < δ) (τ : Aˣ)
    (p v : (Fin 4 ⊕ Fin 2) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (p i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (p i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquareP : (r 0) ^ 2 = p (.inl 0) * p (.inl 2))
    (hSquareH : (r 1) ^ 2 = p (.inl 1) * p (.inl 3))
    (hSquareR : (r 2) ^ 2 =
      (p (.inl 1) - X ^ (2 * g) * p (.inl 0)) * (X ^ (2 * g) * p (.inl 3) - p (.inl 2)))
    (hτ : coeff F 0 (v (.inl 1)) = algebraMap A F (τ : A)) :
    let rate := v (.inl 1)
    let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
    let force := Sum.elim (trueTriangleDividedSeriesForce g j δ (p ∘ Sum.inl) r) (fun _ => 0)
    (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (p i) - v i) →
    (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) - force i) →
    ∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (p i) N := by
  intro rate E force hPosition hAccelerate
  let f := algebraMap A F
  let χ (i : Fin 4 ⊕ Fin 2) : A := if i = .inl 1 then 1 else 0
  have hRate (n : ℕ) : (∑ i, f (χ i) * coeff F n (v i)) = coeff F n rate := by
    rw [Finset.sum_eq_single (.inl 1)]
    · simp [χ, rate]
    · intro i _ hi
      simp [χ, hi]
    · simp
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hRegular :=
    timed_coefficients_regular_of_pole_step D hz m hPoleStep τ N p v force rate χ hRate
      hLeading hV₀ hDP₀ hDV₀ ?_ (fun _ => 0) (by simp) hτ hPosition
      (fun i => by simpa only [map_zero, zero_mul, add_zero] using hAccelerate i)
  · intro i n hn
    exact hRegular n hn i
  · intro n _ hLower
    have hi := finite_true_triangle_delayed_force_coefficient_regular f hTwo g j δ n hj hδ
      (p ∘ Sum.inl) r u hUnits hSquareP hSquareH hSquareR (fun i => hLower (.inl i))
    have hp (i : Fin 4 ⊕ Fin 2) : coeff F (n + 1) (force i) ∈ f.range := by
      cases i with
      | inl i => exact hi i
      | inr i =>
        change coeff F (n + 1) (0 : F⟦X⟧) ∈ f.range
        rw [map_zero]
        exact f.range.zero_mem
    choose v₀ hv₀ using hp
    exact ⟨fun _ _ => 0, v₀, fun i => by simpa using (hv₀ i).symm⟩

/-- Once the four internal positions and the two center components
are regular to the required degree, the unpaired exterior reciprocal
has regular coefficients there if its leading signed length is a unit. -/
theorem finite_true_triangle_single_exterior_reciprocal_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (hTwo : IsUnit (2 : A))
    (g s t N : ℕ) (p : Fin 4 → F⟦X⟧) (x y r : F⟦X⟧) (a : A) (u : Aˣ)
    (hP : ∀ i, RegularPowerSeriesCoefficients f (p i) N)
    (hX : RegularPowerSeriesCoefficients f x N) (hY : RegularPowerSeriesCoefficients f y N)
    (hUnit : coeff F 0 r = f (u : A))
    (hSquare : r ^ 2 =
      (x + C F (f a) * (X ^ (2 * g) * p 0 - p 1 - p 1)) *
      (y + C F (f a) * (X ^ (2 * t) * p 2 - X ^ (2 * s) * p 3 - X ^ (2 * s) * p 3))) :
    RegularPowerSeriesCoefficients f r⁻¹ N := by
  have hAdd {x y : F⟦X⟧} (hx : RegularPowerSeriesCoefficients f x N)
      (hy : RegularPowerSeriesCoefficients f y N) :
      RegularPowerSeriesCoefficients f (x + y) N := by
    intro n hn
    rw [map_add]
    exact f.range.add_mem (hx n hn) (hy n hn)
  have hShift (d : ℕ) {x : F⟦X⟧} (hx : RegularPowerSeriesCoefficients f x N) :
      RegularPowerSeriesCoefficients f (X ^ d * x) N := by
    intro n hn
    rw [coeff_X_pow_mul']
    split_ifs with hd
    · exact hx _ ((Nat.sub_le _ _).trans hn)
    · exact f.range.zero_mem
  have hConst : RegularPowerSeriesCoefficients f (C F (f a)) N := by
    intro n _
    rw [coeff_C]
    split_ifs
    · exact ⟨a, rfl⟩
    · exact f.range.zero_mem
  let hFirst := hAdd hX (hConst.mul (((hShift (2 * g) (hP 0)).sub (hP 1)).sub (hP 1)))
  let hSecond := hAdd hY (hConst.mul (((hShift (2 * t) (hP 2)).sub
    (hShift (2 * s) (hP 3))).sub (hShift (2 * s) (hP 3))))
  have hSquares : RegularPowerSeriesCoefficients f (r ^ 2) N := by rw [hSquare]; exact hFirst.mul hSecond
  exact powerSeries_reciprocal_coefficients_regular f r u hUnit N
    (powerSeries_signed_square_root_coefficients_regular f hTwo r u hUnit N hSquares)

end SaariVerification
