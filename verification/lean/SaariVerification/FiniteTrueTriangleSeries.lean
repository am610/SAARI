import SaariVerification.PowerSeriesLocalCoefficients
import SaariVerification.FiniteTriangleTimedRecurrence
import SaariVerification.FiniteTrueTriangleCritical

namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

private theorem true_triangle_shifted_series_regular {A F : Type*}
    [CommRing A] [Field F] {f : A →+* F} {g : F⟦X⟧} {N : ℕ} (p : ℕ)
    (h : RegularPowerSeriesCoefficients f g N) : RegularPowerSeriesCoefficients f (X ^ p * g) N := by
  intro j hj
  rw [coeff_X_pow_mul']
  split_ifs with he
  · exact h _ (by omega)
  · exact f.range.zero_mem

private theorem true_triangle_divided_reciprocal_coefficients_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (hTwo : IsUnit (2 : A))
    (a N : ℕ) (P B H Q : F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hP : RegularPowerSeriesCoefficients f P N) (hB : RegularPowerSeriesCoefficients f B N)
    (hH : RegularPowerSeriesCoefficients f H N) (hQ : RegularPowerSeriesCoefficients f Q N)
    (hUnits : ∀ i, coeff F 0 (r i) = f (u i : A))
    (hSquareP : (r 0) ^ 2 = P * B) (hSquareH : (r 1) ^ 2 = H * Q)
    (hSquareR : (r 2) ^ 2 = (H - X ^ a * P) * (X ^ a * Q - B)) :
    ∀ i, RegularPowerSeriesCoefficients f (r i)⁻¹ N := by
  have hSquares (i : Fin 3) : RegularPowerSeriesCoefficients f ((r i) ^ 2) N := by
    fin_cases i
    · change RegularPowerSeriesCoefficients f ((r 0) ^ 2) N
      rw [hSquareP]
      exact hP.mul hB
    · change RegularPowerSeriesCoefficients f ((r 1) ^ 2) N
      rw [hSquareH]
      exact hH.mul hQ
    · change RegularPowerSeriesCoefficients f ((r 2) ^ 2) N
      rw [hSquareR]
      exact (hH.sub (true_triangle_shifted_series_regular a hP)).mul
        ((true_triangle_shifted_series_regular a hQ).sub hB)
  intro i
  exact powerSeries_reciprocal_coefficients_regular f (r i) (u i) (hUnits i) N
      (powerSeries_signed_square_root_coefficients_regular f hTwo (r i) (u i) (hUnits i) N (hSquares i))

set_option maxHeartbeats 3600000 in
/-- The three divided lengths contribute potential coefficients at
degrees (s+e,s+e,t+e). Regular divided positions through degree
(s+e) keep all three coefficients regular, so the coefficient of
degree (e) of the exterior potential cannot have a pole. -/
theorem finite_true_triangle_weighted_potential_pole_false {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (hTwo : IsUnit (2 : A))
    (s t e : ℕ) (ht : t ≤ s) (P B H Q : F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hP : RegularPowerSeriesCoefficients f P (s + e))
    (hB : RegularPowerSeriesCoefficients f B (s + e))
    (hH : RegularPowerSeriesCoefficients f H (s + e))
    (hQ : RegularPowerSeriesCoefficients f Q (s + e))
    (hUnits : ∀ i, coeff F 0 (r i) = f (u i : A))
    (hSquareP : (r 0) ^ 2 = P * B) (hSquareH : (r 1) ^ 2 = H * Q)
    (hSquareR : (r 2) ^ 2 = (H - X ^ (2 * (s - t)) * P) * (X ^ (2 * (s - t)) * Q - B))
    (exterior : F⟦X⟧) (U : A) (hPole : coeff F e exterior ∉ f.range) :
    let n : Fin 3 → ℕ := ![s, s, t]
    (X : F⟦X⟧) ^ (s + e + 1) ∣
      (∑ i, X ^ (s - n i) * (r i)⁻¹) + X ^ s * exterior - X ^ s * C F (f U) → False := by
  intro n hPotential
  let a := 2 * (s - t)
  have hOrder (i : Fin 3) : n i ≤ s := by fin_cases i <;> first | exact le_rfl | exact ht
  have hReciprocal := true_triangle_divided_reciprocal_coefficients_regular f hTwo a (s + e)
    P B H Q r u hP hB hH hQ hUnits hSquareP hSquareH hSquareR
  have hInt (i : Fin 3) : coeff F (s + e) (X ^ (s - n i) * (r i)⁻¹) ∈ f.range := by
    have hn := hOrder i
    rw [coeff_X_pow_mul', if_pos (by omega : s - n i ≤ s + e),
      show s + e - (s - n i) = n i + e by omega]
    exact hReciprocal i _ (by omega)
  have hRight : coeff F (s + e) (X ^ s * C F (f U)) ∈ f.range := by
    rw [coeff_X_pow_mul', if_pos (by omega : s ≤ s + e), show s + e - s = e by omega]
    by_cases he : e = 0
    · subst e
      refine ⟨U, ?_⟩
      simp
    · simp only [coeff_C, he, if_false]
      exact f.range.zero_mem
  have hExterior : coeff F (s + e) (X ^ s * exterior) = coeff F e exterior := by
    rw [coeff_X_pow_mul', if_pos (by omega : s ≤ s + e), show s + e - s = e by omega]
  have hBalance := PowerSeries.X_pow_dvd_iff.mp hPotential (s + e) (by omega)
  rw [map_sub, sub_eq_zero, map_add, map_sum, hExterior] at hBalance
  have hSum : (∑ i, coeff F (s + e) (X ^ (s - n i) * (r i)⁻¹)) ∈ f.range :=
    f.range.sum_mem (fun i _ => hInt i)
  apply hPole
  rw [eq_sub_of_add_eq' hBalance]
  exact f.range.sub_mem hRight hSum

/-- Internal relative force after the largest inverse cube has been
factored out. The third edge has the smaller length order. -/
noncomputable def trueTriangleScaledSeriesForce {F : Type*} [Field F] (gap : ℕ)
    (u v w p q : F⟦X⟧) : F⟦X⟧ :=
  -(p * u⁻¹ ^ 3 + p * u⁻¹ ^ 3) - q * v⁻¹ ^ 3 +
    X ^ (3 * gap) * ((q - p) * w⁻¹ ^ 3)

/-- The divided force is the same ring expression before and after
transport to power series. -/
theorem true_triangle_scaled_series_force_eq_interior {F : Type*} [Field F] (gap : ℕ)
    (u v w p q : F⟦X⟧) : trueTriangleScaledSeriesForce gap u v w p q =
      triangleInteriorRelativeForce X gap p q u⁻¹ v⁻¹ w⁻¹ := by
  unfold trueTriangleScaledSeriesForce triangleInteriorRelativeForce
  ring

/-- Internal forces in the four divided equations, in the order of
the two large-axis components followed by the two small-axis components. -/
noncomputable def trueTriangleDividedSeriesForce {F : Type*} [Field F] (gap j δ : ℕ)
    (q : Fin 4 → F⟦X⟧) (r : Fin 3 → F⟦X⟧) : Fin 4 → F⟦X⟧ :=
  let a := 2 * gap
  ![X ^ j * trueTriangleScaledSeriesForce gap (r 0) (r 1) (r 2) (X ^ a * q 0) (q 1),
    X ^ δ * trueTriangleScaledSeriesForce gap (r 1) (r 0) (r 2) (q 1) (X ^ a * q 0),
    X ^ δ * trueTriangleScaledSeriesForce gap (r 0) (r 1) (r 2) (q 2) (X ^ a * q 3),
    X ^ j * trueTriangleScaledSeriesForce gap (r 1) (r 0) (r 2) (X ^ a * q 3) (q 2)]

set_option maxHeartbeats 3700000 in
/-- Positive force delays make the next coefficient regular whenever
the lower position coefficients are regular at the selected place. -/
theorem finite_true_triangle_delayed_force_coefficient_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (hTwo : IsUnit (2 : A))
    (gap j δ n : ℕ) (hj : 0 < j) (hδ : 0 < δ)
    (q : Fin 4 → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hUnits : ∀ i, coeff F 0 (r i) = f (u i : A))
    (hSquareP : (r 0) ^ 2 = q 0 * q 2) (hSquareH : (r 1) ^ 2 = q 1 * q 3)
    (hSquareR : (r 2) ^ 2 =
      (q 1 - X ^ (2 * gap) * q 0) * (X ^ (2 * gap) * q 3 - q 2))
    (hLower : ∀ i, RegularPowerSeriesCoefficients f (q i) n) :
    ∀ i, coeff F (n + 1) (trueTriangleDividedSeriesForce gap j δ q r i) ∈ f.range := by
  let a := 2 * gap
  have hShiftP := true_triangle_shifted_series_regular a (hLower 0)
  have hShiftQ := true_triangle_shifted_series_regular a (hLower 3)
  have hR := true_triangle_divided_reciprocal_coefficients_regular f hTwo a n
    (q 0) (q 2) (q 1) (q 3) r u (hLower 0) (hLower 2) (hLower 1) (hLower 3)
    hUnits hSquareP hSquareH hSquareR
  have hInv (i : Fin 3) : RegularPowerSeriesCoefficients f ((r i)⁻¹ ^ 3) n := by
    rw [pow_succ, pow_two]
    exact ((hR i).mul (hR i)).mul (hR i)
  have hAdd {p q : F⟦X⟧} (hp : RegularPowerSeriesCoefficients f p n)
      (hq : RegularPowerSeriesCoefficients f q n) : RegularPowerSeriesCoefficients f (p + q) n := by
    intro i hi
    rw [map_add]
    exact f.range.add_mem (hp i hi) (hq i hi)
  have hNeg {p : F⟦X⟧} (hp : RegularPowerSeriesCoefficients f p n) :
      RegularPowerSeriesCoefficients f (-p) n := by
    intro i hi
    rw [map_neg]
    exact f.range.neg_mem (hp i hi)
  have hScaled (b c : Fin 3) (p q' : F⟦X⟧) (hp : RegularPowerSeriesCoefficients f p n)
      (hq : RegularPowerSeriesCoefficients f q' n) :
      RegularPowerSeriesCoefficients f (trueTriangleScaledSeriesForce gap (r b) (r c) (r 2) p q') n := by
    let hFirst := hp.mul (hInv b)
    exact hAdd ((hNeg (hAdd hFirst hFirst)).sub (hq.mul (hInv c)))
      (true_triangle_shifted_series_regular (3 * gap) ((hq.sub hp).mul (hInv 2)))
  have hOrder (L : ℕ) (hL : 0 < L) (g : F⟦X⟧) (hg : RegularPowerSeriesCoefficients f g n) :
      coeff F (n + 1) (X ^ L * g) ∈ f.range := by
    rw [coeff_X_pow_mul']
    split_ifs with he
    · exact hg _ (by omega)
    · exact f.range.zero_mem
  intro i
  fin_cases i
  · exact hOrder j hj _ (hScaled 0 1 _ _ hShiftP (hLower 1))
  · exact hOrder δ hδ _ (hScaled 1 0 _ _ (hLower 1) hShiftP)
  · exact hOrder δ hδ _ (hScaled 0 1 _ _ (hLower 2) hShiftQ)
  · exact hOrder j hj _ (hScaled 1 0 _ _ hShiftQ (hLower 2))

/-- The exterior acceleration is absent through the coefficient degree
needed for the first true-separation correction in the potential. -/
theorem finite_true_triangle_exterior_force_delay {F : Type*} [Field F]
    (m s t e d : ℕ) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (he : e ≤ 2 * (s - t)) (hd : d ≤ 2 * s) (exterior : F⟦X⟧) :
    (X : F⟦X⟧) ^ (s + e + 1) ∣ X ^ (2 * m - d) * exterior := by
  exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

set_option maxHeartbeats 6500000 in
/-- At a selected exterior place, the timed divided equations keep
the internal coefficients regular through the order needed to detect
the pole in the weighted potential. -/
theorem finite_true_triangle_timed_exterior_pole_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (p : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (p + 1 : ℕ)) * algebraMap A F (v : A))
    (m s t e : ℕ) (hst : t < s) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (he : e ≤ 2 * (s - t)) (τ : Aˣ)
    (q v exteriorForce : Fin 4 → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquareP : (r 0) ^ 2 = q 0 * q 2) (hSquareH : (r 1) ^ 2 = q 1 * q 3)
    (hSquareR : (r 2) ^ 2 =
      (q 1 - X ^ (2 * (s - t)) * q 0) * (X ^ (2 * (s - t)) * q 3 - q 2))
    (hτ : coeff F 0 (v 1) = algebraMap A F (τ : A))
    (exteriorPotential : F⟦X⟧) (U : A)
    (hPole : coeff F e exteriorPotential ∉ (algebraMap A F).range) :
    let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
    let n : Fin 3 → ℕ := ![s, s, t]
    let force := trueTriangleDividedSeriesForce (s - t) (2 * m - (3 * s + 2 * (s - t))) (2 * m - 3 * s) q r
    let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
    (∀ i, (X : F⟦X⟧) ^ (s + e + 1) ∣ v 1 * E (q i) - v i) →
    (∀ i, (X : F⟦X⟧) ^ (s + e + 1) ∣
      v 1 * E (v i) - (force i + X ^ (2 * m - d i) * exteriorForce i)) →
    (X : F⟦X⟧) ^ (s + e + 1) ∣
      (∑ i, X ^ (s - n i) * (r i)⁻¹) + X ^ s * exteriorPotential -
        X ^ s * C F (algebraMap A F U) → False := by
  intro d n force E hPosition hAcceleration hPotential
  let f := algebraMap A F
  let χ : Fin 4 → A := ![0, 1, 0, 0]
  have hRate (n : ℕ) : (∑ i, f (χ i) * coeff F n (v i)) = coeff F n (v 1) := by
    rw [Fin.sum_univ_four]
    change f 0 * coeff F n (v 0) + f 1 * coeff F n (v 1) +
      f 0 * coeff F n (v 2) + f 0 * coeff F n (v 3) = coeff F n (v 1)
    simp
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hDelay (i : Fin 4) : (X : F⟦X⟧) ^ (s + e + 1) ∣ X ^ (2 * m - d i) * exteriorForce i := by
    apply finite_true_triangle_exterior_force_delay m s t e (d i) hTime he
    fin_cases i
    · change 2 * (s - t) ≤ 2 * s
      omega
    · exact Nat.zero_le _
    · change 2 * t ≤ 2 * s
      omega
    · exact le_rfl
  have hAccelerate (i : Fin 4) : (X : F⟦X⟧) ^ (s + e + 1) ∣
      v 1 * E (v i) - (force i + C F (0 : F) * X ^ (s + e)) := by
    rw [map_zero, zero_mul, add_zero]
    have h := dvd_add (hAcceleration i) (hDelay i)
    convert h using 1
    ring
  have hRegular : ∀ n, n ≤ s + e → ∀ i, coeff F n (q i) ∈ f.range := by
    apply timed_coefficients_regular_of_pole_step D hz p hPoleStep τ (s + e) q v force (v 1) χ hRate
      hLeading hV₀ hDP₀ hDV₀ _ (fun _ => 0) (by simp) hτ hPosition hAccelerate
    intro j _ hLower
    have hCoefficients := finite_true_triangle_delayed_force_coefficient_regular f hTwo
      (s - t) (2 * m - (3 * s + 2 * (s - t))) (2 * m - 3 * s) j (by omega) (by omega)
      q r u hUnits hSquareP hSquareH hSquareR hLower
    choose g hg using hCoefficients
    exact ⟨fun _ _ => 0, g, fun i => by simpa using (hg i).symm⟩
  exact finite_true_triangle_weighted_potential_pole_false f hTwo s t e hst.le
    (q 0) (q 2) (q 1) (q 3) r u (fun n hn => hRegular n hn 0) (fun n hn => hRegular n hn 2)
    (fun n hn => hRegular n hn 1) (fun n hn => hRegular n hn 3)
    hUnits hSquareP hSquareH hSquareR exteriorPotential U hPole hPotential

end SaariVerification
