import SaariVerification.FiniteTriangleCoefficientExclusion
import SaariVerification.FiniteTriangleHorizontalSeries
import SaariVerification.TransverseFirstOrderDynamics

/-!
The variable-time triangle coefficients form a transverse
position and velocity recurrence at the selected exterior place.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

set_option maxHeartbeats 4400000 in
/-- The timed coefficient recurrence gives regular positions and, below
the final degree, regular velocities and time derivatives. -/
theorem timed_position_velocity_coefficients_regular_of_pole_step {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (τ : Aˣ) (N : ℕ) (q v force : ι → F⟦X⟧) (rate : F⟦X⟧) (χ : ι → A)
    (hRate : ∀ n, (∑ j, algebraMap A F (χ j) * coeff F n (v j)) = coeff F n rate)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hForce : ∀ n, n < N →
      (∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (q i) n) →
      ∃ (M : ι → ι → A) (g : ι → A), ∀ i, coeff F (n + 1) (force i) =
        (∑ j, algebraMap A F (M i j) * coeff F (n + 1) (q j)) + algebraMap A F (g i))
    (a : ι → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * a i ∈ (algebraMap A F).range)
    (hτ : coeff F 0 rate = algebraMap A F (τ : A))
    (hPosition : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (q i) - v i)
    (hAcceleration : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (force i + C F (a i) * X ^ N)) :
    ∀ n, n ≤ N → ∀ i, coeff F n (q i) ∈ (algebraMap A F).range ∧
      (n < N → coeff F n (v i) ∈ (algebraMap A F).range ∧
        D (coeff F n (q i)) ∈ (algebraMap A F).range ∧
        D (coeff F n (v i)) ∈ (algebraMap A F).range) := by
  classical
  let I := ι
  let f := algebraMap A F
  have hRate' (n : ℕ) : (∑ j, f (χ j) * coeff F n (v j)) = coeff F n rate := hRate n
  let δ : Derivation k F F := (f (τ : A))⁻¹ • D
  have hτ₀ : f (τ : A) ≠ 0 := (τ.map f.toMonoidHom).ne_zero
  have hPhysical (x : F) : f (τ : A) * δ x = D x := by
    change f (τ : A) * ((f (τ : A))⁻¹ * D x) = D x
    rw [← mul_assoc, mul_inv_cancel₀ hτ₀, one_mul]
  have hNormalized (x : F) (hx : D x ∈ f.range) : δ x ∈ f.range := by
    have hInv : (f (τ : A))⁻¹ ∈ f.range := ⟨(↑τ⁻¹ : A), map_units_inv f τ⟩
    exact f.range.mul_mem hInv hx
  have hPD (i : I) : δ (coeff F 0 (q i)) ∈ f.range := hNormalized _ (hDP₀ i)
  have hVD (i : I) : δ (coeff F 0 (v i)) ∈ f.range := hNormalized _ (hDV₀ i)
  choose pD hpD using hPD
  choose vD hvD using hVD
  let e (i j : I) : A := if i = j then 1 else 0
  have hSelector (c : I) (n : ℕ) : (∑ j, f (e c j) * coeff F n (v j)) = coeff F n (v c) := by
    rw [Finset.sum_eq_single c]
    · simp [e]
    · intro j _ hj
      simp [e, Ne.symm hj]
    · simp
  let PP : I → I → A := fun _ _ => 0
  let PV (i j : I) : A := e i j - pD i * χ j
  let VV (i j : I) : A := -(vD i * χ j)
  have hPV (i : I) (n : ℕ) :
      (∑ j, f (PV i j) * coeff F n (v j)) =
        coeff F n (v i) - δ (coeff F 0 (q i)) * coeff F n rate := by
    rw [← hpD, ← hRate', Finset.mul_sum, ← hSelector i n, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [PV, map_sub, map_mul, sub_mul, mul_assoc]
  have hVV (i : I) (n : ℕ) :
      (∑ j, f (VV i j) * coeff F n (v j)) = -(δ (coeff F 0 (v i)) * coeff F n rate) := by
    rw [← hvD, ← hRate', Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [VV, map_neg, map_mul, neg_mul, mul_assoc]
  refine transverse_position_velocity_recurrence_of_pole_step D hz m hPoleStep N
    (fun n i => coeff F n (q i)) (fun n i => coeff F n (v i)) a hExterior hLeading hV₀ hDP₀ hDV₀ ?_
  intro j hj hJN hLower
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hRange (t : ℕ) (ht : t < n + 1) : coeff F t rate ∈ f.range := by
    rw [← hRate']
    exact f.range.sum_mem (fun i _ => f.range.mul_mem ⟨χ i, rfl⟩ (hLower t ht i).2.1)
  let conv (c : I → F⟦X⟧) (i : I) :=
    ∑ j ∈ Finset.range n, coeff F (j + 1) rate * δ (coeff F (n - j) (c i))
  have hConv (c : I → F⟦X⟧)
      (hc : ∀ t, t < n + 1 → ∀ i, D (coeff F t (c i)) ∈ f.range) (i : I) :
      conv c i ∈ f.range := by
    apply f.range.sum_mem
    intro t ht
    have ht' := Finset.mem_range.mp ht
    exact f.range.mul_mem (hRange (t + 1) (by omega)) (hNormalized _ (hc (n - t) (by omega) i))
  choose qL hqL using hConv q (fun j hj i => (hLower j hj i).2.2.1)
  choose vL hvL using hConv v (fun j hj i => (hLower j hj i).2.2.2)
  obtain ⟨M, g, hAffine⟩ := hForce n (by omega)
    (fun i j hj => (hLower j (by omega) i).1)
  refine ⟨PP, PV, M, VV, (fun i => -qL i), (fun i => g i - vL i), ?_, ?_⟩
  · intro i
    have he := power_series_timed_derivative_coefficient δ rate (q i) (v i) n (N + 1)
      (by omega) (hPosition i)
    change coeff F 0 rate * δ (coeff F (n + 1) (q i)) +
      coeff F (n + 1) rate * δ (coeff F 0 (q i)) + conv q i = coeff F (n + 1) (v i) at he
    rw [hτ, hPhysical, ← hqL] at he
    change D (coeff F (n + 1) (q i)) = (∑ j, f (PP i j) * coeff F (n + 1) (q j)) +
      ((∑ j, f (PV i j) * coeff F (n + 1) (v j)) + f (-qL i))
    rw [hPV i (n + 1), map_neg f]
    simp only [PP, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
    linear_combination he
  · intro i
    have he := power_series_timed_derivative_coefficient δ rate (v i)
      (force i + C F (a i) * X ^ N) n (N + 1)
      (by omega) (hAcceleration i)
    change coeff F 0 rate * δ (coeff F (n + 1) (v i)) +
      coeff F (n + 1) rate * δ (coeff F 0 (v i)) + conv v i =
        coeff F (n + 1) (force i + C F (a i) * X ^ N) at he
    rw [hτ, hPhysical, ← hvL, map_add, hAffine, coeff_C_mul_X_pow] at he
    change D (coeff F (n + 1) (v i)) = (∑ j, f (M i j) * coeff F (n + 1) (q j)) +
      ((∑ j, f (VV i j) * coeff F (n + 1) (v j)) +
        (f (g i - vL i) + if n + 1 = N then a i else 0))
    rw [hVV i (n + 1), map_sub f]
    linear_combination he
set_option maxHeartbeats 4400000 in
/-- A timed position and velocity system has regular position coefficients
when each new force coefficient is affine in the positions of the same
degree and has regular lower-degree terms. -/
theorem timed_coefficients_regular_of_pole_step {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (τ : Aˣ) (N : ℕ) (q v force : ι → F⟦X⟧) (rate : F⟦X⟧) (χ : ι → A)
    (hRate : ∀ n, (∑ j, algebraMap A F (χ j) * coeff F n (v j)) = coeff F n rate)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hForce : ∀ n, n < N →
      (∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (q i) n) →
      ∃ (M : ι → ι → A) (g : ι → A), ∀ i, coeff F (n + 1) (force i) =
        (∑ j, algebraMap A F (M i j) * coeff F (n + 1) (q j)) + algebraMap A F (g i))
    (a : ι → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * a i ∈ (algebraMap A F).range)
    (hτ : coeff F 0 rate = algebraMap A F (τ : A))
    (hPosition : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (q i) - v i)
    (hAcceleration : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (force i + C F (a i) * X ^ N)) :
    ∀ n, n ≤ N → ∀ i, coeff F n (q i) ∈ (algebraMap A F).range := by
  intro n hn i
  exact (timed_position_velocity_coefficients_regular_of_pole_step D hz m hPoleStep τ N q v force rate χ
    hRate hLeading hV₀ hDP₀ hDV₀ hForce a hExterior hτ hPosition hAcceleration n hn i).1


set_option maxHeartbeats 3700000 in
/-- The timed divided equations with an internal force delay give regular positions through the first
exterior degree under a fixed derivative order rule at poles. The edge velocity in the time factor contributes only
linear terms in the new velocity coefficients. -/
theorem delayed_triangle_timed_coefficients_regular_of_pole_step {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (τ : Aˣ) (L N : ℕ) (q v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (b i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * a i ∈ (algebraMap A F).range)
    (hτ : coeff F 0 (v (.inl 1) - v (.inl 0)) = algebraMap A F (τ : A))
    (hPosition : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (q i) - v i)
    (hAcceleration : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (v i) -
        (X ^ L * trianglePowerSeriesForce b q i + C F (a i) * X ^ N)) :
    ∀ n, n ≤ N → ∀ i, coeff F n (q i) ∈ (algebraMap A F).range := by
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  classical
  let I := Fin 3 ⊕ Fin 3
  let f := algebraMap A F
  let select (i j : I) : A := if j = i then 1 else 0
  let χ (j : I) : A := select (.inl 1) j - select (.inl 0) j
  have hSelect (i : I) (n : ℕ) : (∑ j, f (select i j) * coeff F n (v j)) = coeff F n (v i) := by
    rw [Finset.sum_eq_single i]
    · simp [select]
    · intro j _ hj
      simp [select, hj]
    · simp
  have hRate (n : ℕ) : (∑ j, f (χ j) * coeff F n (v j)) = coeff F n (v (.inl 1) - v (.inl 0)) := by
    simp only [χ, map_sub, sub_mul, Finset.sum_sub_distrib, hSelect]
  apply timed_coefficients_regular_of_pole_step D hz m hPoleStep τ N q v
    (fun i => X ^ L * trianglePowerSeriesForce b q i) (v (.inl 1) - v (.inl 0)) χ hRate
    hLeading hV₀ hDP₀ hDV₀ _ a hExterior hτ hPosition hAcceleration
  intro n _ hLower
  exact delayed_triangle_force_coefficient_affine hTwo q b u hUnits hSquare L n hLower

set_option maxHeartbeats 3700000 in
/-- The timed divided equations with an internal force delay give regular positions through the first
exterior degree. The edge velocity in the time factor contributes only
linear terms in the new velocity coefficients. -/
theorem delayed_triangle_timed_coefficients_regular {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {s : A} (hs : IsUnit s) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F s)
    (τ : Aˣ) (L N : ℕ) (q v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (b i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * a i ∈ (algebraMap A F).range)
    (hτ : coeff F 0 (v (.inl 1) - v (.inl 0)) = algebraMap A F (τ : A))
    (hPosition : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (q i) - v i)
    (hAcceleration : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (v i) -
        (X ^ L * trianglePowerSeriesForce b q i + C F (a i) * X ^ N)) :
    ∀ n, n ≤ N → ∀ i, coeff F n (q i) ∈ (algebraMap A F).range := by
  have hZ : algebraMap A F z ≠ 0 :=
    (map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A :=
    hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton z)
  exact delayed_triangle_timed_coefficients_regular_of_pole_step D hz m
    (fun j hj u => scaled_transverse_derivation_uniformizer_term D hZ hzM m hRegular hs hTransverse
      u (ne_of_lt hj)) τ L N q v b u hLeading hV₀ hDP₀ hDV₀ hUnits hSquare a hExterior hτ
    hPosition hAcceleration

set_option maxHeartbeats 3700000 in
/-- The timed divided equations give regular positions through the first
exterior degree. The edge velocity in the time factor contributes only
linear terms in the new velocity coefficients. -/
theorem critical_triangle_timed_coefficients_regular {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {s : A} (hs : IsUnit s) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F s)
    (τ : Aˣ) (N : ℕ) (q v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (b i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * a i ∈ (algebraMap A F).range)
    (hτ : coeff F 0 (v (.inl 1) - v (.inl 0)) = algebraMap A F (τ : A))
    (hPosition : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (q i) - v i)
    (hAcceleration : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (v i) -
        (trianglePowerSeriesForce b q i + C F (a i) * X ^ N)) :
    ∀ n, n ≤ N → ∀ i, coeff F n (q i) ∈ (algebraMap A F).range := by
  apply delayed_triangle_timed_coefficients_regular D hz m hRegular hs hTransverse τ 0 N q v b u
    hLeading hV₀ hDP₀ hDV₀ hUnits hSquare a hExterior hτ hPosition
  simpa only [pow_zero, one_mul] using hAcceleration


set_option maxHeartbeats 1700000 in
/-- The timed divided system over a given exterior place is inconsistent
once physical differentiation has the prescribed order at poles. -/
theorem triangle_timed_system_false_at_pole {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (τ : Aˣ) (L N : ℕ) (q v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, coeff F 0 (v i) ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (coeff F 0 (q i)) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (coeff F 0 (v i)) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (b i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * a i ∈ (algebraMap A F).range)
    (hτ : coeff F 0 (v (.inl 1) - v (.inl 0)) = algebraMap A F (τ : A))
    (hPosition : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (q i) - v i)
    (hAcceleration : let E := powerSeriesCoefficientDerivation ((algebraMap A F (τ : A))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) * E (v i) -
        (X ^ L * trianglePowerSeriesForce b q i + C F (a i) * X ^ N))
    (U : A) (Uext : F) (hPole : Uext ∉ (algebraMap A F).range)
    (hBalance : (∑ i, coeff F N ((b i)⁻¹)) + Uext = algebraMap A F U) : False := by
  have hPositions := delayed_triangle_timed_coefficients_regular_of_pole_step D hz m hPoleStep τ
    L N q v b u hLeading hV₀ hDP₀ hDV₀ hUnits hSquare a hExterior hτ hPosition hAcceleration
  exact critical_triangle_no_cancellation_of_regular_positions (k := k) N q b u
    (fun i n hn => hPositions n hn i) hUnits hSquare U Uext hPole hBalance

end SaariVerification
