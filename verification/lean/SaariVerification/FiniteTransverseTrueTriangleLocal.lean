import SaariVerification.FiniteTransverseTrueTriangleSeries
import SaariVerification.FiniteTrueTriangleAbsoluteForces

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

private theorem powerSeries_constantCoeff_opposite_of_residue {K : Type*} [Field K]
    (u v : K⟦X⟧) (he : IsLocalRing.residue K⟦X⟧ u = -IsLocalRing.residue K⟦X⟧ v) :
    PowerSeries.constantCoeff K v = -PowerSeries.constantCoeff K u := by
  classical
  have hR : IsLocalRing.residue K⟦X⟧ (v + u) = 0 := by rw [map_add, he, add_neg_cancel]
  have hn : ¬ IsUnit (v + u) := fun hu => ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu) hR
  have hy : PowerSeries.constantCoeff K (v + u) = 0 := by
    by_contra h
    exact hn (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  rw [map_add] at hy
  exact eq_neg_of_add_eq_zero_left hy

private theorem triangleRelativeNewtonForce_eq_inverse_cubes {F : Type*} [Field F]
    (p q r₀ r₁ r₂ e : F) :
    triangleRelativeNewtonForce p q r₀ r₁ r₂ e =
      -(p * r₀⁻¹ ^ 3 + p * r₀⁻¹ ^ 3) - q * r₁⁻¹ ^ 3 + (q - p) * r₂⁻¹ ^ 3 + e := by
  simp only [triangleRelativeNewtonForce, div_eq_mul_inv, inv_pow]
  ring

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 5200000 in
/-- No regular finite transverse Newtonian Laurent solution has an
isolated collision triangle with exactly one true coincidence. -/
theorem finite_transverse_true_triangle_powerSeries_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (r x y : Fin 3 → K⟦X⟧)
    (hR : ∀ i, r i ≠ 0) (hZero : ∀ i, IsLocalRing.residue K⟦X⟧ (r i) = 0)
    (hX₀ : IsLocalRing.residue K⟦X⟧ (x 0) = 0) (hX₁ : IsUnit (x 1)) (hX₂ : IsUnit (x 2))
    (hAddX : x 0 = x 1 - x 2) (hAddY : y 0 = y 1 - y 2)
    (hSq : ∀ i, x i * y i = r i ^ 2)
    (hPotential : (∑ i, (r i : K⸨X⸩)⁻¹) ∈ (HahnSeries.ofPowerSeries ℤ K).range)
    (eX eY eZ : K⟦X⟧) :
    let t₀ : K⸨X⸩ := HahnSeries.single 1 1
    let c₀ := t₀ ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)
    let D := scaledLaurentEuler c₀ (0 : Derivation k K K)
    let X (i : Fin 3) : K⸨X⸩ := x i
    let Y (i : Fin 3) : K⸨X⸩ := y i
    let R (i : Fin 3) : K⸨X⸩ := r i
    D (D (X 0)) = triangleRelativeNewtonForce (X 0) (X 1) (R 0) (R 1) (R 2) eX →
    D (D (Y 0)) = triangleRelativeNewtonForce (Y 0) (Y 1) (R 0) (R 1) (R 2) eY →
    D (D (Y 1)) = triangleRelativeNewtonForce (Y 1) (Y 0) (R 1) (R 0) (R 2) eZ → False := by
  intro t₀ c₀ D X Y R hFX hFY hFZ
  let A := K⟦X⟧
  let f : A →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K
  let w : A := PowerSeries.X
  have hw : Irreducible w := PowerSeries.X_irreducible
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hOrder (i : Fin 3) : ∃ n : ℕ, ∃ u : Aˣ, r i = w ^ n * (u : A) := by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hR i) hw
    exact ⟨n, u, hu.trans (mul_comm _ _)⟩
  choose n u hLength using hOrder
  have hPos (i : Fin 3) : 0 < n i := by
    by_contra! h
    have he : n i = 0 := by omega
    have hRes : IsLocalRing.residue A (u i : A) = 0 := by
      simpa only [hLength, he, pow_zero, one_mul] using hZero i
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit (u i : A)).mpr (u i).isUnit) hRes
  have hPot : (∑ i, (f (w ^ n i * (u i : A)))⁻¹) ∈ f.range := by
    simp only [← hLength]
    exact hPotential
  have hSquare (i : Fin 3) : x i * y i = (w ^ n i * (u i : A)) ^ 2 := by rw [← hLength, hSq]
  obtain ⟨t, ht, hts, hProfile, a, b, ha, hb⟩ := finite_true_triangle_orders f hf hw
    x y n u hPos hX₀ hX₁ hX₂ hAddY hSquare hPot
  rw [triangleRelativeNewtonForce_eq_inverse_cubes] at hFX hFY hFZ
  rcases hProfile with ⟨h1, h2, hOpp⟩ | ⟨h2, h1, hOpp⟩
  · have hR₀ := hLength 0
    have hR₁ := hLength 1
    have hR₂ := hLength 2
    rw [h1] at hR₁
    rw [h2] at hR₂
    have hUnit : (hX₁.unit : A) = x 1 := hX₁.unit_spec
    exact finite_transverse_true_triangle_powerSeries_false_of_orders (k := k)
      N (n 0) t hN ht hts c hX₁.unit (r 0) (r 1) (r 2) (x 0) (y 0) (y 1) eX eY eZ
      (u 0) (u 1) (u 2) a b hR₀ hR₁ hR₂ ha hb (powerSeries_constantCoeff_opposite_of_residue _ _ hOpp)
      (hSq 0) (by rw [hUnit, hSq 1]) (by simpa only [hUnit] using hFX) hFY hFZ
  · have hR₀ := hLength 0
    have hR₁ := hLength 2
    have hR₂ := hLength 1
    rw [h2] at hR₁
    rw [h1] at hR₂
    have hUnit : (hX₂.unit : A) = x 2 := hX₂.unit_spec
    let a' := -a
    let b' := -b
    have ha' : -x 0 = w ^ (2 * (n 0 - t)) * (a' : A) := by
      change -x 0 = w ^ (2 * (n 0 - t)) * (↑(-a) : A)
      rw [ha, Units.val_neg, mul_neg]
    have hb' : -y 0 = w ^ (2 * t) * (b' : A) := by
      change -y 0 = w ^ (2 * t) * (↑(-b) : A)
      rw [hb, Units.val_neg, mul_neg]
    have hX₂L : X 2 = X 1 - X 0 := by
      have he : x 2 = x 1 - x 0 := by rw [hAddX]; ring
      simpa only [map_sub f] using congrArg f he
    have hY₂L : Y 2 = Y 1 - Y 0 := by
      have he : y 2 = y 1 - y 0 := by rw [hAddY]; ring
      simpa only [map_sub f] using congrArg f he
    have hFX' : D (D (-X 0)) = -((-X 0) * (R 0)⁻¹ ^ 3 + (-X 0) * (R 0)⁻¹ ^ 3) -
        X 2 * (R 2)⁻¹ ^ 3 + (X 2 - -X 0) * (R 1)⁻¹ ^ 3 + (-(eX : K⸨X⸩)) := by
      rw [map_neg, map_neg, hFX, hX₂L]
      ring
    have hFY' : D (D (-Y 0)) = -((-Y 0) * (R 0)⁻¹ ^ 3 + (-Y 0) * (R 0)⁻¹ ^ 3) -
        Y 2 * (R 2)⁻¹ ^ 3 + (Y 2 - -Y 0) * (R 1)⁻¹ ^ 3 - (eY : K⸨X⸩) := by
      rw [map_neg, map_neg, hFY, hY₂L]
      ring
    have hFZ' : D (D (Y 2)) = -(Y 2 * (R 2)⁻¹ ^ 3 + Y 2 * (R 2)⁻¹ ^ 3) -
        (-Y 0) * (R 0)⁻¹ ^ 3 + ((-Y 0) - Y 2) * (R 1)⁻¹ ^ 3 + ((eZ : K⸨X⸩) - eY) := by
      rw [hY₂L, map_sub, map_sub, hFY, hFZ]
      ring
    refine finite_transverse_true_triangle_powerSeries_false_of_orders (k := k)
      N (n 0) t hN ht hts c hX₂.unit (r 0) (r 2) (r 1) (-x 0) (-y 0) (y 2) (-eX) (-eY) (eZ - eY)
      (u 0) (u 2) (u 1) a' b' hR₀ hR₁ hR₂ ha' hb' (powerSeries_constantCoeff_opposite_of_residue _ _ hOpp)
      (by rw [neg_mul_neg, hSq 0]) (by rw [hUnit, hSq 2]) ?_ ?_ ?_
    · simpa only [PowerSeries.coe_neg, hUnit] using hFX'
    · simpa only [PowerSeries.coe_neg, sub_eq_add_neg] using hFY'
    · simpa only [PowerSeries.coe_sub, PowerSeries.coe_neg] using hFZ'

end

end SaariVerification
