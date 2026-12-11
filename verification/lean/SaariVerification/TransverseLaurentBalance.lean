import SaariVerification.TransverseTaylorLaurent

namespace SaariVerification

noncomputable section

open HahnSeries Finset
open scoped LaurentSeries PowerSeries

/-- At the sum of two lower support bounds, only the two boundary
coefficients can contribute to the product. -/
theorem laurent_mul_coeffs_at_lower_bounds {K : Type*} [CommRing K] {f g : K⸨X⸩} {p q : ℤ}
    (hf : ∀ i < p, f.coeff i = 0) (hg : ∀ i < q, g.coeff i = 0) :
    (∀ i < p + q, (f * g).coeff i = 0) ∧
      (f * g).coeff (p + q) = f.coeff p * g.coeff q := by
  have hBound {n : ℤ} {a : ℤ × ℤ}
      (ha : a ∈ addAntidiagonal f.isPWO_support g.isPWO_support n) :
      p ≤ a.1 ∧ q ≤ a.2 ∧ a.1 + a.2 = n := by
    have h := mem_addAntidiagonal.mp ha
    exact ⟨le_of_not_gt (fun hi => ((mem_support f a.1).mp h.1) (hf _ hi)),
      le_of_not_gt (fun hi => ((mem_support g a.2).mp h.2.1) (hg _ hi)), h.2.2⟩
  constructor
  · intro n hn
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨h₁, h₂, h₃⟩ := hBound ha
    omega
  · rw [coeff_mul]
    by_cases hp : (p, q) ∈ addAntidiagonal f.isPWO_support g.isPWO_support (p + q)
    · apply Finset.sum_eq_single_of_mem (p, q) hp
      intro a ha hne
      obtain ⟨h₁, h₂, h₃⟩ := hBound ha
      exact (hne (Prod.ext (by omega) (by omega))).elim
    · have hz : f.coeff p * g.coeff q = 0 := by
        by_contra h
        exact hp (mem_addAntidiagonal.mpr ⟨(mem_support f p).mpr (left_ne_zero_of_mul h),
          (mem_support g q).mpr (right_ne_zero_of_mul h), rfl⟩)
      rw [hz]
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨h₁, h₂, h₃⟩ := hBound ha
      exact (hp ((Prod.ext (by omega) (by omega) : a = (p, q)) ▸ ha)).elim

/-- A transverse time derivative shifts the lower support bound by
the time-factor order and multiplies the boundary coefficient by its exponent. -/
theorem transverse_laurent_velocity_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K] {c x : K⸨X⸩} {s p : ℤ}
    (hc : ∀ i < -s, c.coeff i = 0) (hx : ∀ i < p, x.coeff i = 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    (∀ i < p - s, (D x).coeff i = 0) ∧
      (D x).coeff (p - s) = c.coeff (-s) * (p : K) * x.coeff p := by
  intro D
  let E := laurentEulerWithCoefficients (0 : Derivation k K K)
  have he (i : ℤ) : (E x).coeff i = (i : K) * x.coeff i := by
    simp only [E, laurentEulerWithCoefficients_coeff, Derivation.zero_apply, add_zero]
  have hEx (i : ℤ) (hi : i < p) : (E x).coeff i = 0 := by rw [he, hx i hi, mul_zero]
  obtain ⟨hBelow, hLead⟩ := laurent_mul_coeffs_at_lower_bounds hc hEx
  have hEq : p - s = -s + p := by omega
  refine ⟨fun i hi => hBelow i (hEq ▸ hi), ?_⟩
  change (c * E x).coeff (p - s) = _
  rw [hEq, hLead, he, mul_assoc]

/-- This coefficient formula includes both possible cancellations:
the constant term of a position and the leading term linear in physical time. -/
theorem transverse_laurent_acceleration_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K] {c x : K⸨X⸩} {s p : ℤ}
    (hc : ∀ i < -s, c.coeff i = 0) (hx : ∀ i < p, x.coeff i = 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    (∀ i < p - 2 * s, (D (D x)).coeff i = 0) ∧
      (D (D x)).coeff (p - 2 * s) =
        (c.coeff (-s)) ^ 2 * (p : K) * ((p : K) - (s : K)) * x.coeff p := by
  intro D
  obtain ⟨hBelow, hLead⟩ := transverse_laurent_velocity_coeff (k := k) hc hx
  obtain ⟨hBelow', hLead'⟩ := transverse_laurent_velocity_coeff (k := k) hc hBelow
  have hEq : p - 2 * s = (p - s) - s := by omega
  refine ⟨fun i hi => hBelow' i (hEq ▸ hi), ?_⟩
  rw [hEq, hLead', hLead, Int.cast_sub]
  ring

/-- The acceleration of a regular position has no term at or below
twice the pole order of the transverse time factor. -/
theorem transverse_laurent_regular_acceleration_bound {k K : Type*}
    [Field k] [Field K] [Algebra k K] {c : K⸨X⸩} {s : ℤ}
    (hc : ∀ i < -s, c.coeff i = 0) (x : K⟦X⟧) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    ∀ i ≤ -2 * s, (D (D (x : K⸨X⸩))).coeff i = 0 := by
  intro D
  let y : K⸨X⸩ := x
  let c₀ : K⸨X⸩ := HahnSeries.single 0 (y.coeff 0)
  let x₀ := y - c₀
  have hx₀ (i : ℤ) (hi : i < 1) : x₀.coeff i = 0 := by
    by_cases he : i = 0
    · subst i
      simp [x₀, c₀]
    have hn : i < 0 := by omega
    rw [show x₀ = y - c₀ from rfl, coeff_sub]
    have h₀ : c₀.coeff i = 0 := HahnSeries.coeff_single_of_ne he
    rw [h₀]
    change ((HahnSeries.ofPowerSeries ℤ K x).coeff i - 0) = 0
    rw [sub_zero, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
    rintro ⟨n, hn'⟩
    exact (not_le_of_gt hn) (hn' ▸ Int.natCast_nonneg n)
  have hConst : D c₀ = 0 := by
    rw [scaledLaurentEuler_apply]
    suffices h : laurentEulerWithCoefficients (0 : Derivation k K K) c₀ = 0 by rw [h, mul_zero]
    ext i
    rw [laurentEulerWithCoefficients_coeff, Derivation.zero_apply, add_zero, coeff_zero]
    by_cases hi : i = 0
    · rw [hi, Int.cast_zero, zero_mul]
    · have h₀ : c₀.coeff i = 0 := HahnSeries.coeff_single_of_ne hi
      rw [h₀, mul_zero]
  have hD : D x₀ = D (x : K⸨X⸩) := by
    change D (y - c₀) = D y
    rw [map_sub, hConst, sub_zero]
  intro i hi
  rw [← hD]
  exact (transverse_laurent_acceleration_coeff (k := k) hc hx₀).1 i (by omega)

end

end SaariVerification
