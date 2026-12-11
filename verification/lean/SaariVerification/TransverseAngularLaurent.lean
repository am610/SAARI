import SaariVerification.TransverseLaurentBalance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

/-- The leading coefficient of the physical-time derivative in a
rotating circular coordinate is the sum of the frame and angular terms. -/
theorem transverse_angular_velocity_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K] {c ω x : K⸨X⸩} {p j : ℤ}
    (hc : ∀ i < j, c.coeff i = 0) (hω : ∀ i < j, ω.coeff i = 0)
    (hx : ∀ i < p, x.coeff i = 0) :
    let T (y : K⸨X⸩) := scaledLaurentEuler c (0 : Derivation k K K) y + ω * y
    (∀ i < p + j, (T x).coeff i = 0) ∧
      (T x).coeff (p + j) = ((p : K) * c.coeff j + ω.coeff j) * x.coeff p := by
  intro T
  obtain ⟨hd, hd₀⟩ := transverse_laurent_velocity_coeff (k := k) (s := -j)
    (by simpa only [neg_neg] using hc) hx
  obtain ⟨hProd, hProd₀⟩ := laurent_mul_coeffs_at_lower_bounds hω hx
  have h₁ : p - (-j) = p + j := by omega
  have h₂ : p + j = j + p := add_comm _ _
  simp only [h₁, neg_neg] at hd hd₀
  refine ⟨fun i hi => ?_, ?_⟩
  · change (scaledLaurentEuler c (0 : Derivation k K K) x + ω * x).coeff i = 0
    rw [HahnSeries.coeff_add, hd i hi, hProd i (h₂ ▸ hi), zero_add]
  · change (scaledLaurentEuler c (0 : Derivation k K K) x + ω * x).coeff (p + j) = _
    rw [HahnSeries.coeff_add, hd₀, show (ω * x).coeff (p + j) = _ from h₂.symm ▸ hProd₀]
    ring

/-- The two angular acceleration factors apply both when the angular
term dominates and when it has the same order as the time factor. -/
theorem transverse_angular_acceleration_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K] {c ω x : K⸨X⸩} {p j : ℤ}
    (hc : ∀ i < j, c.coeff i = 0) (hω : ∀ i < j, ω.coeff i = 0)
    (hx : ∀ i < p, x.coeff i = 0) :
    let T (y : K⸨X⸩) := scaledLaurentEuler c (0 : Derivation k K K) y + ω * y
    (∀ i < p + 2 * j, (T (T x)).coeff i = 0) ∧
      (T (T x)).coeff (p + 2 * j) =
        (((p + j : ℤ) : K) * c.coeff j + ω.coeff j) *
          ((p : K) * c.coeff j + ω.coeff j) * x.coeff p := by
  intro T
  obtain ⟨hb, hv⟩ := transverse_angular_velocity_coeff (k := k) hc hω hx
  obtain ⟨hb', hv'⟩ := transverse_angular_velocity_coeff (k := k) hc hω hb
  have he : p + 2 * j = p + j + j := by omega
  refine ⟨fun i hi => hb' i (he ▸ hi), ?_⟩
  rw [he, hv', hv, mul_assoc]

end

end SaariVerification
