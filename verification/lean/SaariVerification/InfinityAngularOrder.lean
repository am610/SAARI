import SaariVerification.TransverseLaurentBalance

namespace SaariVerification

open scoped LaurentSeries

private theorem singular_angular_velocity_coeff {K : Type*} [Field K]
    (D : K⸨X⸩ → K⸨X⸩) (d b : ℤ) (hbd : b < d)
    (hD : ∀ (v : K⸨X⸩) (p : ℤ), (∀ i < p, v.coeff i = 0) →
      ∀ i < p + d, (D v).coeff i = 0)
    (ω : K⸨X⸩) (hω : ∀ i < b, ω.coeff i = 0)
    (x : K⸨X⸩) (p : ℤ) (hx : ∀ i < p, x.coeff i = 0) :
    let T (v : K⸨X⸩) := D v + ω * v
    (∀ i < p + b, (T x).coeff i = 0) ∧
      (T x).coeff (p + b) = ω.coeff b * x.coeff p := by
  intro T
  obtain ⟨hb, hLead⟩ := laurent_mul_coeffs_at_lower_bounds hω hx
  constructor
  · intro i hi
    change (D x + ω * x).coeff i = 0
    rw [HahnSeries.coeff_add, hD x p hx i (by omega), hb i (by omega), zero_add]
  · change (D x + ω * x).coeff (p + b) = ω.coeff b * x.coeff p
    rw [HahnSeries.coeff_add, hD x p hx (p + b) (by omega), zero_add, add_comm p b, hLead]

/-- An angular term more singular than the time derivation contributes
its square as the leading circular acceleration multiplier. -/
theorem singular_angular_acceleration_coeff {K : Type*} [Field K]
    (D : K⸨X⸩ → K⸨X⸩) (d b : ℤ) (hbd : b < d)
    (hD : ∀ (v : K⸨X⸩) (p : ℤ), (∀ i < p, v.coeff i = 0) →
      ∀ i < p + d, (D v).coeff i = 0)
    (ω : K⸨X⸩) (hω : ∀ i < b, ω.coeff i = 0)
    (x : K⸨X⸩) (p : ℤ) (hx : ∀ i < p, x.coeff i = 0) :
    let T (v : K⸨X⸩) := D v + ω * v
    (∀ i < p + 2 * b, (T (T x)).coeff i = 0) ∧
      (T (T x)).coeff (p + 2 * b) = ω.coeff b ^ 2 * x.coeff p := by
  intro T
  obtain ⟨hb, hLead⟩ := singular_angular_velocity_coeff D d b hbd hD ω hω x p hx
  obtain ⟨hb', hLead'⟩ := singular_angular_velocity_coeff D d b hbd hD ω hω (T x) (p + b) hb
  have he : p + 2 * b = p + b + b := by omega
  refine ⟨fun i hi => hb' i (he ▸ hi), ?_⟩
  rw [he, hLead', hLead, pow_two, mul_assoc]

/-- A strong relative force and a weak force on another nonzero circular
coordinate exclude an angular pole more singular than the time derivation. -/
theorem singular_angular_order_false_of_force_bounds {K : Type*} [Field K]
    (D : K⸨X⸩ → K⸨X⸩) (d b : ℤ) (hbd : b < d)
    (hD : ∀ (v : K⸨X⸩) (p : ℤ), (∀ i < p, v.coeff i = 0) →
      ∀ i < p + d, (D v).coeff i = 0)
    (ω : K⸨X⸩) (hω : ∀ i < b, ω.coeff i = 0) (hω₀ : ω.coeff b ≠ 0)
    (x y fx fy : K⸨X⸩) (p q s : ℤ) (hs : 0 < s)
    (hx : ∀ i < p, x.coeff i = 0) (hx₀ : x.coeff p ≠ 0)
    (hy : ∀ i < q, y.coeff i = 0) (hy₀ : y.coeff q ≠ 0)
    (hfx : ∀ i < p - s, fx.coeff i = 0) (hfx₀ : fx.coeff (p - s) ≠ 0)
    (hfy : ∀ i < q, fy.coeff i = 0) :
    let T (v : K⸨X⸩) := D v + ω * v
    T (T x) = fx → T (T y) = fy → False := by
  intro T hAx hAy
  obtain ⟨hX, hX₀⟩ := singular_angular_acceleration_coeff D d b hbd hD ω hω x p hx
  obtain ⟨_, hY₀⟩ := singular_angular_acceleration_coeff D d b hbd hD ω hω y q hy
  change (∀ i < p + 2 * b, (T (T x)).coeff i = 0) at hX
  change (T (T x)).coeff (p + 2 * b) = _ at hX₀
  change (T (T y)).coeff (q + 2 * b) = _ at hY₀
  rw [hAx] at hX hX₀
  rw [hAy] at hY₀
  have h₁ : p + 2 * b ≤ p - s := le_of_not_gt (fun h => hfx₀ (hX _ h))
  have h₂ : p - s ≤ p + 2 * b := by
    apply le_of_not_gt
    intro h
    exact (mul_ne_zero (pow_ne_zero _ hω₀) hx₀) (hX₀.symm.trans (hfx _ h))
  exact (mul_ne_zero (pow_ne_zero _ hω₀) hy₀) (hY₀.symm.trans (hfy _ (by omega)))

end SaariVerification
