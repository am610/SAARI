import SaariVerification.AdjacentSquareRootDerivative
import SaariVerification.AdjacentTangentialLowerOrder
import SaariVerification.BiquadraticIndependent
import SaariVerification.DerivativeSquareRootClass

/-!
The higher-order equation cannot match the single-square-root
terms of either surviving adjacent shape.
-/
namespace SaariVerification

set_option maxHeartbeats 4200000 in
/-- When both single-square-root classes occur with nonzero constant
    coefficients in the normalized exterior expression, its third derivative
    cannot be a combination of the rational and product square-root classes. -/
theorem adjacent_higher_scaled_square_root_terms_incompatible {k K F : Type*}
    [CommRing k] [Field K] [CharZero K] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (f : K →+* F) (T M N : K)
    (hStable : ∀ a : K, D (f a) ∈ f.range) (hDT : D (f T) = 1)
    (hM : M ≠ 0) (hN : N ≠ 0) (hDM : D (f M) = 0) (hDN : D (f N) = 0)
    (hT : ¬IsSquare (M * T)) (hT' : ¬IsSquare (N * (T - 1)))
    (hProduct : ¬IsSquare ((M * T) * (N * (T - 1))))
    (s t : F) (hs : s ^ 2 = f (M * T)) (ht : t ^ 2 = f (N * (T - 1)))
    (a b u v U V : K) (ha : a ≠ 0) (hDa : D (f a) = 0) (hDb : D (f b) = 0) :
    let x := f T
    let G := f u + f v * (s * t) + f a * ((x - 1) * x * s) + f b * (x * (x - 1) * t)
    D (D (D G)) ≠ f U + f V * (s * t) := by
  intro x G h
  have hOne : D (1 : F) = 0 := D.map_one_eq_zero
  have hMinusOne : D (-1 : F) = 0 := by rw [map_neg, hOne, neg_zero]
  have hDx : D x = 1 := hDT
  have hDx' : D (x - 1) = 1 := by rw [map_sub, hDx, hOne, sub_zero]
  have hs' : s ^ 2 = f M * x := by simpa only [map_mul, x] using hs
  have ht' : t ^ 2 = f N * (x - 1) := by simpa only [map_mul, map_sub, map_one, x] using ht
  have hM₀ : f M ≠ 0 := (map_ne_zero_iff f f.injective).mpr hM
  have hN₀ : f N ≠ 0 := (map_ne_zero_iff f f.injective).mpr hN
  let P := 3 * (5 * T + 1) / (8 * T ^ 2)
  let Q := 3 * (5 * (T - 1) - 1) / (8 * (T - 1) ^ 2)
  have hP : f P = 3 * (5 * x + 1) / (8 * x ^ 2) := by
    simp only [P, x, map_div₀, map_mul, map_pow, map_add, map_ofNat, map_one]
  have hQ : f Q = 3 * (5 * (x - 1) + (-1)) / (8 * (x - 1) ^ 2) := by
    simp only [Q, x, map_div₀, map_mul, map_pow, map_sub, map_ofNat, map_one, ← sub_eq_add_neg]
  obtain ⟨hP₀, hD₁⟩ :=
    adjacent_scaled_square_root_third_derivative D s x 1 (f M) hDx hOne hM₀ hDM hs'
  obtain ⟨_, hD₂⟩ :=
    adjacent_scaled_square_root_third_derivative D t (x - 1) (-1) (f N) hDx' hMinusOne hN₀ hDN ht'
  have hExpr : (x - 1 - (-1)) * (x - 1) * t = x * (x - 1) * t := by ring
  change D (D (D ((x - 1) * x * s))) = _ at hD₁
  change D (D (D ((x - 1 - (-1)) * (x - 1) * t))) = _ at hD₂
  rw [← hP] at hD₁ hP₀
  rw [← hQ, hExpr] at hD₂
  have hConst (c g : F) (hc : D c = 0) : D (D (D (c * g))) = c * D (D (D g)) := by
    rw [derivation_three_apply_mul, hc, D.map_zero, D.map_zero]
    ring
  have h₁ : D (D (D (f a * ((x - 1) * x * s)))) = f (a * P) * s := by
    rw [hConst _ _ hDa, hD₁, map_mul f a P]
    ring
  have h₂ : D (D (D (f b * (x * (x - 1) * t)))) = f (b * Q) * t := by
    rw [hConst _ _ hDb, hD₂, map_mul f b Q]
    ring
  have hRadicand : (M * T) * (N * (T - 1)) ≠ 0 := by
    intro hz
    exact hProduct ⟨0, by rw [hz, zero_mul]⟩
  have hS : (s * t) ^ 2 = f ((M * T) * (N * (T - 1))) := by
    rw [mul_pow, hs, ht, map_mul f (M * T) (N * (T - 1))]
  obtain ⟨v', hv'⟩ := derivation_preserves_square_root_class D f hStable _ _ hRadicand hS v 3
  have hV : D (D (D (f v * (s * t)))) = f v' * (s * t) := hv'
  obtain ⟨u₁, hu₁⟩ := hStable u
  obtain ⟨u₂, hu₂⟩ := hStable u₁
  obtain ⟨u₃, hu₃⟩ := hStable u₂
  have hU : D (D (D (f u))) = f u₃ := by
    have h₁ : f u₁ = D (f u) := hu₁
    have h₂ : f u₂ = D (f u₁) := hu₂
    have h₃ : f u₃ = D (f u₂) := hu₃
    rw [← h₁, ← h₂, ← h₃]
  simp only [G, map_add, hU, hV, h₁, h₂] at h
  have hRelation : f (u₃ - U) + f (a * P) * s +
      (f (b * Q) + f (v' - V) * s) * t = 0 := by
    simp only [map_sub]
    linear_combination h
  obtain ⟨_, hAP, _, _⟩ :=
    biquadratic_coefficients_eq_zero f (M * T) (N * (T - 1)) s t hT hT' hProduct hs ht
      (u₃ - U) (a * P) (b * Q) (v' - V) hRelation
  exact (mul_ne_zero ha (fun hZero => hP₀ (by rw [hZero, map_zero]))) hAP

/-- The square-root obstruction for unit leading coefficients. -/
theorem adjacent_higher_square_root_terms_incompatible {k K F : Type*}
    [CommRing k] [Field K] [CharZero K] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (f : K →+* F) (T : K)
    (hStable : ∀ a : K, D (f a) ∈ f.range) (hDT : D (f T) = 1)
    (hT : ¬IsSquare T) (hT' : ¬IsSquare (T - 1)) (hProduct : ¬IsSquare (T * (T - 1)))
    (s t : F) (hs : s ^ 2 = f T) (ht : t ^ 2 = f (T - 1))
    (a b u v U V : K) (ha : a ≠ 0) (hDa : D (f a) = 0) (hDb : D (f b) = 0) :
    let x := f T
    let G := f u + f v * (s * t) + f a * ((x - 1) * x * s) + f b * (x * (x - 1) * t)
    D (D (D G)) ≠ f U + f V * (s * t) := by
  have hOne : D (f 1) = 0 := by rw [map_one f, D.map_one_eq_zero]
  exact adjacent_higher_scaled_square_root_terms_incompatible D f T 1 1 hStable hDT
    one_ne_zero one_ne_zero hOne hOne
    (by simpa only [one_mul] using hT) (by simpa only [one_mul] using hT')
    (by simpa only [one_mul] using hProduct) s t
    (by simpa only [one_mul] using hs) (by simpa only [one_mul] using ht)
    a b u v U V ha hDa hDb

end SaariVerification
