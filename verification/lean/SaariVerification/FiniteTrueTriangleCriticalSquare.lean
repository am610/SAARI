import SaariVerification.AdjacentTangentialDynamics
import SaariVerification.DerivativeSquareRootClass

namespace SaariVerification

/-- At the length-order gap, the critical force identity forces the
third divided square to be a square in the differential base field. -/
theorem finite_true_triangle_critical_requires_square {k K F : Type*}
    [Field k] [Field K] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (f : K →+* F) (hStable : ∀ x : K, D (f x) ∈ f.range)
    (E T : K) (hE : E ≠ 0) (hT : T ≠ 0)
    (β γ h b p : F) (hβ : β ^ 2 = f E) (hγ : γ ^ 2 = f (-T))
    (hTProduct : h * b = f T) (hEProduct : b * p = f E) (hVar : D h ≠ 0)
    (hAffineH : D (D h) = 0) (hAffineB : D (D b) = 0) (hAffineP : D (D p) = 0)
    (hCritical : D (D (D (2 * β ^ 3 / γ))) * β ^ 5 =
      4 * D (f T) * f E - 3 * f T * D (f E)) : IsSquare (-T) := by
  have hE₀ : f E ≠ 0 := (map_ne_zero_iff f f.injective).mpr hE
  have hβ₀ : β ≠ 0 := by
    intro he
    exact hE₀ (by rw [← hβ, he]; norm_num)
  have hγ₀ : γ ≠ 0 := by
    intro he
    exact (map_ne_zero_iff f f.injective).mpr (neg_ne_zero.mpr hT) (by rw [← hγ, he]; norm_num)
  have hₕ : h ≠ 0 := fun he => hVar (by rw [he, map_zero])
  have hᵦ : b ≠ 0 := by
    intro he
    exact hE₀ (by rw [← hEProduct, he, zero_mul])
  have hWCrit : 4 * D (f T) * f E - 3 * f T * D (f E) ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    rw [← hTProduct, ← hEProduct] at he'
    exact hVar (adjacent_tangential_lower_order_constants D h b b p hₕ hᵦ
      (by rwa [hEProduct]) hAffineH hAffineB hAffineB hAffineP he').1
  let c := 2 * β ^ 3 / γ
  let R := 4 * E ^ 3 / (-T)
  have hF4 : f (4 : K) ≠ 0 := by rw [map_ofNat]; norm_num
  have hR : R ≠ 0 := by
    dsimp only [R]
    exact div_ne_zero (mul_ne_zero (fun he => hF4 (by rw [he, map_zero])) (pow_ne_zero _ hE))
      (neg_ne_zero.mpr hT)
  have hc : c ^ 2 = f R := by
    rw [div_pow, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, hβ, hγ]
    simp only [R, map_div₀, map_mul, map_pow, map_ofNat]
    norm_num
  obtain ⟨u, hu⟩ := derivation_preserves_square_root_class D f hStable R c hR hc 1 3
  change D (D (D (f 1 * c))) = f u * c at hu
  simp only [map_one, one_mul] at hu
  obtain ⟨dT, hdT⟩ := hStable T
  obtain ⟨dE, hdE⟩ := hStable E
  let W := 4 * dT * E - 3 * T * dE
  have hW : f W = 4 * D (f T) * f E - 3 * f T * D (f E) := by
    simp only [W, map_sub, map_mul, map_ofNat, hdT, hdE]
  have hEq : f u * c * β ^ 5 = f W := by
    rw [hW, ← hCritical, ← hu]
  have hγW : γ * f W = f (2 * u * E ^ 4) := by
    rw [← hEq, map_mul, map_mul, map_ofNat, map_pow, ← hβ, ← pow_mul]
    dsimp only [c]
    field_simp [hγ₀]
    ring
  have hfW : f W ≠ 0 := hW.trans_ne hWCrit
  have hγbase : γ = f (2 * u * E ^ 4 / W) := by
    rw [map_div₀, eq_div_iff hfW, hγW]
  refine ⟨2 * u * E ^ 4 / W, f.injective ?_⟩
  rw [map_mul, ← hγbase, ← pow_two, hγ]

end SaariVerification
