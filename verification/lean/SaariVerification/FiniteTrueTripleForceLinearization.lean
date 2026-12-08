import SaariVerification.PowerSeriesSupportedSubring
import SaariVerification.FiniteTriangleHorizontal

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

set_option maxHeartbeats 5400000 in
private theorem true_triple_edge_force_coeff {K : Type*} [Field K] [CharZero K]
    (n j : ℕ) (hj : ¬ n ∣ j) (u : K⟦X⟧ˣ) (p q : K⟦X⟧) (g : K)
    (hg : g ≠ 0) (hSq : (u : K⟦X⟧) ^ 2 = p * q)
    (hR : constantCoeff K q = g * constantCoeff K p)
    (hP : ∀ i < j, ¬ n ∣ i → coeff K i p = 0)
    (hQ : ∀ i < j, ¬ n ∣ i → coeff K i q = 0)
    (hU : ∀ i < j, ¬ n ∣ i → coeff K i (u : K⟦X⟧) = 0)
    (hInv : ∀ i < j, ¬ n ∣ i → coeff K i (↑u⁻¹ : K⟦X⟧) = 0) :
    let β := constantCoeff K (u : K⟦X⟧)
    coeff K j (p * (↑u⁻¹ : K⟦X⟧) ^ 3) =
      -(1 / 2 : K) * β⁻¹ ^ 3 * (coeff K j p + 3 * g⁻¹ * coeff K j q) := by
  intro β
  let ρ := constantCoeff K
  let v := (↑u⁻¹ : K⟦X⟧) ^ 3
  have hLower (i : ℕ) (hi : i < j) (hn : ¬ n ∣ i) : coeff K i v = 0 := by
    have he : (↑u⁻¹ : K⟦X⟧) ∈ supportedPowerSeriesThrough K n i := fun l hl => hInv l (hl.trans_lt hi)
    exact ((supportedPowerSeriesThrough K n i).pow_mem he 3) i le_rfl hn
  have hV := powerSeries_inverse_cube_coeff_of_nonmultiple n j hj u hU hInv
  change coeff K j v = -(3 / 2 : K) * β⁻¹ ^ 5 * coeff K j ((u : K⟦X⟧) ^ 2) at hV
  have hV₀ : ρ v = β⁻¹ ^ 3 := by
    change ρ ((↑u⁻¹ : K⟦X⟧) ^ 3) = _
    rw [map_pow ρ, map_units_inv]
  have hProd := congrArg ρ hSq
  change ρ ((u : K⟦X⟧) ^ 2) = ρ (p * q) at hProd
  rw [map_pow ρ, map_mul ρ] at hProd
  change β ^ 2 = ρ p * ρ q at hProd
  have hβ : β ≠ 0 := (u.map ρ.toMonoidHom).ne_zero
  have hProd' : (β⁻¹ ^ 5) * ρ p * ρ q = β⁻¹ ^ 3 := by
    rw [mul_assoc, ← hProd]
    calc
      β⁻¹ ^ 5 * β ^ 2 = β⁻¹ ^ 3 * (β⁻¹ * β) ^ 2 := by ring
      _ = β⁻¹ ^ 3 := by rw [inv_mul_cancel₀ hβ, one_pow, mul_one]
  have hProd'' : (β⁻¹ ^ 5) * ρ p ^ 2 = β⁻¹ ^ 3 * g⁻¹ := by
    apply mul_left_cancel₀ hg
    have hRatio : ρ q = g * ρ p := hR
    rw [hRatio] at hProd'
    rw [mul_left_comm g (β⁻¹ ^ 3), mul_inv_cancel₀ hg, mul_one]
    linear_combination hProd'
  change coeff K j (p * v) = _
  rw [powerSeries_coeff_product_endpoints_of_nonmultiple n j hj p v hP hLower, hV, hSq,
    powerSeries_coeff_product_endpoints_of_nonmultiple n j hj p q hP hQ]
  change ρ p * (-(3 / 2 : K) * β⁻¹ ^ 5 * (ρ p * coeff K j q + coeff K j p * ρ q)) + coeff K j p * ρ v = _
  rw [hV₀]
  linear_combination -(3 / 2 : K) * (coeff K j p * hProd' + coeff K j q * hProd'')

set_option maxHeartbeats 7300000 in
/-- The first unsupported internal force coefficient is the
linearization at the proportional leading columns of a true triple. -/
theorem true_triple_force_coeff_of_nonmultiple {K : Type*} [Field K] [CharZero K]
    (n j : ℕ) (hj : ¬ n ∣ j) (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (g : K) (hg : g ≠ 0)
    (hCenterX : ∑ i, x i = 0) (hCenterY : ∑ i, y i = 0)
    (hSquare : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i)
    (hProp : ∀ i, constantCoeff K (y i) = g * constantCoeff K (x i))
    (hX : ∀ i l, l < j → ¬ n ∣ l → coeff K l (x i) = 0)
    (hY : ∀ i l, l < j → ¬ n ∣ l → coeff K l (y i) = 0)
    (hU : ∀ i l, l < j → ¬ n ∣ l → coeff K l (u i : K⟦X⟧) = 0)
    (hInv : ∀ i l, l < j → ¬ n ∣ l → coeff K l (↑(u i)⁻¹ : K⟦X⟧) = 0) :
    let β (i : Fin 3) := constantCoeff K (u i : K⟦X⟧)
    (∀ i, β i ^ 3 = β 0 ^ 3) →
    ∀ i, coeff K j (triangleLiftedForce u x i) =
      (3 / 2 : K) * (β 0)⁻¹ ^ 3 * (coeff K j (x i) + 3 * g⁻¹ * coeff K j (y i)) := by
  intro β hCube i
  let A := K⟦X⟧
  let w (e : Fin 3) := (↑(u e)⁻¹ : A) ^ 3
  let C := coeff K j
  have hWeight (e : Fin 3) : (β e)⁻¹ ^ 3 = (β 0)⁻¹ ^ 3 := by rw [inv_pow, inv_pow, hCube e]
  have hEdge (e p q : Fin 3) (he : (u e : A) ^ 2 = (x p - x q) * (y p - y q)) :
      C ((x p - x q) * w e) =
        -(1 / 2 : K) * (β 0)⁻¹ ^ 3 * (C (x p) - C (x q) + 3 * g⁻¹ * (C (y p) - C (y q))) := by
    have h := true_triple_edge_force_coeff n j hj (u e) (x p - x q) (y p - y q) g hg he
      (by rw [map_sub, map_sub, hProp, hProp, mul_sub])
      (fun l hl hn => by rw [map_sub, hX p l hl hn, hX q l hl hn, sub_self])
      (fun l hl hn => by rw [map_sub, hY p l hl hn, hY q l hl hn, sub_self]) (hU e) (hInv e)
    change C ((x p - x q) * w e) = -(1 / 2 : K) * (β e)⁻¹ ^ 3 *
      (C (x p - x q) + 3 * g⁻¹ * C (y p - y q)) at h
    simpa only [hWeight, map_sub] using h
  have h₀ : (u 0 : A) ^ 2 = (x 1 - x 0) * (y 1 - y 0) := hSquare 0
  have h₁ : (u 1 : A) ^ 2 = (x 2 - x 1) * (y 2 - y 1) := hSquare 1
  have h₂ : (u 2 : A) ^ 2 = (x 0 - x 2) * (y 0 - y 2) := hSquare 2
  have hFlip (e p q : Fin 3) (he : (u e : A) ^ 2 = (x p - x q) * (y p - y q)) :
      (u e : A) ^ 2 = (x q - x p) * (y q - y p) := by rw [he]; ring
  have hCX := congrArg C hCenterX
  have hCY := congrArg C hCenterY
  simp only [map_sum C, map_zero C, Fin.sum_univ_three, map_add C] at hCX hCY
  let c := (β 0)⁻¹ ^ 3
  fin_cases i
  · change C ((x 1 - x 0) * w 0 + (x 2 - x 0) * w 2) =
      (3 / 2 : K) * c * (C (x 0) + 3 * g⁻¹ * C (y 0))
    rw [map_add C, hEdge 0 1 0 h₀, hEdge 2 2 0 (hFlip 2 0 2 h₂)]
    change _ = (3 / 2 : K) * (β 0)⁻¹ ^ 3 * _
    linear_combination -(1 / 2 : K) * (β 0)⁻¹ ^ 3 * (hCX + 3 * g⁻¹ * hCY)
  · change C ((x 0 - x 1) * w 0 + (x 2 - x 1) * w 1) =
      (3 / 2 : K) * c * (C (x 1) + 3 * g⁻¹ * C (y 1))
    rw [map_add C, hEdge 0 0 1 (hFlip 0 1 0 h₀), hEdge 1 2 1 h₁]
    change _ = (3 / 2 : K) * (β 0)⁻¹ ^ 3 * _
    linear_combination -(1 / 2 : K) * (β 0)⁻¹ ^ 3 * (hCX + 3 * g⁻¹ * hCY)
  · change C ((x 1 - x 2) * w 1 + (x 0 - x 2) * w 2) =
      (3 / 2 : K) * c * (C (x 2) + 3 * g⁻¹ * C (y 2))
    rw [map_add C, hEdge 1 1 2 (hFlip 1 2 1 h₁), hEdge 2 0 2 h₂]
    change _ = (3 / 2 : K) * (β 0)⁻¹ ^ 3 * _
    linear_combination -(1 / 2 : K) * (β 0)⁻¹ ^ 3 * (hCX + 3 * g⁻¹ * hCY)

end

end SaariVerification
