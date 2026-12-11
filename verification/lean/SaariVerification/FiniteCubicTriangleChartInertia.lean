import SaariVerification.FiniteCubicTriangleChartCoefficients

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxHeartbeats 11400000 in
/-- In the cubic profile the fourth inertia coefficient gives the
relation between the exterior cubes and the conserved angular momentum. -/
theorem CenteredTriangle.cubic_exterior_conserved_values {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) (hI : I ≠ 0) :
    let B := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : B)
      let x := ρ ∘ P.x
      let y := ρ ∘ P.y
      let a := 4 * ρ P.wPlus
      let b := 4 * ρ P.wMinus
      let w (i : Fin 3) := (ρ (P.e i : B))⁻¹
      let m := algebraMap k K I
      let ℓ := -(algebraMap k K J) / 2
      β 0 = 1 → x 1 - x 0 = 1 → y 1 - y 0 = 1 →
      (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹ = 0 →
      a ≠ 0 ∧ b ≠ 0 ∧ (3 / 4 : K) * a * b = m ∧
        (∀ i, w i ^ 2 * (a - x i) * b = 1) ∧ (∑ i, w i) = algebraMap k K U ∧
        -(ℓ ^ 2) / m = algebraMap k K U - (7 / 2 : K) * (a * b * (∑ i, w i ^ 3) - algebraMap k K U) := by
  intro B t ρ D S P hn β x y a b w m ℓ hβ₀ hdX hdY hPair
  obtain ⟨_, _, hXY, hNull, _, _, hFirst⟩ :=
    CenteredTriangle.cubic_leading_coefficients I J U S P hn hβ₀ hdX hdY hPair
  change x = y at hXY
  change (∑ i, x i ^ 2) = 0 at hNull
  change ∀ i, coeff K 1 (P.x i) = 12 * x i ∧ coeff K 1 (P.y i) = -4 * x i at hFirst
  obtain ⟨hU, hA, hB⟩ := CenteredTriangle.cubic_potential_coefficients I J U S P hn hβ₀ hdX hdY hPair
  obtain ⟨ha, hb, hM, hVP, hVM⟩ := CenteredTriangle.exterior_seed I J U hI S P hn
  change (3 / 4 : K) * a * b = m at hM
  change coeff K 2 P.wPlus = ℓ / (3 * b) at hVP
  have hDot : (∑ i, ρ (P.x i) * ρ (P.y i)) = 0 := by
    change (∑ i, x i * y i) = 0
    simpa only [← hXY, ← pow_two] using hNull
  rw [hDot, sub_zero] at hVM
  change coeff K 2 P.wMinus = -ℓ / (3 * a) at hVM
  let Xi := ∑ i, x i * w i ^ 3
  let W := ∑ i, w i ^ 3
  let X₂ := ∑ i, x i * coeff K 2 (P.x i)
  let Y₂ := ∑ i, x i * coeff K 2 (P.y i)
  let p := (PowerSeries.X : B)
  let G (c : Fin 3 → B) := -(algebraMap k B (3 : k)⁻¹ * (∑ i, c i * (↑(P.e i)⁻¹ : B) ^ 3))
  let cPlus (i : Fin 3) := 4 * P.wPlus - P.x i
  let cMinus (i : Fin 3) := 4 * P.wMinus - p ^ 2 * P.y i
  have hCPlus (i : Fin 3) : ρ (cPlus i) = a - x i := by
    simp only [cPlus, map_sub, map_mul, map_ofNat, a, x, Function.comp_apply]
  have hCMinus (i : Fin 3) : ρ (cMinus i) = b := by
    have hp : ρ p = 0 := constantCoeff_X
    simp only [cMinus, map_sub, map_mul, map_pow, map_ofNat, hp,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero, b]
  have hSquare (i : Fin 3) : w i ^ 2 * (a - x i) * b = 1 := by
    have h : ρ (P.e i : B) ^ 2 = (a - x i) * b := by
      rw [← map_pow ρ, P.outer_square, hn]
      change ρ (cPlus i * cMinus i) = _
      rw [map_mul ρ, hCPlus, hCMinus]
    rw [mul_assoc, ← h]
    change (ρ (P.e i : B))⁻¹ ^ 2 * ρ (P.e i : B) ^ 2 = 1
    have he : ρ (P.e i : B) ≠ 0 := ((P.e i).map ρ.toMonoidHom).ne_zero
    rw [← mul_pow, inv_mul_cancel₀ he, one_pow]
  have hCubes : a * b * W = algebraMap k K U + b * Xi := by
    have h (i : Fin 3) : a * b * w i ^ 3 = w i + b * (x i * w i ^ 3) := by
      linear_combination w i * hSquare i
    rw [show W = ∑ i, w i ^ 3 from rfl, show Xi = ∑ i, x i * w i ^ 3 from rfl]
    rw [Finset.mul_sum, ← hU, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h i)
  have hG (c : Fin 3 → B) : ρ (G c) = -(1 / 3 : K) * ∑ i, ρ (c i) * w i ^ 3 := by
    have hScalar (r : k) : ρ (algebraMap k B r) = algebraMap k K r := by
      rw [PowerSeries.algebraMap_apply, constantCoeff_C]
    simp only [G, map_neg, map_mul, map_pow, map_units_inv, map_sum, hScalar, map_inv₀,
      map_ofNat, w, one_div, neg_mul]
  have hJet := CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn
  have hW₁ (z : B) (hz : (1 / 2 : K) ^ 2 * ((1 : ℕ) : K) *
      (((1 : ℕ) : K) - 2) * coeff K 1 z = 0) : coeff K 1 z = 0 := by
    norm_num at hz
    exact hz
  have hP₁ := hW₁ P.wPlus (by simpa only [if_neg (by decide : ¬4 ≤ (1 : ℕ))] using hJet.2.2.1 1)
  have hM₁ := hW₁ P.wMinus (by simpa only [if_neg (by decide : ¬4 ≤ (1 : ℕ))] using hJet.2.2.2.1 1)
  have hP₄ : coeff K 4 P.wPlus = -(a * W - Xi) / 6 := by
    have h := hJet.2.2.1 4
    change (1 / 2 : K) ^ 2 * 4 * (4 - 2) * coeff K 4 P.wPlus =
      if 4 ≤ (4 : ℕ) then coeff K (4 - 4) (G cPlus) else 0 at h
    rw [if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at h
    change (1 / 2 : K) ^ 2 * 4 * (4 - 2) * coeff K 4 P.wPlus = ρ (G cPlus) at h
    simp only [hG, hCPlus, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    change (1 / 2 : K) ^ 2 * 4 * (4 - 2) * coeff K 4 P.wPlus = -(1 / 3 : K) * (a * W - Xi) at h
    linear_combination h / 2
  have hM₄ : coeff K 4 P.wMinus = -(b * W) / 6 := by
    have h := hJet.2.2.2.1 4
    change (1 / 2 : K) ^ 2 * 4 * (4 - 2) * coeff K 4 P.wMinus =
      if 4 ≤ (4 : ℕ) then coeff K (4 - 4) (G cMinus) else 0 at h
    rw [if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at h
    change (1 / 2 : K) ^ 2 * 4 * (4 - 2) * coeff K 4 P.wMinus = ρ (G cMinus) at h
    simp only [hG, hCMinus, ← Finset.mul_sum] at h
    change (1 / 2 : K) ^ 2 * 4 * (4 - 2) * coeff K 4 P.wMinus = -(1 / 3 : K) * (b * W) at h
    linear_combination h / 2
  have hV : 12 * (coeff K 2 P.wPlus * coeff K 2 P.wMinus) = -(ℓ ^ 2) / m := by
    rw [hVP, hVM, ← hM]
    field_simp [ha, hb]
    <;> ring
  have hInterior : (∑ i, coeff K 2 (P.x i * P.y i)) = X₂ + Y₂ := by
    have hx (i : Fin 3) : constantCoeff K (P.x i) = x i := rfl
    have hy (i : Fin 3) : constantCoeff K (P.y i) = x i := (congrFun hXY i).symm
    have hLeft (i : Fin 3) := (hFirst i).1
    have hRight (i : Fin 3) := (hFirst i).2
    simp only [powerSeries_coeff_two_mul, hLeft, hRight, hx, hy, X₂, Y₂, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hNull
    linear_combination -48 * hNull
  have hExterior :
      12 * coeff K 4 (P.wPlus * P.wMinus) = -(ℓ ^ 2) / m - a * b * W + b * Xi / 2 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, powerSeries_coeff_product_endpoints]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
      coeff_zero_eq_constantCoeff_apply, hP₁, hM₁, mul_zero, zero_mul, zero_add, add_zero,
      hP₄, hM₄]
    dsimp only [a, b]
    linear_combination hV
  have h₄ := hJet.2.2.2.2.1 4
  norm_num at h₄
  rw [hExterior, hInterior] at h₄
  change X₂ = (7 / 2 : K) * b * Xi at hA
  change Y₂ = b * Xi / 2 at hB
  change (∑ i, w i) = algebraMap k K U at hU
  refine ⟨ha, hb, hM, hSquare, hU, ?_⟩
  change -(ℓ ^ 2) / m = algebraMap k K U - (7 / 2 : K) * (a * b * W - algebraMap k K U)
  linear_combination h₄ - hA - hB + (9 / 2 : K) * hCubes

end

end SaariVerification.FiniteLaurentNewtonianSystem
