import SaariVerification.FiniteCubicTriangleChartLeading
import SaariVerification.FiniteCubicTriangleExteriorPotential
import SaariVerification.FiniteTriangleExteriorSeed

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxHeartbeats 11400000 in
/-- The second internal and first external reciprocal coefficients
supply the first positive potential equation of the cubic profile. -/
theorem CenteredTriangle.cubic_potential_coefficients {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : A)
      let x := ρ ∘ P.x
      let y := ρ ∘ P.y
      let b := 4 * ρ P.wMinus
      let w (i : Fin 3) := (ρ (P.e i : A))⁻¹
      let Xi := ∑ i, x i * w i ^ 3
      let X₂ := ∑ i, x i * coeff K 2 (P.x i)
      let Y₂ := ∑ i, x i * coeff K 2 (P.y i)
      β 0 = 1 → x 1 - x 0 = 1 → y 1 - y 0 = 1 →
      (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹ = 0 →
      (∑ i, w i) = algebraMap k K U ∧ X₂ = (7 / 2 : K) * b * Xi ∧ Y₂ = b * Xi / 2 := by
  intro A t ρ D S P hn β x y b w Xi X₂ Y₂ hβ₀ hdX hdY hPair
  obtain ⟨hU, hβC, hXY, hNull, _, _, hFirst⟩ :=
    CenteredTriangle.cubic_leading_coefficients I J U S P hn hβ₀ hdX hdY hPair
  change (∑ i, (β i)⁻¹) = 0 at hU
  change ∀ i, β i ^ 3 = 1 at hβC
  change x = y at hXY
  change (∑ i, x i ^ 2) = 0 at hNull
  change ∀ i, coeff K 1 (P.x i) = 12 * x i ∧ coeff K 1 (P.y i) = -4 * x i at hFirst
  let p := (PowerSeries.X : A)
  let dx := triangleCircularDifferences P.x
  let dy := triangleCircularDifferences P.y
  let z (i : Fin 3) := ρ (dx i)
  let v (i : Fin 3) := (↑(P.u i)⁻¹ : A) ^ 3
  let c (i : Fin 3) := 4 * P.wMinus - p ^ 2 * P.y i
  let G := triangleCenteredExteriorForce (k := k) P.e c
  have hCenter : ∑ i, x i = 0 := by
    simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_x
  have hSq (i : Fin 3) : (P.u i : A) ^ 2 = dx i * dy i :=
    (P.inner_square i).trans (triangle_edge_product_eq_circular_differences P.x P.y i)
  have hdy (i : Fin 3) : ρ (dy i) = z i := by
    calc
      _ = triangleCircularDifferences y i := map_triangle_circular_differences ρ.toAddMonoidHom P.y i
      _ = triangleCircularDifferences x i := by rw [hXY]
      _ = _ := (map_triangle_circular_differences ρ.toAddMonoidHom P.x i).symm
  have hz (i : Fin 3) : z i ^ 2 = β i ^ 2 := by
    have h := congrArg ρ (hSq i)
    change ρ ((P.u i : A) ^ 2) = ρ (dx i * dy i) at h
    rw [map_pow ρ, map_mul ρ, hdy] at h
    change β i ^ 2 = z i * z i at h
    simpa only [pow_two] using h.symm
  have hdx₁ (i : Fin 3) : coeff K 1 (dx i) = 12 * z i := by
    have h (j : Fin 3) : coeff K 1 (P.x j) = 12 * ρ (P.x j) := (hFirst j).1
    fin_cases i <;>
      (change coeff K 1 (_ - _) = 12 * ρ (_ - _); rw [map_sub, map_sub, h, h]; ring)
  have hdy₁ (i : Fin 3) : coeff K 1 (dy i) = -4 * z i := by
    have h (j : Fin 3) : coeff K 1 (P.y j) = -4 * ρ (P.y j) := by
      exact (hFirst j).2.trans (congrArg (fun u : K => -4 * u) (congrFun hXY j))
    have h' : coeff K 1 (dy i) = -4 * ρ (dy i) := by
      fin_cases i <;>
        (change coeff K 1 (_ - _) = -4 * ρ (_ - _); rw [map_sub, map_sub, h, h]; ring)
    rwa [hdy] at h'
  have hS₁ (i : Fin 3) : coeff K 1 ((P.u i : A) ^ 2) = 8 * β i ^ 2 := by
    rw [hSq, powerSeries_coeff_one_mul, hdx₁, hdy₁, hdy, ← hz]
    dsimp only [z]
    ring
  have hInv (i : Fin 3) : (β i)⁻¹ ^ 3 = 1 := by
    rw [inv_pow (β i) 3, hβC i, inv_one]
  have hRec (i : Fin 3) : (β i)⁻¹ = β i ^ 2 := by
    have hβ : β i ≠ 0 := ((P.u i).map ρ.toMonoidHom).ne_zero
    symm
    rw [← one_div]
    apply (eq_div_iff hβ).2
    rw [← pow_succ, hβC]
  have hv₀ (i : Fin 3) : ρ (v i) = 1 := by
    change ρ ((↑(P.u i)⁻¹ : A) ^ 3) = 1
    rw [map_pow ρ, map_units_inv]
    exact hInv i
  have hv₁ (i : Fin 3) : coeff K 1 (v i) = -12 := by
    have h := (powerSeries_inverse_cube_first_positive_coeff (P.u i) 1 (by decide)
      (fun j hj hj' => by omega)).2
    change coeff K 1 (v i) = -(3 / 2 : K) * (β i)⁻¹ ^ 5 * coeff K 1 ((P.u i : A) ^ 2) at h
    rw [h, hS₁]
    have hβ : β i ≠ 0 := ((P.u i).map ρ.toMonoidHom).ne_zero
    have hPow : β i ^ 5 = β i ^ 2 := by rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hβC, one_mul]
    rw [inv_pow (β i) 5, hPow]
    field_simp [hβ]
    <;> ring
  have hBody (i : Fin 3) : coeff K 1 (triangleLiftedForce P.u P.y i) = 48 * x i := by
    have hy (j : Fin 3) : constantCoeff K (P.y j) = x j := (congrFun hXY j).symm
    have h₁ (j : Fin 3) := (hFirst j).2
    have hv (j : Fin 3) : constantCoeff K (v j) = 1 := hv₀ j
    have hc := hCenter
    rw [Fin.sum_univ_three] at hc
    change x 0 + x 1 + x 2 = 0 at hc
    fin_cases i
    · change coeff K 1 ((P.y 1 - P.y 0) * v 0 + (P.y 2 - P.y 0) * v 2) = 48 * x 0
      simp only [map_add, powerSeries_coeff_one_mul, map_sub, hy, h₁, hv, hv₁]
      linear_combination -16 * hc
    · change coeff K 1 ((P.y 0 - P.y 1) * v 0 + (P.y 2 - P.y 1) * v 1) = 48 * x 1
      simp only [map_add, powerSeries_coeff_one_mul, map_sub, hy, h₁, hv, hv₁]
      linear_combination -16 * hc
    · change coeff K 1 ((P.y 1 - P.y 2) * v 1 + (P.y 0 - P.y 2) * v 2) = 48 * x 2
      simp only [map_add, powerSeries_coeff_one_mul, map_sub, hy, h₁, hv, hv₁]
      linear_combination -16 * hc
  have hC (i : Fin 3) : ρ (c i) = b := by
    have hp : ρ p = 0 := constantCoeff_X
    simp only [c, map_sub, map_mul, map_pow, map_ofNat, hp, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, sub_zero, b]
  have hScalar (r : k) : ρ (algebraMap k A r) = algebraMap k K r := by
    rw [PowerSeries.algebraMap_apply, constantCoeff_C]
  have hG (i : Fin 3) : ρ (G i) = b * w i ^ 3 - (1 / 3 : K) * b * ∑ j, w j ^ 3 := by
    have hScalar₃ : ρ (algebraMap k K⟦X⟧ ((3 : k)⁻¹)) = (3 : K)⁻¹ := by
      rw [hScalar, map_inv₀, map_ofNat]
    simp only [G, triangleCenteredExteriorForce, map_sub, map_mul, map_pow, map_units_inv, map_sum,
      hC, hScalar₃, w, ← Finset.mul_sum, one_div]
    ring
  have hJ := CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn
  have hY (i : Fin 3) : coeff K 2 (P.y i) = 24 * x i + ρ (G i) / 2 := by
    have h := hJ.2.1 i 2 (by decide)
    norm_num [coeff_zero_eq_constantCoeff_apply] at h
    change 2 * coeff K 2 (P.y i) = coeff K 1 (triangleLiftedForce P.u P.y i) + ρ (G i) at h
    rw [hBody] at h
    linear_combination h / 2
  have hY₂ : Y₂ = b * Xi / 2 := by
    simp only [Y₂, hY, hG, Xi, Fin.sum_univ_three] at ⊢ hCenter hNull
    linear_combination 24 * hNull - ((1 / 3 : K) * b *
      (w 0 ^ 3 + w 1 ^ 3 + w 2 ^ 3) / 2) * hCenter
  have hR₁ (i : Fin 3) : coeff K 1 (↑(P.u i)⁻¹ : A) = -4 * (β i)⁻¹ := by
    have h := (powerSeries_reciprocal_first_positive_coeff_of_square (P.u i) 1 (by decide)
      (fun j hj hj' => by omega)).2
    change coeff K 1 (↑(P.u i)⁻¹ : A) =
      -(1 / 2 : K) * (β i)⁻¹ ^ 3 * coeff K 1 ((P.u i : A) ^ 2) at h
    rw [h, hS₁, hInv, hRec]
    ring
  have hUPot : (∑ i, w i) = algebraMap k K U := by
    have h := finite_transverse_triangle_potential_constant_coeff (k := k) 1 P.u P.e U (by
      have h := P.potential
      rw [hn] at h
      exact h)
    change (∑ i, coeff K 1 (↑(P.u i)⁻¹ : A)) + (∑ i, w i) = algebraMap k K U at h
    simpa only [hR₁, ← Finset.mul_sum, hU, mul_zero, zero_add] using h
  have hW₁ (q : A) (hq : (1 / 2 : K) ^ 2 * ((1 : ℕ) : K) *
      (((1 : ℕ) : K) - 2) * coeff K 1 q = 0) : coeff K 1 q = 0 := by
    norm_num at hq
    exact hq
  have hP₁ := hW₁ P.wPlus (by simpa only [if_neg (by decide : ¬4 ≤ (1 : ℕ))] using hJ.2.2.1 1)
  have hM₁ := hW₁ P.wMinus (by simpa only [if_neg (by decide : ¬4 ≤ (1 : ℕ))] using hJ.2.2.2.1 1)
  have hOutside (i : Fin 3) : coeff K 1 (↑(P.e i)⁻¹ : A) = 6 * b * (x i * w i ^ 3) := by
    have h := (powerSeries_reciprocal_first_positive_coeff_of_square (P.e i) 1 (by decide)
      (fun j hj hj' => by omega)).2
    change coeff K 1 (↑(P.e i)⁻¹ : A) = -(1 / 2 : K) * w i ^ 3 * coeff K 1 ((P.e i : A) ^ 2) at h
    have hc : coeff K 1 (c i) = 0 := by
      change coeff K 1 (4 * P.wMinus - p ^ 2 * P.y i) = 0
      rw [map_sub, coeff_X_pow_mul', if_neg (by decide : ¬ 2 ≤ (1 : ℕ)), sub_zero]
      rw [show (4 : A) = C K 4 from (map_ofNat (C K) 4).symm, coeff_C_mul, hM₁, mul_zero]
    rw [h, P.outer_square, hn]
    change -(1 / 2 : K) * w i ^ 3 * coeff K 1 ((4 * P.wPlus - P.x i) * c i) = _
    rw [powerSeries_coeff_one_mul, hc, mul_zero, zero_add, hC, map_sub, (hFirst i).1,
      show (4 : A) = C K 4 from (map_ofNat (C K) 4).symm, coeff_C_mul, hP₁, mul_zero]
    ring
  have hInside : (∑ i, coeff K 2 (↑(P.u i)⁻¹ : A)) = -(3 / 2 : K) * (X₂ + Y₂) := by
    have hTerm (i : Fin 3) : coeff K 2 (↑(P.u i)⁻¹ : A) =
        -(1 / 2 : K) * (z i * coeff K 2 (dy i) + coeff K 2 (dx i) * z i) + 48 * (β i)⁻¹ := by
      have h := powerSeries_reciprocal_second_coeff_of_square (P.u i)
      change coeff K 2 (↑(P.u i)⁻¹ : A) =
        -(1 / 2 : K) * (β i)⁻¹ ^ 3 * coeff K 2 ((P.u i : A) ^ 2) +
          (3 / 8 : K) * (β i)⁻¹ ^ 5 * (coeff K 1 ((P.u i : A) ^ 2)) ^ 2 at h
      rw [h, hInv, hS₁, hSq, powerSeries_coeff_two_mul, hdx₁, hdy₁, hdy]
      have hPow : (β i)⁻¹ ^ 5 = ((β i)⁻¹) ^ 2 := by
        rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hInv, one_mul]
      rw [hPow]
      change -(1 / 2 : K) * 1 * (z i * coeff K 2 (dy i) + coeff K 2 (dx i) * z i +
        12 * z i * (-4 * z i)) + 3 / 8 * (β i)⁻¹ ^ 2 * (8 * β i ^ 2) ^ 2 = _
      have hβ : β i ≠ 0 := ((P.u i).map ρ.toMonoidHom).ne_zero
      have hHigh : (β i)⁻¹ ^ 2 * (8 * β i ^ 2) ^ 2 = 64 * β i ^ 2 := by
        calc
          _ = 64 * ((β i)⁻¹ * β i) ^ 2 * β i ^ 2 := by ring
          _ = _ := by rw [inv_mul_cancel₀ hβ, one_pow, mul_one]
      rw [mul_assoc (3 / 8 : K), hHigh]
      linear_combination 24 * hz i - 48 * hRec i
    have hF (i : Fin 3) : triangleNewtonForce β x i = -3 * x i := by
      simpa only [hβC 0, div_one] using
        triangle_force_of_equal_signed_cubes β x (fun j => (hβC j).trans (hβC 0).symm) hCenter i
    have hPairing (T : Fin 3 → A) :
        (∑ i, coeff K 2 (triangleCircularDifferences T i) * z i) =
          3 * ∑ i, x i * coeff K 2 (T i) := by
      have h := triangle_newton_force_circular_pairing β (coeff K 2 ∘ T) x
      have hz' (i : Fin 3) : triangleCircularDifferences x i = z i :=
        (map_triangle_circular_differences ρ.toAddMonoidHom P.x i).symm
      have hMap (i : Fin 3) :
          triangleCircularDifferences (coeff K 2 ∘ T) i = coeff K 2 (triangleCircularDifferences T i) :=
        (map_triangle_circular_differences (coeff K 2).toAddMonoidHom T i).symm
      simp only [hF, hInv, one_mul, hz', hMap, Function.comp_apply, Fin.sum_univ_three] at h ⊢
      linear_combination h
    have hY' : (∑ i, z i * coeff K 2 (dy i)) = 3 * Y₂ := by
      simpa only [dy, Y₂, mul_comm (z _)] using hPairing P.y
    have hX' : (∑ i, coeff K 2 (dx i) * z i) = 3 * X₂ := hPairing P.x
    simp only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, hU, mul_zero,
      add_zero, hY', hX']
    ring
  have hPot₁ := hJ.2.2.2.2.2 1 (by decide)
  change (∑ i, coeff K 2 (↑(P.u i)⁻¹ : A)) + (∑ i, coeff K 1 (↑(P.e i)⁻¹ : A)) = 0 at hPot₁
  simp only [hInside, hOutside, ← Finset.mul_sum, hY₂] at hPot₁
  change -(3 / 2 : K) * (X₂ + b * Xi / 2) + (6 * b) * Xi = 0 at hPot₁
  exact ⟨hUPot, by linear_combination -(2 / 3 : K) * hPot₁, hY₂⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
