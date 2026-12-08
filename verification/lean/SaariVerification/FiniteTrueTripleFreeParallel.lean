import SaariVerification.FiniteTrueTripleJetEquations
import SaariVerification.FiniteTrueTripleForceLinearization

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4000 in
set_option maxHeartbeats 11100000 in
/-- In the normalized true-triple series the first correction
vanishes, and the second correction is parallel to the leading line. -/
theorem CenteredTrueTriple.first_parallel_coefficients {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (ha : a ^ 2 = 3 / 2) (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), P.m = 1 →
      ρ (P.u 0 : A) = 1 →
      (∀ i, ρ (P.x i) = ρ (P.y i)) →
      (∀ i, coeff K 1 (P.x i) = 0 ∧ coeff K 1 (P.y i) = 0) ∧
      ∀ i, coeff K 2 (P.x i) = coeff K 2 (P.y i) := by
  intro A t ρ D S P hn hβ hColumns
  let w := (ρ (P.u 0 : A))⁻¹ ^ 3
  have hw : w = 1 := by dsimp only [w]; rw [hβ, inv_one, one_pow]
  have hProp (p q : Fin 3 → A) (h : ∀ i, ρ (p i) = ρ (q i)) :
      ∀ i, ρ (p i) = (1 : K) * ρ (q i) := by simpa only [one_mul] using h
  have hSquare (i : Fin 3) : (P.u i : A) ^ 2 = triangleEdgeProduct P.y P.x i :=
    (P.inner_square i).trans (triangle_edge_product_swap P.x P.y i).symm
  obtain ⟨hForceX, hForceY⟩ := CenteredTrueTriple.inner_jet_equations a 3 I J U S P (by omega)
  have hFirst (v : A) (j : ℕ) (hj : j < 1) (hd : ¬ (3 : ℕ) ∣ j) : coeff K j v = 0 := by
    exfalso
    have h : j = 0 := by omega
    exact hd (h.symm ▸ dvd_zero 3)
  have hLinear (j : ℕ) (hj : ¬ (3 : ℕ) ∣ j)
      (hLowX : ∀ i l, l < j → ¬ (3 : ℕ) ∣ l → coeff K l (P.x i) = 0)
      (hLowY : ∀ i l, l < j → ¬ (3 : ℕ) ∣ l → coeff K l (P.y i) = 0)
      (hLowU : ∀ i l, l < j → ¬ (3 : ℕ) ∣ l → coeff K l (P.u i : A) = 0)
      (hLowV : ∀ i l, l < j → ¬ (3 : ℕ) ∣ l → coeff K l (↑(P.u i)⁻¹ : A) = 0)
      (i : Fin 3) :
      coeff K j (triangleLiftedForce P.u P.x i) = (3 / 2 : K) * (coeff K j (P.x i) + 3 * coeff K j (P.y i)) ∧
      coeff K j (triangleLiftedForce P.u P.y i) = (3 / 2 : K) * (coeff K j (P.y i) + 3 * coeff K j (P.x i)) := by
    have hX := true_triple_force_coeff_of_nonmultiple 3 j hj P.u P.x P.y 1 one_ne_zero
      P.centered_x P.centered_y P.inner_square (hProp P.y P.x (fun i => (hColumns i).symm))
      hLowX hLowY hLowU hLowV P.signed_cubes i
    have hY := true_triple_force_coeff_of_nonmultiple 3 j hj P.u P.y P.x 1 one_ne_zero
      P.centered_y P.centered_x hSquare (hProp P.x P.y hColumns)
      hLowY hLowX hLowU hLowV P.signed_cubes i
    change coeff K j (triangleLiftedForce P.u P.x i) = (3 / 2 : K) * w *
      (coeff K j (P.x i) + 3 * (1 : K)⁻¹ * coeff K j (P.y i)) at hX
    change coeff K j (triangleLiftedForce P.u P.y i) = (3 / 2 : K) * w *
      (coeff K j (P.y i) + 3 * (1 : K)⁻¹ * coeff K j (P.x i)) at hY
    simp only [hw, mul_one, inv_one] at hX hY
    exact ⟨hX, hY⟩
  have hOne (i : Fin 3) : coeff K 1 (P.x i) = 0 ∧ coeff K 1 (P.y i) = 0 := by
    obtain ⟨hX, hY⟩ := hLinear 1 (by decide) (fun i => hFirst (P.x i)) (fun i => hFirst (P.y i))
      (fun i => hFirst (P.u i : A)) (fun i => hFirst (↑(P.u i)⁻¹ : A)) i
    have hA := hForceX i 1
    have hB := hForceY i 1
    rw [hn] at hA hB
    norm_num at hA hB
    rw [hX] at hA
    rw [hY] at hB
    exact ⟨by linear_combination hA / 12 - hB / 4, by linear_combination hB / 12 - hA / 4⟩
  have hAtOne (z : A) (hz : coeff K 1 z = 0) : z ∈ supportedPowerSeriesThrough K 3 1 :=
    powerSeries_mem_supportedThrough_of_coeff (hFirst z) (fun _ => hz)
  have hX₁ (i : Fin 3) : P.x i ∈ supportedPowerSeriesThrough K 3 1 := hAtOne _ (hOne i).1
  have hY₁ (i : Fin 3) : P.y i ∈ supportedPowerSeriesThrough K 3 1 := hAtOne _ (hOne i).2
  have hU₁ (i : Fin 3) :
      (P.u i : A) ∈ supportedPowerSeriesThrough K 3 1 ∧
        (↑(P.u i)⁻¹ : A) ∈ supportedPowerSeriesThrough K 3 1 := by
    apply powerSeries_unit_mem_supportedThrough_of_square (P.u i) (hFirst _) (hFirst _)
    rw [P.inner_square, triangle_edge_product_eq_circular_differences]
    have hc (p : Fin 3 → A) (hp : ∀ i, p i ∈ supportedPowerSeriesThrough K 3 1) (j : Fin 3) :
        triangleCircularDifferences p j ∈ supportedPowerSeriesThrough K 3 1 := by
      fin_cases j <;> exact (supportedPowerSeriesThrough K 3 1).sub_mem (hp _) (hp _)
    exact (supportedPowerSeriesThrough K 3 1).mul_mem (hc P.x hX₁ i) (hc P.y hY₁ i)
  refine ⟨hOne, fun i => ?_⟩
  have hLow (v : A) (hv : v ∈ supportedPowerSeriesThrough K 3 1)
      (j : ℕ) (hj : j < 2) (h : ¬ (3 : ℕ) ∣ j) : coeff K j v = 0 := hv j (by omega) h
  have hX := (hLinear 2 (by decide) (fun i => hLow _ (hX₁ i)) (fun i => hLow _ (hY₁ i))
    (fun i => hLow _ (hU₁ i).1) (fun i => hLow _ (hU₁ i).2) i).1
  have hA := hForceX i 2
  rw [ha, hn] at hA
  norm_num at hA
  rw [hX] at hA
  linear_combination (2 / 9 : K) * hA

end

end SaariVerification.FiniteLaurentNewtonianSystem
