import SaariVerification.FiniteTrueTripleLeadingWeight
import SaariVerification.FiniteTrueTripleForceLinearization
import SaariVerification.FiniteTrueTripleIndicial

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4600 in
set_option maxHeartbeats 13300000 in
/-- At a true triple every divided coordinate and signed length is
supported on multiples of the third root of the physical time. -/
theorem CenteredTrueTriple.divided_supported {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (ha : a ≠ 0) (N : ℕ) (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), 3 * P.m = N →
      ∀ j, let B := supportedPowerSeriesThrough K P.m j
      (∀ i, P.x i ∈ B) ∧ (∀ i, P.y i ∈ B) ∧ P.wPlus ∈ B ∧ P.wMinus ∈ B ∧
      (∀ i, (P.u i : A) ∈ B) ∧ (∀ i, (↑(P.u i)⁻¹ : A) ∈ B) ∧
      (∀ i, (P.e i : A) ∈ B) ∧ (∀ i, (↑(P.e i)⁻¹ : A) ∈ B) := by
  intro A t D S P hN
  let m := P.m
  let z := (PowerSeries.X : A)
  let f := HahnSeries.ofPowerSeries ℤ K
  let B := supportedPowerSeriesThrough K m
  let cPlus (i : Fin 3) := 4 * P.wPlus - z ^ (2 * m) * P.x i
  let cMinus (i : Fin 3) := 4 * P.wMinus - z ^ (2 * m) * P.y i
  let g₀ := algebraMap k A ((3 : k)⁻¹)
  let G (c : Fin 3 → A) := -(g₀ * (∑ i, c i * (↑(P.e i)⁻¹ : A) ^ 3))
  obtain ⟨g, hg, hProp⟩ := P.proportional_columns
  have hProp' (i : Fin 3) : constantCoeff K (P.x i) = g⁻¹ * constantCoeff K (P.y i) := by
    rw [hProp, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]
  have hWeight := P.leading_inverse_cube a N I J U S hN
  have hm : 0 < m := P.positive_order
  have hd₂ : m ∣ 2 * m := ⟨2, by omega⟩
  have hd₄ : m ∣ 4 * m := ⟨4, by omega⟩
  have hDN : m ∣ N := ⟨3, by change 3 * m = N at hN; omega⟩
  have hDN₂ : m ∣ 2 * N := ⟨6, by change 3 * m = N at hN; omega⟩
  have hN₂ : 0 < 2 * N := by change 3 * m = N at hN; omega
  obtain ⟨hFPlus, hFMinus, _, _⟩ := CenteredTrueTriple.force_equations a N I J U S P
  obtain ⟨hJPlus, hJMinus⟩ := CenteredTrueTriple.inner_jet_equations a N I J U S P hN
  have hC (l : ℕ) (w : A) (p : Fin 3 → A) (hw : w ∈ B l) (hp : ∀ i, p i ∈ B l)
      (i : Fin 3) : 4 * w - z ^ (2 * m) * p i ∈ B l :=
    (B l).sub_mem ((B l).mul_mem (ofNat_mem (B l) 4) hw)
      (powerSeries_monomial_mul_mem_supportedThrough hd₂ (hp i))
  have hG (l : ℕ) (c : Fin 3 → A) (hc : ∀ i, c i ∈ B l)
      (he : ∀ i, (↑(P.e i)⁻¹ : A) ∈ B l) : G c ∈ B l := by
    have hG₀ : g₀ ∈ B l := by
      change algebraMap k K⟦X⟧ ((3 : k)⁻¹) ∈ B l
      rw [PowerSeries.algebraMap_apply]
      exact powerSeries_constant_mem_supportedThrough m l _
    exact (B l).neg_mem ((B l).mul_mem hG₀ ((B l).sum_mem (fun i _ =>
      (B l).mul_mem (hc i) ((B l).pow_mem (he i) 3))))
  have hExterior (l : ℕ) (c : Fin 3 → A) (hc : ∀ i, c i ∈ B l)
      (he : ∀ i, (↑(P.e i)⁻¹ : A) ∈ B l) (i : Fin 3) :
      triangleCenteredExteriorForce (k := k) P.e c i ∈ B l := by
    have h : triangleCenteredExteriorForce (k := k) P.e c i =
        c i * (↑(P.e i)⁻¹ : A) ^ 3 + G c := by
      change c i * (↑(P.e i)⁻¹ : A) ^ 3 - (g₀ * (∑ j, c j * (↑(P.e j)⁻¹ : A) ^ 3)) = _
      exact sub_eq_add_neg _ _
    rw [h]
    exact (B l).add_mem ((B l).mul_mem (hc i) ((B l).pow_mem (he i) 3)) (hG l c hc he)
  let Statement (j : ℕ) :=
    (∀ i, P.x i ∈ B j) ∧ (∀ i, P.y i ∈ B j) ∧ P.wPlus ∈ B j ∧ P.wMinus ∈ B j ∧
    (∀ i, (P.u i : A) ∈ B j) ∧ (∀ i, (↑(P.u i)⁻¹ : A) ∈ B j) ∧
    (∀ i, (P.e i : A) ∈ B j) ∧ (∀ i, (↑(P.e i)⁻¹ : A) ∈ B j)
  change ∀ j, Statement j
  intro j
  induction j using Nat.strong_induction_on with
  | h j previous =>
    have hLower (p : A) (hp : ∀ l < j, p ∈ B l) (l : ℕ) (hl : l < j) (h : ¬ m ∣ l) :
        coeff K l p = 0 := hp l hl l le_rfl h
    have hx₀ (i : Fin 3) := hLower (P.x i) (fun l hl => (previous l hl).1 i)
    have hy₀ (i : Fin 3) := hLower (P.y i) (fun l hl => (previous l hl).2.1 i)
    have hu₀ (i : Fin 3) := hLower (P.u i : A) (fun l hl => (previous l hl).2.2.2.2.1 i)
    have hui₀ (i : Fin 3) := hLower (↑(P.u i)⁻¹ : A) (fun l hl => (previous l hl).2.2.2.2.2.1 i)
    have hcP (l : ℕ) (hl : l < j) (i : Fin 3) : cPlus i ∈ B l :=
      hC l P.wPlus P.x (previous l hl).2.2.1 (previous l hl).1 i
    have hcM (l : ℕ) (hl : l < j) (i : Fin 3) : cMinus i ∈ B l :=
      hC l P.wMinus P.y (previous l hl).2.2.2.1 (previous l hl).2.1 i
    have hOuterShift (c : Fin 3 → A) (hc : ∀ l < j, ∀ i, c i ∈ B l)
        (hj : ¬ m ∣ j) (i : Fin 3) :
        (if 4 * m ≤ j then coeff K (j - 4 * m) (triangleCenteredExteriorForce (k := k) P.e c i) else 0) = 0 := by
      split_ifs with h
      have hl : j - 4 * m < j := by omega
      have hn : ¬ m ∣ j - 4 * m := fun hn => hj (Nat.sub_add_cancel h ▸ dvd_add hn hd₄)
      exact hExterior (j - 4 * m) c (hc _ hl) (previous _ hl).2.2.2.2.2.2.2 i _ le_rfl hn
      rfl
    have hIn (hj : ¬ m ∣ j) (i : Fin 3) : coeff K j (P.x i) = 0 ∧ coeff K j (P.y i) = 0 := by
      let x := coeff K j (P.x i)
      let y := coeff K j (P.y i)
      have hX := hJPlus i j
      have hY := hJMinus i j
      rw [hOuterShift cPlus hcP hj i, add_zero] at hX
      rw [hOuterShift cMinus hcM hj i, add_zero] at hY
      have hLX := true_triple_force_coeff_of_nonmultiple m j hj P.u P.x P.y g hg P.centered_x P.centered_y
        P.inner_square hProp hx₀ hy₀ hu₀ hui₀ P.signed_cubes i
      have hLY := true_triple_force_coeff_of_nonmultiple m j hj P.u P.y P.x g⁻¹ (inv_ne_zero hg)
        P.centered_y P.centered_x (fun e => (P.inner_square e).trans (triangle_edge_product_swap P.x P.y e).symm)
        hProp' hy₀ hx₀ hu₀ hui₀ P.signed_cubes i
      rw [hWeight] at hLX hLY
      rw [hLX] at hX
      rw [hLY, inv_inv] at hY
      let c := ((j : K) + 2 * (m : K)) * ((j : K) - (m : K))
      change a ^ 2 * ((j : K) + 2 * (m : K)) * ((j : K) - (m : K)) * x =
        (3 / 2 : K) * ((2 / 3 : K) * a ^ 2 * (m : K) ^ 2) * (x + 3 * g⁻¹ * y) at hX
      change a ^ 2 * ((j : K) + 2 * (m : K)) * ((j : K) - (m : K)) * y =
        (3 / 2 : K) * ((2 / 3 : K) * a ^ 2 * (m : K) ^ 2) * (y + 3 * g * x) at hY
      have hA : c * x = (m : K) ^ 2 * (x + 3 * (g⁻¹ * y)) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 ha)
        dsimp only [c]
        linear_combination hX
      have hB : c * (g⁻¹ * y) = (m : K) ^ 2 * (3 * x + g⁻¹ * y) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 ha)
        dsimp only [c]
        linear_combination g⁻¹ * hY + 3 * a ^ 2 * (m : K) ^ 2 * x * inv_mul_cancel₀ hg
      have hj₀ : 0 < j := Nat.pos_of_ne_zero (fun h => hj (h.symm ▸ dvd_zero m))
      have hj₂ : j ≠ 2 * m := fun h => hj (h.symm ▸ hd₂)
      obtain ⟨h₀, h₁⟩ := true_triple_positive_indicial_coefficients_zero m j hm hj₀ hj₂ x (g⁻¹ * y) hA hB
      exact ⟨h₀, (mul_eq_zero.mp h₁).resolve_left (inv_ne_zero hg)⟩
    have hx (i : Fin 3) : P.x i ∈ B j := powerSeries_mem_supportedThrough_of_coeff (hx₀ i) (fun hj => (hIn hj i).1)
    have hy (i : Fin 3) : P.y i ∈ B j := powerSeries_mem_supportedThrough_of_coeff (hy₀ i) (fun hj => (hIn hj i).2)
    have hOut (w : A) (c : Fin 3 → A) (hPos : ∀ l < j, w ∈ B l) (hc : ∀ l < j, ∀ i, c i ∈ B l)
        (hEq : D (D (f w)) = f (G c)) : w ∈ B j := by
      apply powerSeries_mem_supportedThrough_of_coeff (hLower w hPos)
      intro hj
      apply monomial_time_acceleration_coefficient_zero_of_nonmultiple (k := k) N 0 0 (2 * N) m j
        (by omega) hN₂ hDN₂ hDN (dvd_zero m) hj a ha w (G c)
        (hLower (G c) (fun l hl => hG l c (hc l hl) (previous l hl).2.2.2.2.2.2.2))
      simpa only [pow_zero, one_mul] using hEq.symm
    have hwp : P.wPlus ∈ B j := hOut P.wPlus cPlus (fun l hl => (previous l hl).2.2.1) hcP hFPlus
    have hwm : P.wMinus ∈ B j := hOut P.wMinus cMinus (fun l hl => (previous l hl).2.2.2.1) hcM hFMinus
    have hU (i : Fin 3) : (P.u i : A) ^ 2 ∈ B j := by
      rw [P.inner_square, triangle_edge_product_eq_circular_differences]
      have hD (p : Fin 3 → A) (hp : ∀ i, p i ∈ B j) (e : Fin 3) :
          triangleCircularDifferences p e ∈ B j := by fin_cases e <;> exact (B j).sub_mem (hp _) (hp _)
      exact (B j).mul_mem (hD P.x hx i) (hD P.y hy i)
    have hE (i : Fin 3) : (P.e i : A) ^ 2 ∈ B j := by
      rw [P.outer_square]
      exact (B j).mul_mem (hC j P.wPlus P.x hwp hx i) (hC j P.wMinus P.y hwm hy i)
    have hUR (i : Fin 3) := powerSeries_unit_mem_supportedThrough_of_square (P.u i) (hu₀ i) (hui₀ i) (hU i)
    have hER (i : Fin 3) := powerSeries_unit_mem_supportedThrough_of_square (P.e i)
      (hLower _ (fun l hl => (previous l hl).2.2.2.2.2.2.1 i))
      (hLower _ (fun l hl => (previous l hl).2.2.2.2.2.2.2 i)) (hE i)
    exact ⟨hx, hy, hwp, hwm, fun i => (hUR i).1, fun i => (hUR i).2, fun i => (hER i).1, fun i => (hER i).2⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
