import SaariVerification.FiniteTrueTripleUnequalOrder
import SaariVerification.FiniteTransverseTriangleBodyResonance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

private def centeredOfCyclicDifferences {K : Type*} [Field K] (d : Fin 3 → K) : Fin 3 → K :=
  ![-(2 * d 0 + d 1) / 3, (d 0 - d 1) / 3, (d 0 + 2 * d 1) / 3]

private theorem centeredOfCyclicDifferences_sum {K : Type*} [Field K] (d : Fin 3 → K) :
    (∑ i, centeredOfCyclicDifferences d i) = 0 := by
  rw [Fin.sum_univ_three]
  change -(2 * d 0 + d 1) / 3 + (d 0 - d 1) / 3 + (d 0 + 2 * d 1) / 3 = 0
  ring

private theorem centeredOfCyclicDifferences_diff {K : Type*} [Field K] [CharZero K]
    (d : Fin 3 → K) (h : ∑ i, d i = 0) :
    triangleCircularDifferences (centeredOfCyclicDifferences d) = d := by
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i
  · change (d 0 - d 1) / 3 - (-(2 * d 0 + d 1) / 3) = d 0
    ring
  · change (d 0 + 2 * d 1) / 3 - (d 0 - d 1) / 3 = d 1
    ring
  · change -(2 * d 0 + d 1) / 3 - (d 0 + 2 * d 1) / 3 = d 2
    linear_combination -h

private theorem cyclic_force_eigenvalue_to_centered {K : Type*} [Field K] [CharZero K]
    (β d : Fin 3 → K) (h : ∑ i, d i = 0) (a : K)
    (hRel : ∀ i, triangleCyclicWeightedForce (fun j => (β j)⁻¹ ^ 3) d i = a * d i) :
    ∀ i, triangleNewtonForce β (centeredOfCyclicDifferences d) i =
      a * centeredOfCyclicDifferences d i := by
  let x := centeredOfCyclicDifferences d
  let F := triangleNewtonForce β x
  have hF : triangleWeightedForce (fun j => (β j)⁻¹ ^ 3) x = F := by
    funext i
    fin_cases i <;> simp only [F, triangleWeightedForce, triangleNewtonForce, inv_pow, div_eq_mul_inv]
  have hDiff (i : Fin 3) : triangleCircularDifferences F i = a * d i := by
    rw [← hF, triangle_body_force_cyclic_difference, centeredOfCyclicDifferences_diff d h, hRel]
  have hF₀ : ∑ i, F i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [F, triangleNewtonForce_zero, triangleNewtonForce_one, triangleNewtonForce_two]
    ring
  have hx₀ := centeredOfCyclicDifferences_sum d
  have hdx₀ := congrFun (centeredOfCyclicDifferences_diff d h) 0
  have hdx₁ := congrFun (centeredOfCyclicDifferences_diff d h) 1
  have h₀ := hDiff 0
  have h₁ := hDiff 1
  change x 1 - x 0 = d 0 at hdx₀
  change x 2 - x 1 = d 1 at hdx₁
  change F 1 - F 0 = a * d 0 at h₀
  change F 2 - F 1 = a * d 1 at h₁
  rw [← hdx₀] at h₀
  rw [← hdx₁] at h₁
  change ∑ i, x i = 0 at hx₀
  rw [Fin.sum_univ_three] at hx₀ hF₀
  intro i
  fin_cases i
  · change F 0 = a * x 0
    linear_combination (hF₀ - a * hx₀ - 2 * h₀ - h₁) / 3
  · change F 1 = a * x 1
    linear_combination (hF₀ - a * hx₀ + h₀ - h₁) / 3
  · change F 2 = a * x 2
    linear_combination (hF₀ - a * hx₀ + h₀ + 2 * h₁) / 3

set_option maxHeartbeats 6600000 in
/-- At a common-order true triple the relative accelerations force the
two circular orders to equal the signed-length order. -/
theorem true_triple_profile_of_relative_terms
    {K : Type*} [Field K] [CharZero K] (N p q s : ℤ)
    (hN : 0 < N) (hp : 0 < p) (hq : 0 < q) (hOrder : p + q = 2 * s)
    (a : K) (ha : a ≠ 0) (β x y : Fin 3 → K) (F G : Fin 3 → K⸨X⸩)
    (hβ : ∀ i, β i ≠ 0) (hSq : ∀ i, β i ^ 2 = x i * y i)
    (hU : ∑ i, (β i)⁻¹ = 0) (hCX : ∑ i, x i = 0) (hCY : ∑ i, y i = 0)
    (hdX : ∀ i, LaurentTermAt (F i) (p - 2 * N) ((a ^ 2 * (p : K) * ((p : K) - (N : K))) * x i))
    (hdY : ∀ i, LaurentTermAt (G i) (q - 2 * N) ((a ^ 2 * (q : K) * ((q : K) - (N : K))) * y i))
    (hfX : ∀ i, LaurentTermAt (F i) (p - 3 * s) (triangleCyclicWeightedForce (fun j => (β j)⁻¹ ^ 3) x i))
    (hfY : ∀ i, LaurentTermAt (G i) (q - 3 * s) (triangleCyclicWeightedForce (fun j => (β j)⁻¹ ^ 3) y i)) :
    3 * s = 2 * N ∧ p = s ∧ q = s ∧ (∀ i, β i ^ 3 = β 0 ^ 3) ∧
      ∃ k : K, k ≠ 0 ∧ ∀ i, y i = k * x i := by
  let X := centeredOfCyclicDifferences x
  let Y := centeredOfCyclicDifferences y
  have hDX := centeredOfCyclicDifferences_diff x hCX
  have hDY := centeredOfCyclicDifferences_diff y hCY
  have hProd (i : Fin 3) : β i ^ 2 = triangleEdgeProduct X Y i := by
    rw [triangle_edge_product_eq_circular_differences]
    change β i ^ 2 = triangleCircularDifferences (centeredOfCyclicDifferences x) i *
      triangleCircularDifferences (centeredOfCyclicDifferences y) i
    rw [hDX, hDY]
    exact hSq i
  let w (i : Fin 3) := (β i)⁻¹ ^ 3
  have hTime : 3 * s = 2 * N := by
    rcases lt_trichotomy (3 * s) (2 * N) with h | h | h
    · have hN₁ (r : ℤ) (hr : 0 < r) (z : K) (hz : z ≠ 0)
          (he : a ^ 2 * (r : K) * ((r : K) - (N : K)) * z = 0) : r = N := by
        have hL := (mul_eq_zero.mp he).resolve_right hz
        have hR := (mul_eq_zero.mp hL).resolve_left
          (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hr.ne'))
        exact Int.cast_injective (sub_eq_zero.mp hR)
      have hNonzero : x 0 * y 0 ≠ 0 := (hSq 0).symm.trans_ne (pow_ne_zero 2 (hβ 0))
      have hp' := hN₁ p hp (x 0) (left_ne_zero_of_mul hNonzero)
        ((hdX 0).coeff.symm.trans ((hfX 0).earlier (by omega)).coeff)
      have hq' := hN₁ q hq (y 0) (right_ne_zero_of_mul hNonzero)
        ((hdY 0).coeff.symm.trans ((hfY 0).earlier (by omega)).coeff)
      omega
    · exact h
    · exfalso
      have hFx (i : Fin 3) : triangleCyclicWeightedForce w x i = 0 :=
        (hfX i).coeff.symm.trans ((hdX i).earlier (by omega)).coeff
      have hFy (i : Fin 3) : triangleCyclicWeightedForce w y i = 0 :=
        (hfY i).coeff.symm.trans ((hdY i).earlier (by omega)).coeff
      apply triangle_newton_force_kernel_false β X Y hβ hProd
      · simpa only [zero_mul] using cyclic_force_eigenvalue_to_centered β x hCX 0 (by simpa only [zero_mul] using hFx)
      · simpa only [zero_mul] using cyclic_force_eigenvalue_to_centered β y hCY 0 (by simpa only [zero_mul] using hFy)
  have hFx (i : Fin 3) : triangleCyclicWeightedForce w x i =
      (a ^ 2 * (p : K) * ((p : K) - (N : K))) * x i := by
    have hh := hfX i
    rw [hTime] at hh
    exact hh.coeff.symm.trans (hdX i).coeff
  have hFy (i : Fin 3) : triangleCyclicWeightedForce w y i =
      (a ^ 2 * (q : K) * ((q : K) - (N : K))) * y i := by
    have hh := hfY i
    rw [hTime] at hh
    exact hh.coeff.symm.trans (hdY i).coeff
  obtain ⟨hp', hq', hC, _, ratio, hRatio, hRel⟩ :=
    true_triple_leading_balance_profile N p q s hN hOrder hTime a ha β X Y hβ hProd hU
      (centeredOfCyclicDifferences_sum x) (centeredOfCyclicDifferences_sum y)
      (cyclic_force_eigenvalue_to_centered β x hCX _ hFx)
      (cyclic_force_eigenvalue_to_centered β y hCY _ hFy)
  refine ⟨hTime, hp', hq', hC, ratio, hRatio, fun i => ?_⟩
  have hx (j : Fin 3) : triangleCircularDifferences X j = x j := congrFun hDX j
  have hy (j : Fin 3) : triangleCircularDifferences Y j = y j := congrFun hDY j
  fin_cases i
  · change y 0 = ratio * x 0
    rw [← hx 0, ← hy 0]
    change Y 1 - Y 0 = ratio * (X 1 - X 0)
    rw [hRel, hRel, mul_sub]
  · change y 1 = ratio * x 1
    rw [← hx 1, ← hy 1]
    change Y 2 - Y 1 = ratio * (X 2 - X 1)
    rw [hRel, hRel, mul_sub]
  · change y 2 = ratio * x 2
    rw [← hx 2, ← hy 2]
    change Y 0 - Y 2 = ratio * (X 0 - X 2)
    rw [hRel, hRel, mul_sub]

set_option maxHeartbeats 7600000 in
/-- A true triple's cyclic force equations determine the time order
and the proportional leading circular columns. -/
theorem true_triple_profile_of_relative_forces
    {K : Type*} [Field K] [CharZero K] (N : ℤ) (hN : 0 < N)
    (a : K) (ha : a ≠ 0)
    (p q s : Fin 3 → ℤ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hOrders : ∀ i, p i + q i = 2 * s i)
    (X Y R F G E H : Fin 3 → K⸨X⸩) (x y β : Fin 3 → K)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, LaurentTermAt (X i) (p i) (x i)) (hY : ∀ i, LaurentTermAt (Y i) (q i) (y i))
    (hR : ∀ i, LaurentTermAt (R i) (s i) (β i))
    (hSq : ∀ i, β i ^ 2 = x i * y i)
    (hSX : ∑ i, X i = 0) (hSY : ∑ i, Y i = 0)
    (hPotential : LaurentTermAt (∑ i, (R i)⁻¹) 0 ((∑ i, (R i)⁻¹).coeff 0))
    (hdX : ∀ i, LaurentTermAt (F i) (p i - 2 * N) ((a ^ 2 * (p i : K) * ((p i : K) - (N : K))) * x i))
    (hdY : ∀ i, LaurentTermAt (G i) (q i - 2 * N) ((a ^ 2 * (q i : K) * ((q i : K) - (N : K))) * y i))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (hFX : ∀ i, F i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (X j * (R j)⁻¹ ^ 3)) + E i)
    (hFY : ∀ i, G i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (Y j * (R j)⁻¹ ^ 3)) + H i) :
    3 * s 0 = 2 * N ∧ (∀ i, s i = s 0 ∧ p i = s 0 ∧ q i = s 0 ∧ β i ^ 3 = β 0 ^ 3) ∧
      ∃ k : K, k ≠ 0 ∧ ∀ i, y i = k * x i := by
  have hCommon := true_triple_common_length_order_of_relative_forces N hN a ha p q s hp hq hOrders
    X Y R F G E H x y β hx hy hβ hX hY hR hSX hSY hPotential hdX hdY hE hH hFX hFY
  have hOrd (i : Fin 3) : p i + q i = 2 * s 0 := (hOrders i).trans (congrArg (2 * ·) (hCommon i))
  obtain ⟨hpC, hqC⟩ := uniform_triangle_circular_orders p q (s 0) hOrd
    (triangle_circular_orders_no_unique_minimum X p x hx hX hSX)
    (triangle_circular_orders_no_unique_minimum Y q y hy hY hSY)
  have hs : 0 < s 0 := by have := hOrd 0; have := hp 0; have := hq 0; omega
  have hR' (i : Fin 3) : LaurentTermAt (R i) (s 0) (β i) := hCommon i ▸ hR i
  have hu : ∑ i, (β i)⁻¹ = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => (hR' i).inv (hβ i))
    exact h.coeff.symm.trans (hPotential.earlier (neg_lt_zero.mpr hs)).coeff
  have hX' (i : Fin 3) : LaurentTermAt (X i) (p 0) (x i) := hpC i ▸ hX i
  have hY' (i : Fin 3) : LaurentTermAt (Y i) (q 0) (y i) := hqC i ▸ hY i
  have hZero (Z : Fin 3 → K⸨X⸩) (z : Fin 3 → K) (r : ℤ)
      (hZ : ∀ i, LaurentTermAt (Z i) r (z i)) (hSum : ∑ i, Z i = 0) : ∑ i, z i = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => hZ i)
    simpa only [hSum, HahnSeries.coeff_zero] using h.coeff.symm
  have hForce (Z D L : Fin 3 → K⸨X⸩) (z : Fin 3 → K) (r : ℤ)
      (hr : r < 3 * s 0) (hZ : ∀ i, LaurentTermAt (Z i) r (z i))
      (hL : ∀ i, LaurentTermAt (L i) 0 ((L i).coeff 0))
      (hEq : ∀ i, D i =
        (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (Z j * (R j)⁻¹ ^ 3)) + L i)
      (i : Fin 3) :
      LaurentTermAt (D i) (r - 3 * s 0) (triangleCyclicWeightedForce (fun j => (β j)⁻¹ ^ 3) z i) := by
    have hTerm (j : Fin 3) :
        LaurentTermAt (HahnSeries.C (relative_triangle_force_weight i j : K) * (Z j * (R j)⁻¹ ^ 3))
          (r - 3 * s 0) (relative_triangle_force_weight i j * (z j * (β j)⁻¹ ^ 3)) := by
      have ht := (LaurentTermAt.const (relative_triangle_force_weight i j : K)).mul
        ((hZ j).mul ((hR' j).inv (hβ j)).cube)
      convert ht using 1
      omega
    have hSum := LaurentTermAt.finset_sum Finset.univ (fun j _ => hTerm j)
    have h := hSum.add ((hL i).earlier (by omega : r - 3 * s 0 < 0))
    rw [← hEq i, add_zero] at h
    let C : K →+* K⸨X⸩ := HahnSeries.C
    have he := triangleCyclicWeightedForce_eq_relative_sum (C ∘ fun j => (β j)⁻¹ ^ 3) (C ∘ z) i
    have hScalar : triangleCyclicWeightedForce (fun j => (β j)⁻¹ ^ 3) z i =
        ∑ j, relative_triangle_force_weight i j * (z j * (β j)⁻¹ ^ 3) := by
      apply HahnSeries.C_injective (Γ := ℤ)
      change C _ = C _
      simpa only [triangleCyclicWeightedForce, map_add C, map_mul C, map_neg C, map_sum C,
        Function.comp_apply] using he
    rw [hScalar]
    exact h
  have hp₀ := hp 0
  have hq₀ := hq 0
  have hS₀ := hOrd 0
  obtain ⟨hTime, hp', hq', hβ', hProp⟩ := true_triple_profile_of_relative_terms N (p 0) (q 0) (s 0)
    hN hp₀ hq₀ hS₀ a ha β x y F G hβ hSq hu (hZero X x _ hX' hSX) (hZero Y y _ hY' hSY)
    (fun i => hpC i ▸ hdX i) (fun i => hqC i ▸ hdY i)
    (hForce X F E x _ (by omega) hX' hE hFX) (hForce Y G H y _ (by omega) hY' hH hFY)
  exact ⟨hTime, fun i => ⟨hCommon i, (hpC i).trans hp', (hqC i).trans hq', hβ' i⟩, hProp⟩

end

end SaariVerification
