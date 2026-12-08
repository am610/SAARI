import SaariVerification.FiniteTrueTripleChartOrders
import SaariVerification.FiniteTriangleCenteredDynamics
import SaariVerification.FiniteTransverseTriangleNewtonianPotential

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

/-- A true triple divided by its common length monomial in both
circular components. The undivided outer center is regular. -/
structure CenteredTrueTriple {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    (S : FiniteLaurentNewtonianSystem k K D I J U) where
  m : ℕ
  positive_order : 0 < m
  u : Fin 3 → K⟦X⟧ˣ
  e : Fin 3 → K⟦X⟧ˣ
  x : Fin 3 → K⟦X⟧
  y : Fin 3 → K⟦X⟧
  wPlus : K⟦X⟧
  wMinus : K⟦X⟧
  centered_x : ∑ i, x i = 0
  centered_y : ∑ i, y i = 0
  position_x : S.x = Fin.cons (α := fun _ => K⟦X⟧) (3 * wPlus)
    (fun i => PowerSeries.X ^ (2 * m) * x i - wPlus)
  position_y : S.y = Fin.cons (α := fun _ => K⟦X⟧) (3 * wMinus)
    (fun i => PowerSeries.X ^ (2 * m) * y i - wMinus)
  inner_length : ∀ i : Fin 3,
    (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → K⟦X⟧) i =
      PowerSeries.X ^ (2 * m) * (u i : K⟦X⟧)
  outer_length : ∀ i : Fin 3, (e i : K⟦X⟧) = S.length 0 i.succ
  inner_square : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i
  outer_square : ∀ i, (e i : K⟦X⟧) ^ 2 =
    (4 * wPlus - PowerSeries.X ^ (2 * m) * x i) * (4 * wMinus - PowerSeries.X ^ (2 * m) * y i)
  signed_cubes : ∀ i, constantCoeff K (u i : K⟦X⟧) ^ 3 = constantCoeff K (u 0 : K⟦X⟧) ^ 3
  proportional_columns : ∃ g : K, g ≠ 0 ∧
    ∀ i, constantCoeff K (y i) = g * constantCoeff K (x i)

set_option maxHeartbeats 12600000 in
/-- The exact true-triple chart factors both centered circular
columns by the common inner signed-length monomial. -/
theorem exists_centered_true_triple {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i : Fin 3, ρ (S.x i.succ) = ρ (S.x 1)) →
      (∀ i : Fin 3, ρ (S.y i.succ) = ρ (S.y 1)) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ P : CenteredTrueTriple S, 3 * P.m = N := by
  intro t D ρ S hx hy hOuter
  let A := K⟦X⟧
  let f := HahnSeries.ofPowerSeries ℤ K
  let z := (PowerSeries.X : A)
  let r : Fin 3 → A := ![S.length 1 2, S.length 2 3, S.length 3 1]
  let d (P : Fin 4 → A) := triangleCircularDifferences (P ∘ Fin.succ)
  let e (i : Fin 3) := (hOuter i).unit
  have he (i : Fin 3) : (e i : A) = S.length 0 i.succ := (hOuter i).unit_spec
  let s := (f (r 0)).order
  obtain ⟨hTime, hOrd, g, hg, hProp⟩ := true_triple_inner_profile N hN a ha I J U S hx hy hOuter
  change 3 * s = 2 * (N : ℤ) at hTime
  have hNdiv : 3 ∣ N := by omega
  obtain ⟨m, hm⟩ := hNdiv
  have hm₀ : 0 < m := by omega
  have hTime' : s = ((2 * m : ℕ) : ℤ) := by push_cast; omega
  let l := 2 * m
  have hLengthOrd (i : Fin 3) : (f (r i)).order = (l : ℤ) := (hOrd i).1.trans hTime'
  have hXOrd (i : Fin 3) : (f (d S.x i)).order = (l : ℤ) := (hOrd i).2.1.trans hTime'
  have hYOrd (i : Fin 3) : (f (d S.y i)).order = (l : ℤ) := (hOrd i).2.2.1.trans hTime'
  have hr (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact S.length_ne_zero 1 2 (by decide)
    · exact S.length_ne_zero 2 3 (by decide)
    · exact S.length_ne_zero 3 1 (by decide)
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let dPart (v : A) := LaurentSeries.powerSeriesPart (f v : K⸨X⸩)
  have hFactor (v : A) (hv : (f v).order = (l : ℤ)) : v = z ^ l * dPart v := by
    apply hf
    exact (LaurentSeries.X_order_mul_powerSeriesPart hv.symm).symm
  have hLead (v : A) : ρ (dPart v) = (f v).leadingCoeff := by
    change ρ (LaurentSeries.powerSeriesPart (f v : K⸨X⸩)) = _
    rw [← coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero, HahnSeries.leadingCoeff_eq]
  have hUnit (i : Fin 3) : IsUnit (dPart (r i)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [isUnit_iff_ne_zero, hLead]
    exact HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero_iff f hf).mpr (hr i))
  let u (i : Fin 3) := (hUnit i).unit
  have hu (i : Fin 3) : (u i : A) = dPart (r i) := (hUnit i).unit_spec
  have hR (i : Fin 3) : r i = z ^ l * (u i : A) := by rw [hu, ← hFactor _ (hLengthOrd i)]
  let c := algebraMap k A (3 : k)⁻¹
  let w (P : Fin 4 → A) := c * P 0
  have hc : 3 * c = 1 := by
    rw [show (3 : A) = algebraMap k A 3 from (map_ofNat (algebraMap k A) 3).symm]
    simp only [c, ← map_mul, mul_inv_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
  have hz : z ^ l ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hColumn (P : Fin 4 → A) (hP : ∑ i, P i = 0)
      (ho : ∀ i, (f (d P i)).order = (l : ℤ)) :
      ∃ Q : Fin 3 → A, (∑ i, Q i) = 0 ∧
        P = Fin.cons (α := fun _ => A) (3 * w P) (fun i => z ^ l * Q i - w P) ∧
        (∀ i, ρ (triangleCircularDifferences Q i) = (f (d P i)).leadingCoeff) := by
    have hDvd (i : Fin 3) : z ^ l ∣ d P i :=
      ⟨dPart (d P i), hFactor _ (ho i)⟩
    obtain ⟨Q, hQ⟩ := Classical.axiomOfChoice
      (triangle_centered_column_dvd (k := k) (z ^ l) P hP (hDvd 0) (hDvd 2))
    change ∀ i : Fin 3, P i.succ + w P = z ^ l * Q i at hQ
    have hCenter : ∑ i : Fin 3, (P i.succ + w P) = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hP
      rw [Fin.sum_univ_three]
      change _ + _ + _ = 0
      dsimp only [w]
      linear_combination hP + P 0 * hc
    have hQSum : ∑ i, Q i = 0 := by
      apply mul_left_cancel₀ hz
      rw [Finset.mul_sum, mul_zero]
      simpa only [← hQ] using hCenter
    have hRep : P = Fin.cons (α := fun _ => A) (3 * w P) (fun i => z ^ l * Q i - w P) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change P 0 = 3 * (c * P 0)
        rw [← mul_assoc, hc, one_mul]
      · change P j.succ = z ^ l * Q j - w P
        rw [← hQ, add_sub_cancel_right]
    have hDiff (i j : Fin 3) : P i.succ - P j.succ = z ^ l * (Q i - Q j) := by
      rw [mul_sub, ← hQ, ← hQ, add_sub_add_right_eq_sub]
    refine ⟨Q, hQSum, hRep, fun i => ?_⟩
    have hdd (j : Fin 3) : d P j = z ^ l * triangleCircularDifferences Q j := by
      fin_cases j
      · exact hDiff 1 0
      · exact hDiff 2 1
      · exact hDiff 0 2
    have hh : z ^ l * triangleCircularDifferences Q i = z ^ l * dPart (d P i) :=
      (hdd i).symm.trans (hFactor _ (ho i))
    rw [mul_left_cancel₀ hz hh, hLead]
  obtain ⟨x, hX, hPX, hDX⟩ := hColumn S.x S.centered_x hXOrd
  obtain ⟨y, hY, hPY, hDY⟩ := hColumn S.y S.centered_y hYOrd
  have hInner (i : Fin 3) : (u i : A) ^ 2 = triangleEdgeProduct x y i := by
    have hSq (j : Fin 3) : r j ^ 2 = triangleEdgeProduct (S.x ∘ Fin.succ) (S.y ∘ Fin.succ) j := by
      fin_cases j
      · change (S.length 1 2) ^ 2 = triangleEdgeProduct (S.x ∘ Fin.succ) (S.y ∘ Fin.succ) 0
        rw [← S.length_symm 2 1]
        exact (S.length_sq 2 1).symm
      · change (S.length 2 3) ^ 2 = triangleEdgeProduct (S.x ∘ Fin.succ) (S.y ∘ Fin.succ) 1
        rw [← S.length_symm 3 2]
        exact (S.length_sq 3 2).symm
      · change (S.length 3 1) ^ 2 = triangleEdgeProduct (S.x ∘ Fin.succ) (S.y ∘ Fin.succ) 2
        rw [← S.length_symm 1 3]
        exact (S.length_sq 1 3).symm
    have hDiff (P : Fin 4 → A) (Q : Fin 3 → A)
        (hp : P = Fin.cons (α := fun _ => A) (3 * w P) (fun i => z ^ l * Q i - w P)) :
        ∀ i, d P i = z ^ l * triangleCircularDifferences Q i := by
      have h (i j : Fin 3) : P i.succ - P j.succ = z ^ l * (Q i - Q j) := by
        conv_lhs => rw [hp]
        simp only [Fin.cons_succ, sub_sub_sub_cancel_right, mul_sub]
      intro i
      fin_cases i
      · exact h 1 0
      · exact h 2 1
      · exact h 0 2
    have hh := hSq i
    rw [hR, triangle_edge_product_eq_circular_differences] at hh
    change (z ^ l * (u i : A)) ^ 2 = d S.x i * d S.y i at hh
    rw [hDiff S.x x hPX, hDiff S.y y hPY,
      mul_mul_mul_comm (z ^ l), ← pow_two, mul_pow] at hh
    rw [triangle_edge_product_eq_circular_differences]
    exact mul_left_cancel₀ (pow_ne_zero 2 hz) hh
  have hOuterSq (i : Fin 3) : (e i : A) ^ 2 =
      (4 * w S.x - z ^ l * x i) * (4 * w S.y - z ^ l * y i) := by
    rw [he, ← S.length_sq]
    have h (P : Fin 4 → A) (Q : Fin 3 → A)
        (hP : P = Fin.cons (α := fun _ => A) (3 * w P) (fun j => z ^ l * Q j - w P)) :
        P 0 - P i.succ = 4 * w P - z ^ l * Q i := by
      conv_lhs => rw [hP]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [h S.x x hPX, h S.y y hPY]
  have hCubes (i : Fin 3) : ρ (u i : A) ^ 3 = ρ (u 0 : A) ^ 3 := by
    rw [hu i, hu 0, hLead, hLead]
    exact (hOrd i).2.2.2
  have hCols (i : Fin 3) : ρ (y i) = g * ρ (x i) := by
    let X := ρ ∘ x
    let Y := ρ ∘ y
    have hX₀ : (∑ j, X j) = 0 := by simpa only [X, Function.comp_apply, map_sum, map_zero] using congrArg ρ hX
    have hY₀ : (∑ j, Y j) = 0 := by simpa only [Y, Function.comp_apply, map_sum, map_zero] using congrArg ρ hY
    have h (j : Fin 3) : triangleCircularDifferences Y j = g * triangleCircularDifferences X j := by
      have hXmap : triangleCircularDifferences X j = ρ (triangleCircularDifferences x j) :=
        (map_triangle_circular_differences ρ.toAddMonoidHom x j).symm
      have hYmap : triangleCircularDifferences Y j = ρ (triangleCircularDifferences y j) :=
        (map_triangle_circular_differences ρ.toAddMonoidHom y j).symm
      rw [hXmap, hYmap, hDX, hDY]
      exact hProp j
    have h₀ := h 0
    have h₁ := h 1
    change Y 1 - Y 0 = _ at h₀
    change _ = g * (X 1 - X 0) at h₀
    change Y 2 - Y 1 = g * (X 2 - X 1) at h₁
    rw [Fin.sum_univ_three] at hX₀ hY₀
    fin_cases i
    · change Y 0 = g * X 0
      linear_combination (hY₀ - g * hX₀ - 2 * h₀ - h₁) / 3
    · change Y 1 = g * X 1
      linear_combination (hY₀ - g * hX₀ + h₀ - h₁) / 3
    · change Y 2 = g * X 2
      linear_combination (hY₀ - g * hX₀ + h₀ + 2 * h₁) / 3
  exact ⟨⟨m, hm₀, u, e, x, y, w S.x, w S.y, hX, hY, hPX, hPY, hR, he, hInner, hOuterSq,
    hCubes, g, hg, hCols⟩, hm.symm⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
