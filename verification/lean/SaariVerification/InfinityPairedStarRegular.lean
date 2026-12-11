import SaariVerification.InfinityPairedStarOrders
import SaariVerification.InfinityPairedStarPrincipalParts
import SaariVerification.InfinityPairedStarEqualForce
import SaariVerification.InfinityStarCollinearTriangle

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 14000000 in
/-- At a polar star in the exterior gauge, the complementary partial
potentials agree and the total signed length has no pole. -/
theorem paired_gauged_star_total_length_regular
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (c : K⸨X⸩) (c₀ : K) (hc : LaurentTermAt c 0 c₀) (hc₀ : c₀ ≠ 0)
    (n : ℤ) (hn : 0 < n) {I J U : K}
    (T : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x : Fin 4 → K) (hX : ∀ i, LaurentTermAt (T.x i) (-(2 * n)) (x i))
    (hx₀ : x 0 = 0) (hx₁ : x 1 ≠ 0) (hy₀ : T.y 0 = 1)
    (hY : ∀ i : Fin 3, LaurentTermAt (T.y i.succ) 0 (-1 / 3 : K))
    (hω : LaurentTermAt T.angularRate 0 0)
    (hW : ∀ a b, LaurentTermAt (T.w a b) 0 ((T.w a b).coeff 0))
    (hPositive : ∀ i : Fin 3, 0 < (T.w 0 i.succ).order)
    (hMax₀ : (T.w 0 1).order = n) (hMax₁ : (T.w 0 2).order = n)
    (hMax₂ : (T.w 0 3).order ≤ n)
    (C : Fin 3 → ℝ) (hC : ∀ i, 0 < C i)
    (hPair : ∀ i : Fin 3, T.w 0 i.succ + T.innerOppositeReciprocal i =
      HahnSeries.C (algebraMap ℂ K (C i : ℂ))) :
    (∀ i, C i = C 0) ∧
      LaurentTermAt (∑ e, T.edge e) 0 ((∑ e, T.edge e).coeff 0) := by
  classical
  let cMap : ℝ →+* K := (algebraMap ℂ K).comp Complex.ofRealHom
  let B (i : Fin 3) := cMap (C i)
  let q := -(2 * n)
  let s (i : Fin 3) := T.w 0 i.succ
  let R (i : Fin 3) := (s i)⁻¹
  let v (i : Fin 3) := (s i).coeff n
  let a (i : Fin 3) := (v i)⁻¹
  let X (i : Fin 3) := T.x i.succ + T.x 0 / 3
  let Y (i : Fin 3) := T.y i.succ + 1 / 3
  let x' : Fin 3 → K := x ∘ Fin.succ
  let y' : Fin 3 → K := fun i => (Y i).coeff (-q)
  let C' : Fin 3 → ℝ := ![C 2, C 0, C 1]
  let E := ((q : K) * c₀) ^ 2
  obtain ⟨ho, hRes, hωn, hCompare⟩ := T.paired_star_common_pole_order c c₀ hc hc₀ n hn x
    hX hx₀ hx₁ hy₀ hY hω hW hPositive hMax₀ hMax₁ hMax₂ C hC hPair
  have hBN (i : Fin 3) : B i ≠ 0 := (map_ne_zero_iff cMap cMap.injective).mpr (hC i).ne'
  have hS (i : Fin 3) : LaurentTermAt (s i) n (v i) := by
    apply (LaurentTermAt.of_series (s i)).weaken
    exact (ho i).ge
  have hv (i : Fin 3) : v i ≠ 0 := by
    change (T.w 0 i.succ).coeff n ≠ 0
    rw [← ho i]
    exact HahnSeries.coeff_order_ne_zero (T.reciprocal_nonzero 0 i.succ (Fin.succ_ne_zero i).symm)
  have ha (i : Fin 3) : a i ≠ 0 := inv_ne_zero (hv i)
  have hR (i : Fin 3) : LaurentTermAt (R i) (-n) (a i) := (hS i).inv (hv i)
  have hw01 : (T.w 1 2).coeff 0 = B 2 := hRes 2
  have hw12 : (T.w 2 3).coeff 0 = B 0 := hRes 0
  have hw02 : (T.w 1 3).coeff 0 = B 1 := hRes 1
  have hWInner (i j : Fin 3) (hij : i ≠ j) : (T.w i.succ j.succ).coeff 0 ≠ 0 := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hw01.symm ▸ hBN 2
      | exact hw12.symm ▸ hBN 0
      | exact hw02.symm ▸ hBN 1
      | rw [T.symmetric]; first | exact hw01.symm ▸ hBN 2 | exact hw12.symm ▸ hBN 0 | exact hw02.symm ▸ hBN 1
  obtain ⟨hXc, hYc, _, hCX, hCY, _, hX₀⟩ :=
    T.paired_star_centered_geometry q x hX hx₀ hx₁ hy₀ hW hWInner
  have hYReg (i : Fin 4) : LaurentTermAt (T.y i) 0 ((T.y i).coeff 0) := by
    refine Fin.cases ?_ (fun j => ⟨(hY j).lower, rfl⟩) i
    rw [hy₀]
    have h := LaurentTermAt.const (1 : K)
    rw [HahnSeries.single_zero_one] at h
    exact ⟨h.lower, rfl⟩
  obtain ⟨hFX, hFY⟩ := T.paired_star_inner_force_multipliers c c₀ hc q n (by dsimp only [q]; omega)
    hn x' y' (cMap ∘ C') (fun i => hX i.succ) hX₀ hYc hYReg hωn hS hW hw01 hw12 hw02
  have hFY' := hFY (show -q < 3 * n by dsimp only [q]; omega)
  have hCX' : ∑ i, x' i = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => hXc i)
    rw [show (∑ i, X i) = 0 from hCX] at h
    exact h.coeff.symm.trans (by simp)
  have hCY' : ∑ i, y' i = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => hYc i)
    rw [show (∑ i, Y i) = 0 from hCY] at h
    exact h.coeff.symm.trans (by simp)
  have hYout (i : Fin 3) : LaurentTermAt (T.y i.succ - T.y 0) 0 (-4 / 3 : K) := by
    have hOne : LaurentTermAt (T.y 0) 0 1 := by
      rw [hy₀]
      simpa only [HahnSeries.single_zero_one] using LaurentTermAt.const (1 : K)
    convert (hY i).sub hOne using 1
    ring
  have hRSq (i : Fin 3) : R i ^ 2 = (T.x i.succ - T.x 0) * (T.y i.succ - T.y 0) := by
    have h := T.square 0 i.succ ((Fin.succ_ne_zero i).symm)
    change R i ^ 2 = _
    linear_combination -h
  have hOuterSq (i : Fin 3) : a i ^ 2 = (-4 / 3 : K) * x' i := by
    have h := (((hX i.succ).sub (hX₀.earlier (show -(2 * n) < 0 by omega))).mul (hYout i))
    rw [← hRSq i, add_zero] at h
    have h' := (hR i).sq
    have hEx : 2 * -n = -(2 * n) := by omega
    rw [hEx] at h'
    simpa only [sub_zero, mul_comm] using h'.coeff.symm.trans h.coeff
  have hxNZ (i : Fin 3) : x' i ≠ 0 := fun hz => pow_ne_zero 2 (ha i) (by rw [hOuterSq, hz, mul_zero])
  let b (i : Fin 3) := (C' i)⁻¹
  have hC' (i : Fin 3) : 0 < C' i := by
    fin_cases i
    · exact hC 2
    · exact hC 0
    · exact hC 1
  have hb (i : Fin 3) : 0 < b i := inv_pos.mpr (hC' i)
  have hInnerSq (i : Fin 3) : (cMap (b i)) ^ 2 = triangleEdgeProduct x' y' i := by
    have hE {j l : Fin 3} (hj : j ≠ l) (hi : (T.w j.succ l.succ).coeff 0 = cMap (C' i)) :
        (x' j - x' l) * (y' j - y' l) = cMap (b i) ^ 2 := by
      have h := ((hXc j).sub (hXc l)).mul ((hYc j).sub (hYc l))
      have hh := ((hW j.succ l.succ).inv (hWInner j l hj)).sq
      simp only [neg_zero, mul_zero] at hh
      have he : (X j - X l) * (Y j - Y l) = (T.w j.succ l.succ)⁻¹ ^ 2 := by
        simp only [X, Y, add_sub_add_right_eq_sub]
        exact T.square _ _ ((Fin.succ_injective _).ne hj)
      change LaurentTermAt ((X j - X l) * (Y j - Y l)) (q + -q) _ at h
      rw [he, add_neg_cancel] at h
      exact h.coeff.symm.trans (by simpa only [hi, b, map_inv₀] using hh.coeff)
    have hIndex : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
    rcases hIndex with rfl | rfl | rfl
    · exact (hE (j := 1) (l := 0) (by decide) (by change (T.w 2 1).coeff 0 = B 2; rw [T.symmetric 2 1, hw01])).symm
    · exact (hE (j := 2) (l := 1) (by decide) (by change (T.w 3 2).coeff 0 = B 0; rw [T.symmetric 3 2, hw12])).symm
    · exact (hE (j := 0) (l := 2) (by decide) hw02).symm
  have hMap (i : Fin 3) : algebraMap ℂ K (((b i)⁻¹ ^ 3 : ℝ) : ℂ) = (cMap (C' i)) ^ 3 := by
    change cMap ((b i)⁻¹ ^ 3) = _
    simp only [b, inv_inv, map_pow]
  obtain ⟨h01, h12⟩ := positive_triangle_common_eigenvalue_weights b hb x' y' E hCX' hCY' hxNZ
    hInnerSq (fun i => by simpa only [hMap] using hFX i) (fun i => by simpa only [hMap] using hFY' i)
  have hCubeInjective {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u ^ 3 = v ^ 3) : u = v := by
    rcases lt_trichotomy u v with h | h | h
    · exact (ne_of_lt (pow_lt_pow_left₀ h hu.le (by decide : 3 ≠ 0)) he).elim
    · exact h
    · exact (ne_of_lt (pow_lt_pow_left₀ h hv.le (by decide : 3 ≠ 0)) he.symm).elim
  have hCommon (i : Fin 3) : C i = C 0 := by
    fin_cases i
    · rfl
    · exact (hCubeInjective (hC 0) (hC 1) (by simpa only [b, inv_inv] using h12)).symm
    · exact hCubeInjective (hC 2) (hC 0) (by simpa only [b, inv_inv] using h01)
  let A := B 0
  have hA : A ≠ 0 := hBN 0
  have hB (i : Fin 3) : B i = A := congrArg cMap (hCommon i)
  have hMap' (i : Fin 3) : cMap (C' i) = A := by
    fin_cases i
    · exact hB 2
    · rfl
    · exact hB 1
  have hE : E = -3 * A ^ 3 := by
    have h := hFX 0
    change triangleWeightedForce (fun i => (cMap (C' i)) ^ 3) x' 0 = E * x' 0 at h
    simp only [hMap', triangleWeightedForce, Matrix.cons_val_zero, Matrix.head_cons] at h
    rw [Fin.sum_univ_three] at hCX'
    apply mul_right_cancel₀ (hxNZ 0)
    linear_combination -h + A ^ 3 * hCX'
  have hBalanced : (∑ i, v i) = 0 := by
    have he : (((2 * n : ℤ) : K) * c₀) ^ 2 = -3 * A ^ 3 := by
      simpa only [E, q, Int.cast_neg, neg_mul, neg_sq] using hE
    have hBA (i : Fin 3) : algebraMap ℂ K (C i : ℂ) = A := hB i
    exact paired_star_reciprocal_sum_zero_of_equal_weights n c₀ A hA v he (by simpa only [hBA] using hCompare)
  have haBalanced : ∑ i, a i = 0 := by
    apply signed_star_residue_sum_zero a ha
    · simp only [hOuterSq, ← Finset.mul_sum, hCX', mul_zero]
    · simpa only [a, inv_inv] using hBalanced
  have hInnerCorr (i j : Fin 3) (hij : i ≠ j) :
      LaurentTermAt (T.w i.succ j.succ - HahnSeries.C A) n
        ((T.w i.succ j.succ - HahnSeries.C A).coeff n) := by
    have hOpp (l : Fin 3) : LaurentTermAt (T.innerOppositeReciprocal l - HahnSeries.C A) n (-(v l)) := by
      have h := hPair l
      change s l + T.innerOppositeReciprocal l = HahnSeries.C (B l) at h
      rw [hB] at h
      have he : T.innerOppositeReciprocal l - HahnSeries.C A = -s l := by linear_combination h
      rw [he]
      exact (hS l).neg
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact ⟨(hOpp 0).lower, rfl⟩
      | exact ⟨(hOpp 1).lower, rfl⟩
      | exact ⟨(hOpp 2).lower, rfl⟩
      | rw [T.symmetric]; first | exact ⟨(hOpp 0).lower, rfl⟩ | exact ⟨(hOpp 1).lower, rfl⟩ | exact ⟨(hOpp 2).lower, rfl⟩
  have hDefect := T.paired_star_equal_force_defect c c₀ A hc (-n) (by omega)
    x' (by simpa only [mul_neg, Function.comp_apply] using fun i : Fin 3 => hX i.succ)
    hX₀ (by simpa only [mul_neg, neg_mul, neg_neg] using hωn)
    (by simpa only [neg_neg] using hS) (fun i j => hW i.succ j.succ)
    (by simpa only [neg_neg] using hInnerCorr)
  have hTail (i : Fin 3) : LaurentTermAt ((T.y i.succ - T.y 0) - HahnSeries.C (-4 / 3 : K))
      (-(2 * -n)) (((T.y i.succ - T.y 0) - HahnSeries.C (-4 / 3 : K)).coeff (-(2 * -n))) := by
    have he : (T.y i.succ - T.y 0) - HahnSeries.C (-4 / 3 : K) = Y i := by
      rw [hy₀, map_div₀, map_neg, map_ofNat, map_ofNat]
      dsimp only [Y]
      have h3 : (3 : K⸨X⸩) ≠ 0 := by
        rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 3]
        exact (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := K))
          (HahnSeries.C (Γ := ℤ) (R := K)).injective).mpr (by norm_num)
      field_simp [h3]
      ring
    rw [he]
    simpa only [q, mul_neg, neg_neg] using hYc i
  have hTerm := paired_star_length_sum_regular_of_euler_modes (k := ℂ) c (T.x 0) c₀ hc hc₀
    (-n) (by omega) (-4 / 3 : K) (by norm_num) (T.x ∘ Fin.succ) (fun i => T.y i.succ - T.y 0) R x' a ha
    hX₀ (by simpa only [mul_neg, Function.comp_apply] using fun i : Fin 3 => hX i.succ) hYout hTail hR
    hRSq haBalanced
  have hRsum : LaurentTermAt (∑ i, R i) 0 ((∑ i, R i).coeff 0) := by
    apply hTerm
    intro i
    have he : (((2 * -n : ℤ) : K) * c₀) ^ 2 = -3 * A ^ 3 := by
      simpa only [E, q, mul_neg] using hE
    simpa only [he] using hDefect i
  have hBounded (i : Fin 3) :
      LaurentTermAt (T.innerOppositeReciprocal i)⁻¹ 0 (((T.innerOppositeReciprocal i)⁻¹).coeff 0) := by
    have hInv (j l : Fin 4) (hr : (T.w j l).coeff 0 ≠ 0) :
        LaurentTermAt (T.w j l)⁻¹ 0 (((T.w j l)⁻¹).coeff 0) := by
      have h := (hW j l).inv hr
      rw [neg_zero] at h
      exact ⟨h.lower, rfl⟩
    fin_cases i
    · exact hInv 2 3 (hw12.symm ▸ hBN 0)
    · exact hInv 1 3 (hw02.symm ▸ hBN 1)
    · exact hInv 1 2 (hw01.symm ▸ hBN 2)
  have hAll : (∑ e, T.edge e) = (∑ i, R i) + ∑ i, (T.innerOppositeReciprocal i)⁻¹ := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (T.w 0 1)⁻¹ + ((T.w 0 2)⁻¹ + ((T.w 0 3)⁻¹ + ((T.w 1 2)⁻¹ +
      ((T.w 1 3)⁻¹ + (T.w 2 3)⁻¹)))) =
        ((T.w 0 1)⁻¹ + ((T.w 0 2)⁻¹ + (T.w 0 3)⁻¹)) +
        ((T.w 2 3)⁻¹ + ((T.w 1 3)⁻¹ + (T.w 1 2)⁻¹))
    ring
  refine ⟨hCommon, ?_⟩
  rw [hAll]
  exact ⟨(hRsum.add (LaurentTermAt.finset_sum Finset.univ (fun i _ => hBounded i))).lower, rfl⟩

end SaariVerification.LaurentCircularNewtonianSystem
