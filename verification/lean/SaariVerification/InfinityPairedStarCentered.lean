import SaariVerification.InfinityPairedTriangleGap

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped LaurentSeries BigOperators

variable {K : Type*} [Field K] [CharZero K] {D : K⸨X⸩ → K⸨X⸩} {I J U : K}

set_option maxHeartbeats 7000000 in
/-- With the outer minus coordinate fixed to one, the small centered
triangle column has the opposite order to the large column. The
exterior plus coordinate is regular by the inertia equation. -/
theorem paired_star_centered_geometry
    (T : LaurentCircularNewtonianSystem K D I J U)
    (p : ℤ) (x : Fin 4 → K) (hX : ∀ i, LaurentTermAt (T.x i) p (x i))
    (hx₀ : x 0 = 0) (hx₁ : x 1 ≠ 0) (hy₀ : T.y 0 = 1)
    (hW : ∀ i j, LaurentTermAt (T.w i j) 0 ((T.w i j).coeff 0))
    (hWN : ∀ a b : Fin 3, a ≠ b → (T.w a.succ b.succ).coeff 0 ≠ 0) :
    let X (i : Fin 3) := T.x i.succ + T.x 0 / 3
    let Y (i : Fin 3) := T.y i.succ + 1 / 3
    (∀ i, LaurentTermAt (X i) p (x i.succ)) ∧
      (∀ i, LaurentTermAt (Y i) (-p) ((Y i).coeff (-p))) ∧
      Function.Injective (fun i : Fin 3 => x i.succ) ∧
      (∑ i, X i) = 0 ∧ (∑ i, Y i) = 0 ∧
      (∑ i, X i * Y i) + (4 / 3) * T.x 0 = HahnSeries.C I ∧
      LaurentTermAt (T.x 0) 0 ((T.x 0).coeff 0) := by
  classical
  intro X Y
  have hThree : (3 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 3]
    exact (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := K))
      (HahnSeries.C (Γ := ℤ) (R := K)).injective).mpr (by norm_num)
  have hFour : (4 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 4]
    exact (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := K))
      (HahnSeries.C (Γ := ℤ) (R := K)).injective).mpr (by norm_num)
  have hC (c : K) : LaurentTermAt (HahnSeries.C c : K⸨X⸩) 0 c := LaurentTermAt.const c
  have hCdiv (a b : ℕ) :
      LaurentTermAt ((a : K⸨X⸩) / (b : K⸨X⸩)) 0 ((a : K) / (b : K)) := by
    simpa only [map_div₀, map_natCast] using hC ((a : K) / (b : K))
  have hOneThird : LaurentTermAt (1 / 3 : K⸨X⸩) 0 (1 / 3 : K) := by simpa only [Nat.cast_one, Nat.cast_ofNat] using hCdiv 1 3
  have hPlus (i : Fin 3) : LaurentTermAt (X i) p (x i.succ) := by
    have h := (hX 0).mul hOneThird
    rw [add_zero, hx₀, zero_mul, ← div_eq_mul_one_div] at h
    simpa only [X, add_zero] using (hX i.succ).add h
  have hCenterX : (∑ i : Fin 3, T.x i.succ) = -T.x 0 := by
    have h := T.centered_x
    rw [Fin.sum_univ_succ] at h
    exact eq_neg_of_add_eq_zero_right h
  have hCenterY : (∑ i : Fin 3, T.y i.succ) = -1 := by
    have h := T.centered_y
    rw [Fin.sum_univ_succ, hy₀] at h
    exact eq_neg_of_add_eq_zero_right h
  have hxCenter : (∑ i : Fin 3, x i.succ) = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => hX i)
    rw [T.centered_x] at h
    have h' : (∑ i, x i) = 0 := h.coeff.symm.trans (by simp)
    rwa [Fin.sum_univ_succ, hx₀, zero_add] at h'
  have hVar : ∃ a b : Fin 3, x a.succ ≠ x b.succ := by
    apply Classical.byContradiction
    intro hn
    have heq (a b : Fin 3) : x a.succ = x b.succ :=
      not_ne_iff.mp (fun hab => hn ⟨a, b, hab⟩)
    have he : (3 : K) * x 1 = 0 := by
      rw [Fin.sum_univ_three, heq 1 0, heq 2 0] at hxCenter
      change x 1 + x 1 + x 1 = 0 at hxCenter
      linear_combination hxCenter
    exact mul_ne_zero (by norm_num) hx₁ he
  let R (i j : Fin 3) := (T.w i.succ j.succ)⁻¹
  let r (i j : Fin 3) := ((T.w i.succ j.succ).coeff 0)⁻¹
  have hRT (a b : Fin 3) (h : a ≠ b) : LaurentTermAt (R a b) 0 (r a b) := by
    simpa only [neg_zero] using (hW a.succ b.succ).inv (hWN a b h)
  obtain ⟨hDistinct, hDiffY⟩ := paired_triangle_small_column_order
    (T.x ∘ Fin.succ) (T.y ∘ Fin.succ) (x ∘ Fin.succ) R r (fun i => hX i.succ) hRT
    (fun a b h => inv_ne_zero (hWN a b h)) (fun a b h => T.square _ _ (Fin.succ_injective _ |>.ne h)) hVar
  have hMinus (i : Fin 3) : LaurentTermAt (Y i) (-p) ((Y i).coeff (-p)) := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun j _ => hDiffY i j)
    have he : (∑ j : Fin 3, (T.y i.succ - T.y j.succ)) = 3 * Y i := by
      rw [Finset.sum_sub_distrib, hCenterY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Y]
      field_simp [hThree]
      ring
    change LaurentTermAt (∑ j : Fin 3, (T.y i.succ - T.y j.succ)) (-p) _ at h
    rw [he] at h
    have hT := hOneThird.mul h
    rw [zero_add, ← mul_assoc, show (1 / 3 : K⸨X⸩) * 3 = 1 by field_simp [hThree, hFour], one_mul] at hT
    exact ⟨hT.lower, rfl⟩
  have hXC : (∑ i, X i) = 0 := by
    simp only [X, Finset.sum_add_distrib, hCenterX, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hThree]
  have hYC : (∑ i, Y i) = 0 := by
    simp only [Y, Finset.sum_add_distrib, hCenterY, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hThree]
  have hInertia : (∑ i, X i * Y i) + (4 / 3) * T.x 0 = HahnSeries.C I := by
    have h := T.moment
    rw [Fin.sum_univ_succ] at h
    rw [hy₀, mul_one] at h
    change _ = HahnSeries.single 0 I
    rw [← h]
    simp only [Fin.sum_univ_three, X, Y] at hCenterX hCenterY ⊢
    linear_combination (norm := (field_simp [hThree]; ring))
      (3 : K⸨X⸩)⁻¹ * hCenterX + (T.x 0 / 3) * hCenterY
  refine ⟨hPlus, hMinus, hDistinct, hXC, hYC, hInertia, ?_⟩
  have hTriangle := LaurentTermAt.finset_sum Finset.univ (fun i _ => (hPlus i).mul (hMinus i))
  rw [add_neg_cancel] at hTriangle
  have hOut := (hC I).sub hTriangle
  have he : HahnSeries.C I - (∑ i, X i * Y i) = (4 / 3) * T.x 0 := by rw [← hInertia]; ring
  rw [he] at hOut
  have hThreeFourth : LaurentTermAt (3 / 4 : K⸨X⸩) 0 (3 / 4 : K) := by
    simpa only [Nat.cast_ofNat] using hCdiv 3 4
  have hRest := hThreeFourth.mul hOut
  rw [zero_add, ← mul_assoc, show (3 / 4 : K⸨X⸩) * (4 / 3) = 1 by field_simp [hThree, hFour], one_mul] at hRest
  exact ⟨hRest.lower, rfl⟩

end SaariVerification.LaurentCircularNewtonianSystem
