import SaariVerification.InfinityPairedStarRegular
import SaariVerification.InfinityPairedStarOrientation

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 13000000 in
/-- In an ordered polar star, orienting the large and small columns
and gauging by the outer minus coordinate gives a regular total length. -/
private theorem ordered_paired_star_regular
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (c : K⸨X⸩) (j n : ℤ) (hn : 0 < n) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K}
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ i, LaurentTermAt (S.x i) (-n) (x i)) (hY : ∀ i, LaurentTermAt (S.y i) (-n) (y i))
    (hR : ∀ e, LaurentTermAt (S.edge e) (-n) (r e))
    (hPole : ∀ e, (S.edge e).order < 0 ↔ e.val < 3)
    (hMax : ∀ e, e.val < 2 → r e ≠ 0)
    (w : K) (hw : w ≠ 0) (hx₀ : x 0 = 0) (hy₀ : y 0 = -3 * w)
    (hy : ∀ i : Fin 3, y i.succ = w) (hx₁ : x 1 ≠ 0)
    (hW : ∀ a b, LaurentTermAt (S.w a b) 0 ((S.w a b).coeff 0))
    (C : Fin 6 → ℝ) (hC : ∀ e, 0 < C e)
    (hPair : ∀ e, S.reciprocal e + S.reciprocal e.rev =
      HahnSeries.C (algebraMap ℂ K (C e : ℂ))) :
    (∀ i : Fin 3, C (i.castLE (by decide : 3 ≤ 6)) = C 0) ∧
      LaurentTermAt (∑ e, S.edge e) 0 ((∑ e, S.edge e).coeff 0) := by
  letI : Module ℂ K⸨X⸩ := Algebra.toModule
  let D := scaledLaurentEuler c (0 : Derivation ℂ K K)
  let B (e : Fin 6) := algebraMap ℂ K (C e : ℂ)
  obtain ⟨hOut, h01, h12, h02⟩ := S.polar_star_reciprocal_residues B hPair hPole
  have hyN : y 0 ≠ 0 := by rw [hy₀]; exact mul_ne_zero (by norm_num) hw
  obtain ⟨hj, hω, hω₀⟩ := S.paired_star_logarithmic_time c (-n) j (neg_lt_zero.mpr hn)
    hc hc₀ x y hX hY hx₀ hyN 0 hx₁ hW hOut
    (fun i => C (![2, 0, 1] i)) (fun i => hC _) h01 h12 h02
  have hCterm : LaurentTermAt c 0 (c.coeff 0) := LaurentTermAt.of_coeffs (by simpa only [hj] using hc)
  have hC₀ : c.coeff 0 ≠ 0 := by simpa only [hj] using hc₀
  let h := S.y 0
  have hh : h ≠ 0 := (hY 0).ne_zero hyN
  let T := S.gauge (k := ℂ) D h hh
  let x' (i : Fin 4) := y 0 * x i
  have hX' (i : Fin 4) : LaurentTermAt (T.x i) (-(2 * n)) (x' i) := by
    change LaurentTermAt (h * S.x i) _ _
    convert (hY 0).mul (hX i) using 1 <;> omega
  have hx'₀ : x' 0 = 0 := by simp only [x', hx₀, mul_zero]
  have hx'₁ : x' 1 ≠ 0 := mul_ne_zero hyN hx₁
  have hy'₀ : T.y 0 = 1 := inv_mul_cancel₀ hh
  have hY' (i : Fin 3) : LaurentTermAt (T.y i.succ) 0 (-1 / 3 : K) := by
    change LaurentTermAt (h⁻¹ * S.y i.succ) _ _
    have hT := ((hY 0).inv hyN).mul (hY i.succ)
    simp only [neg_neg, add_neg_cancel, hy i, hy₀] at hT
    convert hT using 1
    field_simp [hw] <;> ring
  have hω' : LaurentTermAt T.angularRate 0 0 := by
    have he : LaurentTermAt S.angularRate 0 (((-n : ℤ) : K) * c.coeff 0) :=
      ⟨(LaurentTermAt.of_coeffs hω).lower, hω₀⟩
    have hd := ((hY 0).derivative_over (k := ℂ) hCterm).mul ((hY 0).inv hyN)
    simp only [add_zero, neg_neg, neg_add_cancel] at hd
    have he' : c.coeff 0 * (((-n : ℤ) : K) * y 0) * (y 0)⁻¹ =
        ((-n : ℤ) : K) * c.coeff 0 := by field_simp [hyN] <;> ring
    rw [he'] at hd
    change LaurentTermAt (S.angularRate - D h / h) 0 0
    simpa only [div_eq_mul_inv, sub_self] using he.sub hd
  let C' (i : Fin 3) := C (i.castLE (by decide : 3 ≤ 6))
  have hPair' (i : Fin 3) : T.w 0 i.succ + T.innerOppositeReciprocal i =
      HahnSeries.C (algebraMap ℂ K (C' i : ℂ)) := by
    fin_cases i
    · exact hPair 0
    · exact hPair 1
    · exact hPair 2
  have hInvOrder (e : Fin 6) : (S.reciprocal e).order = -(S.edge e).order := by
    rw [S.reciprocal_eq_inv_edge]
    exact ((LaurentTermAt.of_series (S.edge e)).inv
      (HahnSeries.leadingCoeff_ne_iff.mpr (S.edge_nonzero e))).order_eq
      (inv_ne_zero (HahnSeries.leadingCoeff_ne_iff.mpr (S.edge_nonzero e)))
  have hPositive (i : Fin 3) : 0 < (T.w 0 i.succ).order := by
    have he : (S.reciprocal (i.castLE (by decide : 3 ≤ 6))).order = (T.w 0 i.succ).order := by
      fin_cases i <;> rfl
    rw [← he, hInvOrder]
    exact neg_pos.mpr ((hPole _).mpr i.isLt)
  have hMax' (e : Fin 6) (he : e.val < 2) : (S.reciprocal e).order = n := by
    rw [hInvOrder, (hR e).order_eq (hMax e he), neg_neg]
  have hMax₂ : (S.reciprocal 2).order ≤ n := by
    rw [hInvOrder]
    exact neg_le_of_neg_le ((hR 2).index_le (S.edge_nonzero 2))
  exact T.paired_gauged_star_total_length_regular c (c.coeff 0) hCterm hC₀ n hn x'
    hX' hx'₀ hx'₁ hy'₀ hY' hω' hW hPositive (hMax' 0 (by decide)) (hMax' 1 (by decide))
    hMax₂ C' (fun i => hC _) hPair'

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 13000000 in
/-- At an infinity Laurent chart with positive constant complementary
potentials and bounded reciprocals, the paired constants all agree
and the total signed length has no pole. -/
theorem paired_potential_chart_total_length_regular
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (c : K⸨X⸩) (n j : ℤ) (hn : 0 < n) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K}
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ i, LaurentTermAt (S.x i) (-n) (x i)) (hY : ∀ i, LaurentTermAt (S.y i) (-n) (y i))
    (hR : ∀ e, LaurentTermAt (S.edge e) (-n) (r e)) (hAny : ∃ e, r e ≠ 0)
    (hW : ∀ a b, LaurentTermAt (S.w a b) 0 ((S.w a b).coeff 0))
    (C : Fin 6 → ℝ) (hC : ∀ e, 0 < C e)
    (hPair : ∀ e, S.reciprocal e + S.reciprocal e.rev =
      HahnSeries.C (algebraMap ℂ K (C e : ℂ))) :
    (∀ e, C e = C 0) ∧
      LaurentTermAt (∑ e, S.edge e) 0 ((∑ e, S.edge e).coeff 0) := by
  let B (e : Fin 6) := algebraMap ℂ K (C e : ℂ)
  have hB (e : Fin 6) : B e ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr (Complex.ofReal_ne_zero.mpr (hC e).ne')
  obtain ⟨σ, hPole, hMax⟩ := S.paired_potentials_polar_star c (-n) j (neg_lt_zero.mpr hn) hc hc₀
    x y r hX hY hR hAny hW B hB hPair
  let T := S.relabel σ
  let P := fourEdgeOrder σ
  let X := x ∘ σ
  let Y := y ∘ σ
  let R := r ∘ P
  let C' := C ∘ P
  have hXR (i : Fin 4) : LaurentTermAt (T.x i) (-n) (X i) := hX (σ i)
  have hYR (i : Fin 4) : LaurentTermAt (T.y i) (-n) (Y i) := hY (σ i)
  have hRR (e : Fin 6) : LaurentTermAt (T.edge e) (-n) (R e) := by
    rw [S.edge_relabel]
    exact hR (P e)
  have hWR (i l : Fin 4) : LaurentTermAt (T.w i l) 0 ((T.w i l).coeff 0) := hW (σ i) (σ l)
  have hPairR (e : Fin 6) : T.reciprocal e + T.reciprocal e.rev =
      HahnSeries.C (algebraMap ℂ K (C' e : ℂ)) := S.pair_potentials_relabel σ B hPair e
  have hLocal : (∀ i : Fin 3, C' (i.castLE (by decide : 3 ≤ 6)) = C' 0) ∧
      LaurentTermAt (∑ e, T.edge e) 0 ((∑ e, T.edge e).coeff 0) := by
    rcases T.paired_star_leading_orientation (-n) (neg_lt_zero.mpr hn) X Y R hXR hYR hRR hPole hMax with
      ⟨w, hw, hx₀, hy₀, hy, hx₁⟩ | ⟨w, hw, hy₀, hx₀, hx, hy₁⟩
    · exact ordered_paired_star_regular c j n hn hc hc₀ T X Y R hXR hYR hRR hPole hMax
        w hw hx₀ hy₀ hy hx₁ hWR C' (fun e => hC _) hPairR
    · exact ordered_paired_star_regular c j n hn hc hc₀ T.exchange Y X R hYR hXR hRR hPole hMax
        w hw hy₀ hx₀ hx hy₁ hWR C' (fun e => hC _) hPairR
  have hRev (e : Fin 6) : C' e.rev = C' e := by
    have h := hPairR e.rev
    rw [Fin.rev_rev, add_comm] at h
    have he := h.symm.trans (hPairR e)
    exact Complex.ofReal_injective ((algebraMap ℂ K).injective
      ((HahnSeries.C (Γ := ℤ) (R := K)).injective he))
  have hAll (e : Fin 6) : C' e = C' 0 := by
    by_cases he : e.val < 3
    · exact hLocal.1 ⟨e.val, he⟩
    · have he' : e.rev.val < 3 := by have h := Fin.val_rev e; have h' := e.isLt; omega
      exact (hRev e).symm.trans (hLocal.1 ⟨e.rev.val, he'⟩)
  have hAll' (e : Fin 6) : C e = C' 0 := by
    have he := hAll (P.symm e)
    change C (P (P.symm e)) = C' 0 at he
    rwa [P.apply_symm_apply] at he
  refine ⟨fun e => (hAll' e).trans (hAll' 0).symm, ?_⟩
  have hEq : (∑ e, T.edge e) = ∑ e, S.edge e := by
    simp only [T, S.edge_relabel]
    exact Equiv.sum_comp P S.edge
  exact hEq ▸ hLocal.2

end SaariVerification.LaurentCircularNewtonianSystem
