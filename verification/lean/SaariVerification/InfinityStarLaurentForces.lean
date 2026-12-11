import SaariVerification.InfinityStarLaurentComparison
import SaariVerification.InfinityLaurentSystem

namespace SaariVerification

open scoped BigOperators LaurentSeries

/-- The outer center product carries the total inertia after subtracting
the three inner pair products. -/
theorem star_outer_center_product {R : Type*} [CommRing R] (X Y : Fin 4 → R)
    (hx : ∑ i, X i = 0) (hy : ∑ i, Y i = 0) :
    4 * (X 0 * Y 0) = 3 * (∑ i, X i * Y i) -
      ((X 1 - X 2) * (Y 1 - Y 2) + (X 2 - X 3) * (Y 2 - Y 3) + (X 3 - X 1) * (Y 3 - Y 1)) := by
  simp only [Fin.sum_univ_four] at hx hy ⊢
  linear_combination Y 0 * hx - (X 1 + X 2 + X 3) * hy

/-- A natural-number scalar has its leading Laurent coefficient at exponent zero. -/
theorem laurent_nat_constant_term {K : Type*} [Field K] (n : ℕ) :
    LaurentTermAt (n : K⸨X⸩) 0 (n : K) := by
  have h : (n : K⸨X⸩) = HahnSeries.single 0 (n : K) := by
    simpa only [HahnSeries.C_apply] using (map_natCast (HahnSeries.C (Γ := ℤ) (R := K)) n).symm
  rw [h]
  exact LaurentTermAt.const _

set_option maxHeartbeats 4300000 in
/-- The orders of the raw outer coordinates are opposite when all three
internal signed lengths vanish. -/
theorem LaurentCircularNewtonianSystem.star_outer_orders {K : Type*} [Field K] [CharZero K]
    {D : K⸨X⸩ → K⸨X⸩} {I J U : K} (S : LaurentCircularNewtonianSystem K D I J U)
    (hI : I ≠ 0) (p s : ℤ) (hs : 0 < s) (a b d w : K) (hw : w ≠ 0)
    (h1 : LaurentTermAt (S.edge 3) s a) (h2 : LaurentTermAt (S.edge 5) s b)
    (h3 : LaurentTermAt (S.edge 4) s d) (hY0 : LaurentTermAt (S.y 0) p w) :
    ∃ v : K, v ≠ 0 ∧ LaurentTermAt (S.x 0) (-p) v := by
  have hNorm := star_outer_center_product S.x S.y S.centered_x S.centered_y
  have hReverse : (S.x 3 - S.x 1) * (S.y 3 - S.y 1) = (S.x 1 - S.x 3) * (S.y 1 - S.y 3) := by ring
  rw [S.moment, S.square 1 2 (by decide), S.square 2 3 (by decide), hReverse, S.square 1 3 (by decide)] at hNorm
  have hComp := (((h1.sq.add h2.sq).add h3.sq).earlier (show (0 : ℤ) < 2 * s by omega))
  have hTerm : LaurentTermAt (4 * (S.x 0 * S.y 0)) 0 (3 * I) := by
    rw [hNorm]
    simpa only [Nat.cast_ofNat, zero_add, sub_zero] using
      ((laurent_nat_constant_term (K := K) 3).mul (LaurentTermAt.const I)).sub hComp
  have h₃I : 3 * I ≠ 0 := mul_ne_zero (by norm_num) hI
  have hPair := right_ne_zero_of_mul (hTerm.ne_zero h₃I)
  have hOrder := hTerm.order_eq h₃I
  rw [HahnSeries.order_mul (left_ne_zero_of_mul (hTerm.ne_zero h₃I)) hPair] at hOrder
  have hFour : (4 : K⸨X⸩).order = 0 := (laurent_nat_constant_term (K := K) 4).order_eq (by norm_num)
  have hProdOrder : (S.x 0 * S.y 0).order = 0 := by rw [hFour, zero_add] at hOrder; exact hOrder
  have hXOrder : (S.x 0).order = -p := by
    rw [HahnSeries.order_mul (left_ne_zero_of_mul hPair) (right_ne_zero_of_mul hPair), hY0.order_eq hw] at hProdOrder
    omega
  exact ⟨(S.x 0).leadingCoeff, HahnSeries.leadingCoeff_ne_iff.mpr (left_ne_zero_of_mul hPair),
    hXOrder ▸ LaurentTermAt.of_series (S.x 0)⟩

set_option maxHeartbeats 4500000 in
/-- Removing the mean of the inner triangle leaves its internal circular
force and an exterior correction of higher Laurent order. -/
theorem star_inner_laurent_force_term {K : Type*} [Field K] [CharZero K]
    (T : K⸨X⸩ →+ K⸨X⸩) (X : Fin 4 → K⸨X⸩) (W : Fin 4 → Fin 4 → K⸨X⸩)
    (p s d : ℤ) (hOrder : d - 3 * s < -2 * p)
    (a : Fin 4 → K) (hX : ∀ i, LaurentTermAt (X i) p (a i))
    (hOuter : ∀ i : Fin 3, LaurentTermAt (W 0 i.succ) (-p) ((W 0 i.succ).coeff (-p)))
    (hSym : ∀ i l, W i l = W l i)
    (hThird : ∀ u : K⸨X⸩, T (u / 3) = T u / 3)
    (hNewton : ∀ i, T (T (X i)) = ∑ l, (X l - X i) * W i l ^ 3)
    (x β : Fin 3 → K) :
    let Y (i : Fin 3) := X i.succ + X 0 / 3
    let γ : Fin 3 → Fin 3 → K := ![![0, (β 0)⁻¹, (β 2)⁻¹], ![(β 0)⁻¹, 0, (β 1)⁻¹], ![(β 2)⁻¹, (β 1)⁻¹, 0]]
    (∀ i, LaurentTermAt (Y i) d (x i)) →
    (∀ i l : Fin 3, LaurentTermAt (W i.succ l.succ) (-s) (γ i l)) →
    (∀ i, LaurentTermAt (T (T (Y i))) (d - 3 * s) (triangleNewtonForce β x i)) ∧
      ∀ l < -2 * p, (T (T (X 0))).coeff l = 0 := by
  intro Y γ hY hW
  have hOuterForce (i : Fin 3) : LaurentTermAt ((X i.succ - X 0) * W 0 i.succ ^ 3) (-2 * p)
      ((a i.succ - a 0) * (W 0 i.succ).coeff (-p) ^ 3) := by
    rw [show -2 * p = p + 3 * -p by omega]
    exact ((hX i.succ).sub (hX 0)).mul (hOuter i).cube
  have hCenterForce : T (T (X 0)) = ∑ i : Fin 3, (X i.succ - X 0) * W 0 i.succ ^ 3 := by
    rw [hNewton, Fin.sum_univ_succ, sub_self, zero_mul, zero_add]
  have hCenter := LaurentTermAt.finset_sum Finset.univ (fun i _ => hOuterForce i)
  have hCenterTerm : LaurentTermAt (T (T (X 0))) (-2 * p) _ := hCenterForce.symm ▸ hCenter
  have hThirdTerm : LaurentTermAt ((3 : K⸨X⸩)⁻¹) 0 ((3 : K)⁻¹) := by
    simpa only [Nat.cast_ofNat, neg_zero] using (laurent_nat_constant_term (K := K) 3).inv (by norm_num)
  have hCenterThird := hCenterTerm.mul hThirdTerm
  rw [add_zero, ← div_eq_mul_inv] at hCenterThird
  have hRel (i : Fin 3) : T (T (Y i)) =
      (∑ l : Fin 3, (Y l - Y i) * W i.succ l.succ ^ 3) +
        (((X 0 - X i.succ) * W 0 i.succ ^ 3) + T (T (X 0)) / 3) := by
    dsimp only [Y]
    rw [map_add, map_add, hThird, hThird, hNewton (i.succ), Fin.sum_univ_succ, hSym i.succ 0]
    have he (l : Fin 3) : X l.succ + X 0 / 3 - (X i.succ + X 0 / 3) = X l.succ - X i.succ := by ring
    simp only [he]
    ring
  have hCoeff (i : Fin 3) : (∑ l, (x l - x i) * γ i l ^ 3) = triangleNewtonForce β x i := by
    fin_cases i <;> simp [γ, Fin.sum_univ_three, triangleNewtonForce, div_eq_mul_inv, inv_pow]
    all_goals ring
  refine ⟨?_, fun l hl => (hCenterTerm.earlier hl).coeff⟩
  intro i
  have hInn : LaurentTermAt (∑ l, (Y l - Y i) * W i.succ l.succ ^ 3) (d - 3 * s) (triangleNewtonForce β x i) := by
    rw [sub_eq_add_neg, ← mul_neg, ← hCoeff]
    exact laurent_newton_force_term Y (fun a b => W a.succ b.succ) d (-s) x γ hY hW i
  have hCross : LaurentTermAt ((X 0 - X i.succ) * W 0 i.succ ^ 3) (-2 * p)
      (-((a i.succ - a 0) * (W 0 i.succ).coeff (-p) ^ 3)) := by
    rw [← neg_sub (X i.succ) (X 0), neg_mul]
    exact (hOuterForce i).neg
  have hCorrection := (hCross.add hCenterThird).earlier hOrder
  rw [hRel]
  simpa only [add_zero] using hInn.add hCorrection

end SaariVerification
