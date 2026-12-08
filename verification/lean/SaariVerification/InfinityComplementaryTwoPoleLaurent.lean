import SaariVerification.InfinityComplementaryTwoPoleAngular
import SaariVerification.InfinityTransverseForceComparison
import SaariVerification.InfinityTwoPoleCoefficients

namespace SaariVerification

open scoped LaurentSeries BigOperators

set_option maxHeartbeats 9000000 in
/-- The centered complementary two-pole shape cannot have a vanishing
signed length when it satisfies the Laurent Newton equations. -/
theorem infinity_complementary_two_poles_laurent_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    (X Y : Fin 4 → K⸨X⸩) (W : Fin 4 → Fin 4 → K⸨X⸩)
    (v w a b d e : K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hAny : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) (hPot : a + b + d + e = 0)
    (hCenterX : ∑ i, X i = 0) (hCenterY : ∑ i, Y i = 0)
    (I A : K) (hI : I ≠ 0) (hMoment : ∑ i, X i * Y i = HahnSeries.single 0 I) :
    let x : Fin 4 → K := ![v, -v, v, -v]
    let y : Fin 4 → K := ![w, -w, -w, w]
    let β : Fin 4 → Fin 4 → K := ![![0, 0, a, b], ![0, 0, d, e], ![a, d, 0, 0], ![b, e, 0, 0]]
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (u : K⸨X⸩) := D u + ω * u
    let M (u : K⸨X⸩) := D u + (-ω) * u
    (∀ i, LaurentTermAt (X i) p (x i)) → (∀ i, LaurentTermAt (Y i) p (y i)) →
    (∀ i l, LaurentTermAt (W i l) (-s) (β i l)) →
    (∀ i l, i ≠ l → (X i - X l) * (Y i - Y l) = (W i l)⁻¹ ^ 2) →
    (∀ i, P (P (X i)) = ∑ l, (X l - X i) * W i l ^ 3) →
    (∀ i, M (M (Y i)) = ∑ l, (Y l - Y i) * W i l ^ 3) →
    (∑ i, (X i * M (Y i) - P (X i) * Y i)) = HahnSeries.single 0 A → False := by
  intro x y β D P M hX hY hW hSq hPX hMY hAngular
  let F (u : Fin 4 → K) (i : Fin 4) := ∑ l, (u l - u i) * β i l ^ 3
  let q := p - 3 * s
  have hx (i : Fin 4) : LaurentTermAt (P (P (X i))) q (F x i) := by
    dsimp only [q]
    rw [hPX, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term X W p (-s) x β hX hW i
  have hy (i : Fin 4) : LaurentTermAt (M (M (Y i))) q (F y i) := by
    dsimp only [q]
    rw [hMY, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term Y W p (-s) y β hY hW i
  have hF₀ : F x 0 = -2 * v * b ^ 3 := by simp [F, x, β, Fin.sum_univ_four]; ring
  have hF₁ : F x 1 = 2 * v * d ^ 3 := by simp [F, x, β, Fin.sum_univ_four]; left; ring
  have hF₂ : F y 0 = -2 * w * a ^ 3 := by simp [F, y, β, Fin.sum_univ_four]; ring
  have hF₃ : F y 1 = 2 * w * e ^ 3 := by simp [F, y, β, Fin.sum_univ_four]; left; ring
  have hCubes (U V : K) (hX₀ : F x 0 = U * x 0) (hX₁ : F x 1 = U * x 1)
      (hY₀ : F y 0 = V * y 0) (hY₁ : F y 1 = V * y 1) :
      2 * b ^ 3 + U = 0 ∧ 2 * d ^ 3 + U = 0 ∧ 2 * a ^ 3 + V = 0 ∧ 2 * e ^ 3 + V = 0 := by
    rw [hF₀] at hX₀
    rw [hF₁] at hX₁
    rw [hF₂] at hY₀
    rw [hF₃] at hY₁
    change -2 * v * b ^ 3 = U * v at hX₀
    change 2 * v * d ^ 3 = U * (-v) at hX₁
    change -2 * w * a ^ 3 = V * w at hY₀
    change 2 * w * e ^ 3 = V * (-w) at hY₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp (show (2 * b ^ 3 + U) * v = 0 by linear_combination -hX₀)).resolve_right hv
    · exact (mul_eq_zero.mp (show (2 * d ^ 3 + U) * v = 0 by linear_combination hX₁)).resolve_right hv
    · exact (mul_eq_zero.mp (show (2 * a ^ 3 + V) * w = 0 by linear_combination -hY₀)).resolve_right hw
    · exact (mul_eq_zero.mp (show (2 * e ^ 3 + V) * w = 0 by linear_combination hY₁)).resolve_right hw
  have hPairs (U V : K) (hX₀ : F x 0 = U * x 0) (hX₁ : F x 1 = U * x 1)
      (hY₀ : F y 0 = V * y 0) (hY₁ : F y 1 = V * y 1) :
      a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 := by
    obtain ⟨hb, hd, ha, he⟩ := hCubes U V hX₀ hX₁ hY₀ hY₁
    have hae : a ^ 3 = e ^ 3 := by linear_combination (1 / 2 : K) * (ha - he)
    have hbd : b ^ 3 = d ^ 3 := by linear_combination (1 / 2 : K) * (hb - hd)
    have hTransferZero {r t : K} (hSame : r ^ 3 = t ^ 3) (hr : r = 0) : t = 0 := by
      rw [hr, zero_pow (by decide : 3 ≠ 0)] at hSame
      exact pow_eq_zero hSame.symm
    have hZero {r t : K} (hSame : r ^ 3 = t ^ 3) (hSum : r + t = 0) : r = 0 ∧ t = 0 := by
      have ht : t = -r := by linear_combination hSum
      have hTwice : (2 : K) * r ^ 3 = 0 := by rw [ht] at hSame; linear_combination hSame
      have hr : r = 0 := pow_eq_zero ((mul_eq_zero.mp hTwice).resolve_left (by norm_num))
      exact ⟨hr, by rw [ht, hr, neg_zero]⟩
    have ha₀ : a ≠ 0 := by
      intro hz
      have he₀ := hTransferZero hae hz
      obtain ⟨hb₀, hd₀⟩ := hZero hbd (by linear_combination hPot - hz - he₀)
      exact hAny.elim (fun h => h hz) (fun h => h.elim (fun h => h hb₀)
        (fun h => h.elim (fun h => h hd₀) (fun h => h he₀)))
    have hb₀ : b ≠ 0 := by
      intro hz
      have hd₀ := hTransferZero hbd hz
      exact ha₀ (hZero hae (by linear_combination hPot - hz - hd₀)).1
    exact ⟨ha₀, hb₀, fun hd₀ => hb₀ (hTransferZero hbd.symm hd₀),
      fun he₀ => ha₀ (hTransferZero hae.symm he₀)⟩
  have hCommon (U : K) (hX₀ : F x 0 = U * x 0) (hX₁ : F x 1 = U * x 1)
      (hY₀ : F y 0 = U * y 0) (hY₁ : F y 1 = U * y 1) : False := by
    obtain ⟨hb, hd, ha, he⟩ := hCubes U U hX₀ hX₁ hY₀ hY₁
    exact infinity_complementary_two_poles_common_cube_false a b d e
      (hPairs U U hX₀ hX₁ hY₀ hY₁).1 hPot
      (by linear_combination (1 / 2 : K) * (ha - hb))
      (by linear_combination (1 / 2 : K) * (ha - hd))
      (by linear_combination (1 / 2 : K) * (ha - he))
  have hStrong : ∃ i, (P (P (X i))).coeff q ≠ 0 ∨ (M (M (Y i))).coeff q ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hCommon 0 ((hx 0).coeff.symm.trans (by rw [(h 0).1, zero_mul]))
      ((hx 1).coeff.symm.trans (by rw [(h 1).1, zero_mul]))
      ((hy 0).coeff.symm.trans (by rw [(h 0).2, zero_mul]))
      ((hy 1).coeff.symm.trans (by rw [(h 1).2, zero_mul]))
  have hBound {T : K⸨X⸩} {n : ℤ} {u : K} (h : LaurentTermAt T n u) :
      ∀ l < n, T.coeff l = 0 := fun l hl => (h.earlier hl).coeff
  obtain ⟨i, hi⟩ := hStrong
  have hω : ∀ l < j, ω.coeff l = 0 := by
    by_cases hz : ω = 0
    · simp [hz]
    by_cases hDom : ω.order < j
    · exfalso
      let o := ω.order
      have hBelow (l : ℤ) (hl : l < o) : ω.coeff l = 0 := HahnSeries.coeff_eq_zero_of_lt_order hl
      have hBelowNeg (l : ℤ) (hl : l < o) : (-ω).coeff l = 0 := by
        rw [HahnSeries.coeff_neg, hBelow l hl, neg_zero]
      have hD (z : K⸨X⸩) (n : ℤ) (h : ∀ l < n, z.coeff l = 0) :
          ∀ l < n + j, (D z).coeff l = 0 := by
        simpa only [D, sub_neg_eq_add] using (transverse_laurent_velocity_coeff (k := k) (s := -j)
          (by simpa only [neg_neg] using hc) h).1
      have hPlus (u : Fin 4) := singular_angular_acceleration_coeff D j o hDom hD ω hBelow
        (X u) p (hBound (hX u))
      have hMinus (u : Fin 4) := singular_angular_acceleration_coeff D j o hDom hD (-ω) hBelowNeg
        (Y u) p (hBound (hY u))
      have hLe : p + 2 * o ≤ q := by
        apply le_of_not_gt
        intro h
        exact hi.elim (fun h₀ => h₀ ((hPlus i).1 q h)) (fun h₀ => h₀ ((hMinus i).1 q h))
      have hEq : p + 2 * o = q := by
        apply le_antisymm hLe
        apply le_of_not_gt
        intro h
        have hP := (hPlus 0).2
        change (P (P (X 0))).coeff (p + 2 * o) = _ at hP
        rw [hBound (hx 0) _ h, (hX 0).coeff] at hP
        exact mul_ne_zero (pow_ne_zero 2 (HahnSeries.coeff_order_ne_zero hz)) hv hP.symm
      have hP (u : Fin 4) : F x u = ω.coeff o ^ 2 * x u := by
        have hu := (hPlus u).2
        change (P (P (X u))).coeff (p + 2 * o) = _ at hu
        rwa [hEq, (hx u).coeff, (hX u).coeff] at hu
      have hM (u : Fin 4) : F y u = ω.coeff o ^ 2 * y u := by
        have hu := (hMinus u).2
        change (M (M (Y u))).coeff (p + 2 * o) = _ at hu
        rwa [hEq, (hy u).coeff, (hY u).coeff, HahnSeries.coeff_neg, neg_sq] at hu
      exact hCommon _ (hP 0) (hP 1) (hM 0) (hM 1)
    · exact fun l hl => HahnSeries.coeff_eq_zero_of_lt_order (hl.trans_le (le_of_not_gt hDom))
  have hωNeg (l : ℤ) (hl : l < j) : (-ω).coeff l = 0 := by
    rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  have hPlus (u : Fin 4) := transverse_angular_acceleration_coeff (k := k) hc hω (hBound (hX u))
  have hMinus (u : Fin 4) := transverse_angular_acceleration_coeff (k := k) hc hωNeg (hBound (hY u))
  have hLe : p + 2 * j ≤ q := by
    apply le_of_not_gt
    intro h
    exact hi.elim (fun h₀ => h₀ ((hPlus i).1 q h)) (fun h₀ => h₀ ((hMinus i).1 q h))
  have hj : j < 0 := by dsimp [q] at hLe; omega
  let T (u : K) := ((((p + j : ℤ) : K) * c.coeff j) + u) * (((p : K) * c.coeff j) + u)
  have hP (u : Fin 4) : (P (P (X u))).coeff (p + 2 * j) = T (ω.coeff j) * x u := by
    exact (hPlus u).2.trans (congrArg (T (ω.coeff j) * ·) (hX u).coeff)
  have hM (u : Fin 4) : (M (M (Y u))).coeff (p + 2 * j) = T (-(ω.coeff j)) * y u := by
    have hu := (hMinus u).2
    change (M (M (Y u))).coeff (p + 2 * j) = T ((-ω).coeff j) * (Y u).coeff p at hu
    rwa [HahnSeries.coeff_neg, (hY u).coeff] at hu
  have hEq : p + 2 * j = q := by
    apply le_antisymm hLe
    apply le_of_not_gt
    intro h
    have hP₀ := hP 0
    have hM₀ := hM 0
    rw [hBound (hx 0) _ h] at hP₀
    rw [hBound (hy 0) _ h] at hM₀
    exact opposite_angular_roots_inconsistent p j hp hj.le (c.coeff j) (ω.coeff j) hc₀
      ((mul_eq_zero.mp hP₀.symm).resolve_right hv)
      (by simpa only [sub_eq_add_neg] using (mul_eq_zero.mp hM₀.symm).resolve_right hw)
  have hFX (u : Fin 4) : F x u = T (ω.coeff j) * x u := by
    have hu := hP u
    rwa [hEq, (hx u).coeff] at hu
  have hFY (u : Fin 4) : F y u = T (-(ω.coeff j)) * y u := by
    have hu := hM u
    rwa [hEq, (hy u).coeff] at hu
  obtain ⟨ha, hb, hd, he⟩ := hPairs _ _ (hFX 0) (hFX 1) (hFY 0) (hFY 1)
  have hSmall {u z : K⸨X⸩} {α : K} (hu : LaurentTermAt u p α) (hα : α ≠ 0)
      {i l : Fin 4} (hβ : β i l ≠ 0) (h : u * z = (W i l)⁻¹ ^ 2) :
      ∀ n < 2 * s - p, z.coeff n = 0 := by
    have hZ : z = (W i l)⁻¹ ^ 2 * u⁻¹ := by
      rw [← h, mul_right_comm, mul_inv_cancel₀ (hu.ne_zero hα), one_mul]
    have ht := ((hW i l).inv hβ).sq.mul (hu.inv hα)
    rw [← hZ] at ht
    exact fun n hn => (ht.earlier (by omega : n < 2 * -(-s) + -p)).coeff
  have hDiff (u : K) (hu : u ≠ 0) : u - -u ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (by norm_num) hu
  have hDiffNeg (u : K) (hu : u ≠ 0) : -u - u ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (hDiff u hu)
  have hX02 := hSmall ((hY 0).sub (hY 2)) (hDiff w hw) (i := 0) (l := 2) ha
    ((mul_comm _ _).trans (hSq 0 2 (by decide)))
  have hX13 := hSmall ((hY 1).sub (hY 3)) (hDiffNeg w hw) (i := 1) (l := 3) he
    ((mul_comm _ _).trans (hSq 1 3 (by decide)))
  have hY03 := hSmall ((hX 0).sub (hX 3)) (hDiff v hv) (i := 0) (l := 3) hb (hSq 0 3 (by decide))
  have hY12 := hSmall ((hX 1).sub (hX 2)) (hDiffNeg v hv) (i := 1) (l := 2) hd (hSq 1 2 (by decide))
  have hZero := infinity_complementary_two_poles_angular_coeff_zero (k := k) c ω p j s hp hj hs hc X Y
    (fun u => hBound (hX u)) (fun u => hBound (hY u)) hX02 hX13 hY03 hY12 hCenterX hCenterY I A hI hMoment
    (by simpa only [M, P, neg_mul, ← sub_eq_add_neg] using hAngular)
  rw [hZero] at hFX
  rw [hZero, neg_zero] at hFY
  exact hCommon (T 0) (hFX 0) (hFX 1) (hFY 0) (hFY 1)

end SaariVerification
