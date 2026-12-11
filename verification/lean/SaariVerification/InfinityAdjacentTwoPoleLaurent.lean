import SaariVerification.InfinityTwoPoleShapes
import SaariVerification.InfinityLaurentNewtonForce
import SaariVerification.InfinityTransverseForceComparison

namespace SaariVerification

open scoped LaurentSeries BigOperators

set_option maxHeartbeats 9000000 in
/-- At two adjacent maximal poles, nonzero leading inverse lengths
cannot satisfy the Laurent Newton equations and the signed squares. -/
theorem infinity_adjacent_two_poles_laurent_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    (X Y : Fin 4 → K⸨X⸩) (W : Fin 4 → Fin 4 → K⸨X⸩)
    (v w a b e g : K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hAny : a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0 ∨ g ≠ 0) (hPot : a + b + e + g = 0) :
    let x : Fin 4 → K := ![0, v, -v, 0]
    let y : Fin 4 → K := ![-3 * w, w, w, w]
    let β : Fin 4 → Fin 4 → K := ![![0, 0, 0, a], ![0, 0, b, e], ![0, b, 0, g], ![a, e, g, 0]]
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (u : K⸨X⸩) := D u + ω * u
    let M (u : K⸨X⸩) := D u + (-ω) * u
    (∀ i, LaurentTermAt (X i) p (x i)) → (∀ i, LaurentTermAt (Y i) p (y i)) →
    (∀ i l, LaurentTermAt (W i l) (-s) (β i l)) →
    (∀ i l, i ≠ l → (X i - X l) * (Y i - Y l) = (W i l)⁻¹ ^ 2) →
    (∀ i, P (P (X i)) = ∑ l, (X l - X i) * W i l ^ 3) →
    (∀ i, M (M (Y i)) = ∑ l, (Y l - Y i) * W i l ^ 3) → False := by
  intro x y β D P M hX hY hW hSq hPX hMY
  let F (u : Fin 4 → K) (i : Fin 4) := ∑ l, (u l - u i) * β i l ^ 3
  have hx (i : Fin 4) : LaurentTermAt (P (P (X i))) (p - 3 * s) (F x i) := by
    rw [hPX, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term X W p (-s) x β hX hW i
  have hy (i : Fin 4) : LaurentTermAt (M (M (Y i))) (p - 3 * s) (F y i) := by
    rw [hMY, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term Y W p (-s) y β hY hW i
  have hF₀ : F y 0 = 4 * w * a ^ 3 := by
    simp [F, y, β, Fin.sum_univ_four]
    left
    ring
  have hF₁ : F y 1 = 0 := by simp [F, y, β, Fin.sum_univ_four]
  have hF₂ : F x 1 = -v * (2 * b ^ 3 + e ^ 3) := by simp [F, x, β, Fin.sum_univ_four]; ring
  have hF₃ : F x 2 = v * (2 * b ^ 3 + g ^ 3) := by simp [F, x, β, Fin.sum_univ_four]; ring
  have hF₄ : F x 3 = v * (e ^ 3 - g ^ 3) := by simp [F, x, β, Fin.sum_univ_four]; ring
  have hStrong : ∃ i, (P (P (X i))).coeff (p - 3 * s) ≠ 0 ∨ (M (M (Y i))).coeff (p - 3 * s) ≠ 0 := by
    rcases infinity_adjacent_two_poles_force_nonzero a b e g hAny hPot with h | h | h
    · exact ⟨0, Or.inr (by rw [(hy 0).coeff, hF₀]; exact mul_ne_zero (mul_ne_zero (by norm_num) hw) h)⟩
    · exact ⟨1, Or.inl (by rw [(hx 1).coeff, hF₂]; exact mul_ne_zero (neg_ne_zero.mpr hv) h)⟩
    · exact ⟨2, Or.inl (by rw [(hx 2).coeff, hF₃]; exact mul_ne_zero hv h)⟩
  have hBound (T : K⸨X⸩) (n : ℤ) (A : K) (h : LaurentTermAt T n A) :
      ∀ l < n, T.coeff l = 0 := fun l hl => (h.earlier hl).coeff
  have hWeak : (M (M (Y 1))).coeff (p - 3 * s) = 0 := (hy 1).coeff.trans hF₁
  obtain ⟨hω, hj⟩ := infinity_transverse_force_comparison (k := k) c ω p j (3 * s) hp (by omega)
    hc hc₀ X Y (fun i => hBound _ _ _ (hX i)) (fun i => hBound _ _ _ (hY i))
    1 1 (by rw [(hX 1).coeff]; exact hv) (by rw [(hY 1).coeff]; exact hw)
    (fun i => hBound _ _ _ (hx i)) (fun i => hBound _ _ _ (hy i)) hStrong hWeak
  have hIndex : p + 2 * j = p - 3 * s := by omega
  have hnω (l : ℤ) (hl : l < j) : (-ω).coeff l = 0 := by rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  let B := ((((p + j : ℤ) : K) * c.coeff j) + (-ω).coeff j) * (((p : K) * c.coeff j) + (-ω).coeff j)
  have hM (i : Fin 4) : F y i = B * y i := by
    have h := (transverse_angular_acceleration_coeff (k := k) hc hnω (hBound _ _ _ (hY i))).2
    change (M (M (Y i))).coeff (p + 2 * j) = _ at h
    rw [hIndex, (hy i).coeff, (hY i).coeff] at h
    exact h
  have hB : B = 0 := by
    have h := hM 1
    rw [hF₁] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hw
  have ha : a = 0 := by
    have h := hM 0
    rw [hB, zero_mul, hF₀] at h
    exact pow_eq_zero ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hw))
  have hMatch : e ^ 3 = g ^ 3 := by
    have h := (transverse_angular_acceleration_coeff (k := k) hc hω (hBound _ _ _ (hX 3))).2
    change (P (P (X 3))).coeff (p + 2 * j) = _ at h
    rw [hIndex, (hx 3).coeff, (hX 3).coeff, show x 3 = 0 from rfl, mul_zero, hF₄] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hv)
  have hSum : b + e + g = 0 := by simpa only [ha, zero_add] using hPot
  have he : e ≠ 0 := by
    intro he
    have hg : g = 0 := by
      rw [he, zero_pow (by decide : 3 ≠ 0)] at hMatch
      exact pow_eq_zero hMatch.symm
    have hb : b = 0 := by simpa only [he, hg, add_zero] using hSum
    exact hAny.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h.elim (fun h => h he) (fun h => h hg)))
  have hg : g ≠ 0 := by
    intro hg
    rw [hg, zero_pow (by decide : 3 ≠ 0)] at hMatch
    exact he (pow_eq_zero hMatch)
  apply infinity_adjacent_two_poles_matching_false b e g he hSum hMatch
  intro hb
  have hSmall (i l : Fin 4) (hil : i ≠ l) (hLarge : x i - x l ≠ 0) (hβ : β i l ≠ 0) :
      LaurentTermAt (Y i - Y l) (2 * s - p) ((β i l)⁻¹ ^ 2 * (x i - x l)⁻¹) := by
    have hDiff := (hX i).sub (hX l)
    have hInv := ((hW i l).inv hβ).sq
    have h := hInv.mul (hDiff.inv hLarge)
    rw [neg_neg, ← sub_eq_add_neg] at h
    have hTerm : Y i - Y l = (W i l)⁻¹ ^ 2 * (X i - X l)⁻¹ := by
      rw [← hSq i l hil, mul_right_comm, mul_inv_cancel₀ (hDiff.ne_zero hLarge), one_mul]
    exact hTerm.symm ▸ h
  have hv₂ : (2 : K) * v ≠ 0 := mul_ne_zero (by norm_num) hv
  have hx₁₂ : x 1 - x 2 = 2 * v := by change v - -v = _; ring
  have hx₁₃ : x 1 - x 3 = v := sub_zero v
  have hx₂₃ : x 2 - x 3 = -v := sub_zero (-v)
  have h₁₂ := (hSmall 1 2 (by decide) (hx₁₂.symm ▸ hv₂) (show β 1 2 ≠ 0 from hb)).coeff
  have h₁₃ := (hSmall 1 3 (by decide) (hx₁₃.symm ▸ hv) (show β 1 3 ≠ 0 from he)).coeff
  have h₂₃ := (hSmall 2 3 (by decide) (hx₂₃.symm ▸ neg_ne_zero.mpr hv) (show β 2 3 ≠ 0 from hg)).coeff
  have hRel : Y 1 - Y 2 = (Y 1 - Y 3) - (Y 2 - Y 3) := by ring
  have h := congrArg (fun u : K⸨X⸩ => u.coeff (2 * s - p)) hRel
  have hCoeff : (b⁻¹) ^ 2 * (2 * v)⁻¹ = (e⁻¹) ^ 2 * v⁻¹ - (g⁻¹) ^ 2 * (-v)⁻¹ := by
    calc
      _ = (Y 1 - Y 2).coeff (2 * s - p) := by rw [h₁₂, hx₁₂]; rfl
      _ = ((Y 1 - Y 3) - (Y 2 - Y 3)).coeff (2 * s - p) := h
      _ = _ := by rw [HahnSeries.coeff_sub, h₁₃, h₂₃, hx₁₃, hx₂₃]; rfl
  have hV : v⁻¹ * (2 * v) = 2 := by
    rw [mul_comm 2 v, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  calc
    (b⁻¹) ^ 2 = ((b⁻¹) ^ 2 * (2 * v)⁻¹) * (2 * v) := by
      rw [mul_assoc, inv_mul_cancel₀ hv₂, mul_one]
    _ = _ := by
      rw [hCoeff, inv_neg, mul_neg, sub_neg_eq_add, add_mul, mul_assoc ((e⁻¹) ^ 2), mul_assoc ((g⁻¹) ^ 2), hV]
      ring

end SaariVerification
