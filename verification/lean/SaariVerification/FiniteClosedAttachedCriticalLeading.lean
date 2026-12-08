import SaariVerification.FiniteClosedAttachedLeadingForce
import SaariVerification.FiniteClosedAttachedSupercriticalAlgebra
import SaariVerification.FiniteClosedAttachedUnforcedLeading
import SaariVerification.MonomialTimeResonantTerm

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 4200 in
set_option maxHeartbeats 13500000 in
/-- The only remaining attached-triangle leading profile has critical
time order and attachment order one third of the common inner order. -/
theorem closed_attached_critical_leading_orders
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s d : ℤ) (hd : 0 < d) (hds : d < s) (hTime : 2 * N ≤ 3 * s)
    (a : K) (X Y E H : Fin 3 → K⸨X⸩) (r : Fin 4 → K⸨X⸩)
    (x y : Fin 3 → K) (β : Fin 4 → K) (hβ : ∀ i, β i ≠ 0) (hx₀ : x 0 ≠ 0) (hy₂ : y 2 ≠ 0)
    (hX₀ : LaurentTermAt (X 0) 0 (x 0)) (hX₁ : LaurentTermAt (X 1) 0 (x 1))
    (hX₂ : LaurentTermAt (X 2) (2 * d) (x 2))
    (hY₀ : LaurentTermAt (Y 0) (2 * s) (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * s) (y 1))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2))
    (hr₀ : LaurentTermAt (r 0) s (β 0)) (hr₁ : LaurentTermAt (r 1) s (β 1))
    (hr₂ : LaurentTermAt (r 2) s (β 2)) (hr₃ : LaurentTermAt (r 3) d (β 3))
    (hs₀ : x 0 * y 0 = β 0 ^ 2) (hs₁ : x 1 * y 1 = β 1 ^ 2)
    (hs₂ : (x 1 - x 0) * (y 1 - y 0) = β 2 ^ 2)
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 4) := (r i)⁻¹ ^ 3
    let U := (r 0)⁻¹ + (r 1)⁻¹ + (r 2)⁻¹ + (r 3)⁻¹
    LaurentTermAt U 0 (U.coeff 0) →
    (∀ i, D (D (X i)) = attachedTriangleRelativeForce X W i + E i) →
    (∀ i, D (D (Y i)) = attachedTriangleRelativeForce Y W i + H i) →
    let w (i : Fin 4) := (β i)⁻¹ ^ 3
    attachedTriangleInnerForce (x 0) (x 1) (w 0) (w 1) (w 2) = 0 ∧
    attachedTriangleInnerForce (x 1) (x 0) (w 1) (w 0) (w 2) = 0 ∧
    3 * d = s ∧ 2 * N = 3 * s := by
  intro t D W U hU hFX hFY w
  have hCube {i : Fin 4} {j : ℤ} (h : LaurentTermAt (r i) j (β i)) : LaurentTermAt (W i) (-3 * j) (w i) := by
    simpa only [mul_neg, neg_mul] using (h.inv (hβ i)).cube
  have hW₀ := hCube hr₀
  have hW₁ := hCube hr₁
  have hW₂ := hCube hr₂
  have hW₃ := hCube hr₃
  have hAttX : LaurentTermAt (X 2 * W 3) (-d) (x 2 * w 3) := by
    convert hX₂.mul hW₃ using 1
    omega
  have hAttY : LaurentTermAt (Y 2 * W 3) (-3 * d) (y 2 * w 3) := by
    simpa only [zero_add] using hY₂.mul hW₃
  have hXAcc (P : K⸨X⸩) (p : K) (hP : LaurentTermAt P 0 p) : LaurentTermAt (D (D P)) (-3 * s) 0 := by
    have h : LaurentTermAt (D (D P)) (-2 * N) 0 := by
      simpa only [zero_sub, neg_mul, Int.cast_zero, mul_zero, zero_mul] using hP.monomial_time_acceleration (k := k) N a
    rcases eq_or_lt_of_le hTime with he | hl
    · rwa [show -3 * s = -2 * N by omega]
    · exact h.earlier (by omega)
  have hXL₀ : attachedTriangleInnerForce (x 0) (x 1) (w 0) (w 1) (w 2) = 0 := by
    have h := hXAcc _ _ hX₀
    rw [hFX, attached_triangle_relative_force_first] at h
    have hI : LaurentTermAt (attachedTriangleInnerForce (X 0) (X 1) (W 0) (W 1) (W 2)) (-3 * s)
        (attachedTriangleInnerForce (x 0) (x 1) (w 0) (w 1) (w 2)) := by
      simpa only [zero_add] using closed_attached_inner_force_term 0 (-3 * s) hX₀ hX₁ hW₀ hW₁ hW₂
    have he := (hI.sub (hAttX.earlier (by omega))).add ((hE 0).earlier (by omega))
    exact (by simpa only [sub_zero, add_zero] using he.coeff.symm.trans h.coeff)
  have hXL₁ : attachedTriangleInnerForce (x 1) (x 0) (w 1) (w 0) (w 2) = 0 := by
    have h := hXAcc _ _ hX₁
    rw [hFX, attached_triangle_relative_force_second] at h
    have hI : LaurentTermAt (attachedTriangleInnerForce (X 1) (X 0) (W 1) (W 0) (W 2)) (-3 * s)
        (attachedTriangleInnerForce (x 1) (x 0) (w 1) (w 0) (w 2)) := by
      simpa only [zero_add] using closed_attached_inner_force_term 0 (-3 * s) hX₁ hX₀ hW₁ hW₀ hW₂
    have he := (hI.sub (hAttX.earlier (by omega))).add ((hE 1).earlier (by omega))
    exact (by simpa only [sub_zero, add_zero] using he.coeff.symm.trans h.coeff)
  have hIY₀ : LaurentTermAt (attachedTriangleInnerForce (Y 0) (Y 1) (W 0) (W 1) (W 2)) (-s)
      (attachedTriangleInnerForce (y 0) (y 1) (w 0) (w 1) (w 2)) := by
    convert closed_attached_inner_force_term (2 * s) (-3 * s) hY₀ hY₁ hW₀ hW₁ hW₂ using 1
    omega
  have hIY₁ : LaurentTermAt (attachedTriangleInnerForce (Y 1) (Y 0) (W 1) (W 0) (W 2)) (-s)
      (attachedTriangleInnerForce (y 1) (y 0) (w 1) (w 0) (w 2)) := by
    convert closed_attached_inner_force_term (2 * s) (-3 * s) hY₁ hY₀ hW₁ hW₀ hW₂ using 1
    omega
  have hYAcc₀ := hY₀.monomial_time_acceleration (k := k) N a
  have hYAcc₁ := hY₁.monomial_time_acceleration (k := k) N a
  have hNonzero : y 2 * w 3 ≠ 0 := mul_ne_zero hy₂ (pow_ne_zero 3 (inv_ne_zero (hβ 3)))
  have hBound : 3 * d ≤ s := by
    apply le_of_not_gt
    intro he
    have h := hYAcc₀.earlier (show -3 * d < 2 * s - 2 * N by omega)
    change LaurentTermAt (D (D (Y 0))) (-3 * d) 0 at h
    rw [hFY, attached_triangle_relative_force_first] at h
    have ht := ((hIY₀.earlier (by omega : -3 * d < -s)).sub hAttY).add ((hH 0).earlier (by omega))
    have hZ : -(y 2 * w 3) = 0 := by simpa only [zero_sub, add_zero] using ht.coeff.symm.trans h.coeff
    exact (neg_ne_zero.mpr hNonzero) hZ
  have hp := ((((hr₀.inv (hβ 0)).add (hr₁.inv (hβ 1))).add (hr₂.inv (hβ 2))).add
    ((hr₃.inv (hβ 3)).earlier (by omega : -s < -d)))
  have hPot : (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 := by
    simpa only [add_zero] using hp.coeff.symm.trans (hU.earlier (by omega : -s < 0)).coeff
  have hSmaller (hSD : 3 * d < s) : False := by
    let ell : K := if 2 * N = 3 * s then a ^ 2 * ((2 * s : ℤ) : K) * (((2 * s : ℤ) : K) - (N : K)) else 0
    have hAcc (P : K⸨X⸩) (p : K) (hP : LaurentTermAt P (2 * s) p) :
        LaurentTermAt (D (D P)) (-s) (ell * p) := by
      have h := hP.monomial_time_acceleration (k := k) N a
      rcases eq_or_lt_of_le hTime with he | hl
      · simpa only [ell, if_pos he, show 2 * s - 2 * N = -s by omega] using h
      · simpa only [ell, if_neg (ne_of_lt hl), zero_mul] using h.earlier (by omega : -s < 2 * s - 2 * N)
    have h₀ := hAcc _ _ hY₀
    have h₁ := hAcc _ _ hY₁
    rw [hFY, attached_triangle_relative_force_first] at h₀
    rw [hFY, attached_triangle_relative_force_second] at h₁
    have ht := hAttY.earlier (by omega : -s < -3 * d)
    have he₀ := ((hIY₀.sub ht).add ((hH 0).earlier (by omega))).coeff.symm.trans h₀.coeff
    have he₁ := ((hIY₁.sub ht).add ((hH 1).earlier (by omega))).coeff.symm.trans h₁.coeff
    exact closed_attached_unforced_leading_false (β 0) (β 1) (β 2) (x 0) (x 1) (y 0) (y 1) ell
      (hβ 0) (hβ 1) (hβ 2) hx₀ hPot hs₀ hs₁ hs₂ hXL₀ hXL₁
      (by simpa only [sub_zero, add_zero] using he₀) (by simpa only [sub_zero, add_zero] using he₁)
  have hSD : 3 * d = s := le_antisymm hBound (le_of_not_gt hSmaller)
  refine ⟨hXL₀, hXL₁, hSD, ?_⟩
  rcases eq_or_lt_of_le hTime with he | hl
  · exact he
  exfalso
  have h₀ := hYAcc₀.earlier (show -s < 2 * s - 2 * N by omega)
  have h₁ := hYAcc₁.earlier (show -s < 2 * s - 2 * N by omega)
  change LaurentTermAt (D (D (Y 0))) (-s) 0 at h₀
  change LaurentTermAt (D (D (Y 1))) (-s) 0 at h₁
  rw [hFY, attached_triangle_relative_force_first] at h₀
  rw [hFY, attached_triangle_relative_force_second] at h₁
  have hAttY' : LaurentTermAt (Y 2 * W 3) (-s) (y 2 * w 3) := by
    simpa only [neg_mul, hSD] using hAttY
  have he₀ := (hIY₀.sub hAttY').add ((hH 0).earlier (by omega))
  have he₁ := (hIY₁.sub hAttY').add ((hH 1).earlier (by omega))
  have hYL₀ := sub_eq_zero.mp (by simpa only [add_zero] using he₀.coeff.symm.trans h₀.coeff)
  have hYL₁ := sub_eq_zero.mp (by simpa only [add_zero] using he₁.coeff.symm.trans h₁.coeff)
  have hSwap (b c : K) : attachedTriangleInnerForce c b (w 1) (w 0) (w 2) =
      -b * w 0 - 2 * c * w 1 + (b - c) * w 2 := by
    unfold attachedTriangleInnerForce
    ring
  rw [hSwap] at hXL₁ hYL₁
  exact closed_attached_supercritical_leading_false (β 0)⁻¹ (β 1)⁻¹ (β 2)⁻¹
    (x 0) (x 1) (y 0) (y 1) (y 2 * w 3) (inv_ne_zero (hβ 2)) hx₀ hNonzero hPot hXL₀ hXL₁ hYL₀ hYL₁

end

end SaariVerification
