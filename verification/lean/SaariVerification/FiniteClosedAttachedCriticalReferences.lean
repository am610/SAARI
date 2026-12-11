import SaariVerification.FiniteClosedAttachedCriticalLengthGap

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

set_option maxRecDepth 4400 in
set_option maxHeartbeats 15500000 in
/-- Forces common through the lower degrees give common reference
lengths. The signed reciprocal of each reference is a constant
multiple of the same Laurent series, so their sum vanishes. -/
theorem closed_attached_critical_reference_lengths {K : Type*} [Field K] [CharZero K]
    (s j : ℤ) (hj : 0 < j) (r X : Fin 3 → K⸨X⸩) (β x ξ f : Fin 3 → K)
    (hβ : ∀ i, β i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hR : ∀ i, LaurentTermAt (r i) s (β i)) (hX : ∀ i, LaurentTermAt (X i) 0 (x i))
    (hPot : ∑ i, (β i)⁻¹ = 0)
    (hXgap : ∀ i, LaurentTermAt (X i - HahnSeries.single 0 (x i)) j (ξ i))
    (hFgap : ∀ i, LaurentTermAt (X i * (r i)⁻¹ ^ 3 - X 0 * (r 0)⁻¹ ^ 3) (-3 * s + j) (f i)) :
    let g (i : Fin 3) := HahnSeries.C (β i / β 0) * r 0
    (∀ i, LaurentTermAt (g i) s (β i)) ∧ (∑ i, (g i)⁻¹) = 0 ∧
      (∀ i, (g i)⁻¹ ^ 3 = (HahnSeries.C (β 0) * (r 0)⁻¹) ^ 3 * HahnSeries.C ((β i)⁻¹ ^ 3)) ∧
      ∃ δ : Fin 3 → K, ∀ i, LaurentTermAt (r i ^ 2 - g i ^ 2) (2 * s + j) (δ i) := by
  intro g
  let L := K⸨X⸩
  let C : K →+* L := HahnSeries.C
  let u (i : Fin 3) := β i / β 0
  have hU (i : Fin 3) : u i ≠ 0 := div_ne_zero (hβ i) (hβ 0)
  have hUβ (i : Fin 3) : u i * β 0 = β i := div_mul_cancel₀ _ (hβ 0)
  have hCG (i : Fin 3) : C (u i) ≠ 0 := by
    rw [← map_zero C, ne_eq]
    exact fun he => hU i (HahnSeries.C_injective he)
  have hg (i : Fin 3) : LaurentTermAt (g i) s (β i) := by
    have h := (LaurentTermAt.const (u i)).mul (hR 0)
    simpa only [g, ← HahnSeries.C_apply, zero_add, hUβ] using h
  have hInv (i : Fin 3) : (g i)⁻¹ = (C (β 0) * (r 0)⁻¹) * C ((β i)⁻¹) := by
    change (C (u i) * r 0)⁻¹ = _
    rw [mul_inv_rev, ← map_inv₀ C]
    have hu : (u i)⁻¹ = β 0 * (β i)⁻¹ := by
      change (β i / β 0)⁻¹ = _
      rw [inv_div, div_eq_mul_inv]
    rw [hu, map_mul C]
    ring
  have hSum : (∑ i, (g i)⁻¹) = 0 := by
    simp only [hInv, ← Finset.mul_sum, ← map_sum C, hPot, map_zero, mul_zero]
  have hW (i : Fin 3) : (g i)⁻¹ ^ 3 = (C (β 0) * (r 0)⁻¹) ^ 3 * C ((β i)⁻¹ ^ 3) := by
    rw [hInv, mul_pow, map_pow C]
  have hGap (i : Fin 3) : ∃ c : K, LaurentTermAt (r i ^ 2 - g i ^ 2) (2 * s + j) c := by
    let Z := C (u i ^ 3) * X 0
    have hF (a : Fin 3) : LaurentTermAt (X a * (r a)⁻¹ ^ 3) (-3 * s) (x a * (β a)⁻¹ ^ 3) := by
      simpa only [zero_add, mul_neg, neg_mul] using (hX a).mul (((hR a).inv (hβ a)).cube)
    have hEq : x i * (β i)⁻¹ ^ 3 = x 0 * (β 0)⁻¹ ^ 3 := by
      have h := (hFgap i).earlier (show -3 * s < -3 * s + j by omega)
      have he := h.coeff
      rw [HahnSeries.coeff_sub, (hF i).coeff, (hF 0).coeff] at he
      exact sub_eq_zero.mp he
    have hXeq : u i ^ 3 * x 0 = x i := by
      have h := congrArg (fun v : K => v * (β i) ^ 3) hEq
      have hOne : (β i)⁻¹ ^ 3 * (β i) ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ (hβ i), one_pow]
      change x i * (β i)⁻¹ ^ 3 * (β i) ^ 3 = x 0 * (β 0)⁻¹ ^ 3 * (β i) ^ 3 at h
      rw [mul_assoc (x i), hOne, mul_one] at h
      calc
        _ = x 0 * (β 0)⁻¹ ^ 3 * (β i) ^ 3 := by dsimp only [u]; rw [div_pow, div_eq_mul_inv]; ring
        _ = _ := h.symm
    have hZeq : Z - HahnSeries.single 0 (x i) = C (u i ^ 3) * (X 0 - HahnSeries.single 0 (x 0)) := by
      rw [mul_sub]
      change C (u i ^ 3) * X 0 - C (x i) = C (u i ^ 3) * X 0 - C (u i ^ 3) * C (x 0)
      rw [← map_mul C, hXeq]
    have hZ : LaurentTermAt (Z - HahnSeries.single 0 (x i)) j (u i ^ 3 * ξ 0) := by
      rw [hZeq]
      simpa only [C, ← HahnSeries.C_apply, zero_add] using
        (LaurentTermAt.const (u i ^ 3)).mul (hXgap 0)
    have hXZ : LaurentTermAt (X i - Z) j (ξ i - u i ^ 3 * ξ 0) := by
      have h := (hXgap i).sub hZ
      rwa [sub_sub_sub_cancel_right] at h
    have hRef : Z * (g i)⁻¹ ^ 3 = X 0 * (r 0)⁻¹ ^ 3 := by
      change C (u i ^ 3) * X 0 * (C (u i) * r 0)⁻¹ ^ 3 = _
      rw [map_pow C]
      field_simp [hCG i, (hR 0).ne_zero (hβ 0)] <;> ring
    apply attached_critical_square_gap_of_edge_force_gap s j (r i) (g i) (X i) Z
      (β i) (x i) _ (f i) (hβ i) (hx i) (hR i) (hg i) (hX i) hXZ
    rw [hRef]
    exact hFgap i
  choose δ hδ using hGap
  exact ⟨hg, hSum, hW, δ, hδ⟩

end

end SaariVerification
