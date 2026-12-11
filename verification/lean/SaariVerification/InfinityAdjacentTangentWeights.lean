import SaariVerification.InfinityAdjacentWeightedTangent

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 8600000 in
/-- The signed reciprocal weights on the ordered four-pole chart have
regular scaled lifts, and the exact potential has the same splitting. -/
theorem infinity_adjacent_tangent_weight_data {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) {z : A} (hz : f z ≠ 0)
    (s n : ℕ) (u v : Aˣ) (r : Fin 4 → Aˣ) (U : k) (W : Fin 4 → Fin 4 → F) :
    let Z := f z
    let R (i : Fin 4) := Z ^ n * f (↑(r i)⁻¹ : A)
    (∀ i l, W i l = W l i) → (∀ i, W i i = 0) →
    W 0 1 = Z ^ (-(s : ℤ)) * f (↑u⁻¹ : A) → W 0 2 = Z ^ (-(s : ℤ)) * f (↑v⁻¹ : A) →
    W 1 2 = R 0 → W 0 3 = R 1 → W 1 3 = R 2 → W 2 3 = R 3 →
    W 0 1 + W 0 2 + W 0 3 + W 1 2 + W 1 3 + W 2 3 = algebraMap k F U →
    ∃ w : Fin 4 → Fin 4 → A, (∀ i l, W i l = Z ^ (-(s : ℤ)) * f (w i l)) ∧
      w 0 1 = (↑u⁻¹ : A) ∧ w 1 0 = w 0 1 ∧ w 0 2 = (↑v⁻¹ : A) ∧ w 2 0 = w 0 2 ∧
      (∀ i l, (i, l) ∉ ({(0, 1), (1, 0), (0, 2), (2, 0)} : Finset (Fin 4 × Fin 4)) →
        z ^ (s + n) ∣ w i l) ∧
      (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ s * (algebraMap k A U - z ^ n * (∑ i, (↑(r i)⁻¹ : A))) := by
  intro Z R hSym hDiag h01 h02 h12 h03 h13 h23 hPot
  let a := (↑u⁻¹ : A)
  let b := (↑v⁻¹ : A)
  let p (i : Fin 4) := z ^ (s + n) * (↑(r i)⁻¹ : A)
  let w : Fin 4 → Fin 4 → A := ![![0, a, b, p 1], ![a, 0, p 0, p 2],
    ![b, p 0, 0, p 3], ![p 1, p 2, p 3, 0]]
  have hInv : Z ^ (-(s : ℤ)) * Z ^ s = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz)]
  have hP (i : Fin 4) : Z ^ (-(s : ℤ)) * f (p i) = R i := by
    change Z ^ (-(s : ℤ)) * f (z ^ (s + n) * (↑(r i)⁻¹ : A)) = _
    rw [map_mul, map_pow, pow_add, ← mul_assoc, ← mul_assoc, hInv, one_mul]
  have hWD (i : Fin 4) : w i i = 0 := by fin_cases i <;> rfl
  have hWS (i l : Fin 4) : w i l = w l i := by fin_cases i <;> fin_cases l <;> rfl
  have hLift (i l : Fin 4) : W i l = Z ^ (-(s : ℤ)) * f (w i l) := by
    have hD (i : Fin 4) : W i i = Z ^ (-(s : ℤ)) * f (w i i) := by rw [hDiag, hWD, map_zero, mul_zero]
    have hLift₀₃ : W 0 3 = Z ^ (-(s : ℤ)) * f (w 0 3) := h03.trans (hP 1).symm
    have hLift₁₂ : W 1 2 = Z ^ (-(s : ℤ)) * f (w 1 2) := h12.trans (hP 0).symm
    have hLift₁₃ : W 1 3 = Z ^ (-(s : ℤ)) * f (w 1 3) := h13.trans (hP 2).symm
    have hLift₂₃ : W 2 3 = Z ^ (-(s : ℤ)) * f (w 2 3) := h23.trans (hP 3).symm
    have hSwap (i l : Fin 4) (he : W i l = Z ^ (-(s : ℤ)) * f (w i l)) :
        W l i = Z ^ (-(s : ℤ)) * f (w l i) := by rw [hSym l i, hWS l i]; exact he
    fin_cases i <;> fin_cases l
    · exact hD 0
    · exact h01
    · exact h02
    · exact hLift₀₃
    · exact hSwap 0 1 h01
    · exact hD 1
    · exact hLift₁₂
    · exact hLift₁₃
    · exact hSwap 0 2 h02
    · exact hSwap 1 2 hLift₁₂
    · exact hD 2
    · exact hLift₂₃
    · exact hSwap 0 3 hLift₀₃
    · exact hSwap 1 3 hLift₁₃
    · exact hSwap 2 3 hLift₂₃
    · exact hD 3
  refine ⟨w, hLift, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i l hl
    have hDvd (i : Fin 4) : z ^ (s + n) ∣ p i := dvd_mul_right _ _
    fin_cases i <;> fin_cases l <;> first | exact dvd_zero _ | exact hDvd _ | exact (hl (by decide)).elim
  apply hf
  rw [map_add, map_mul, map_pow, map_sub, f.commutes, map_mul, map_pow, map_sum]
  have hPot' := congrArg (fun a : F => Z ^ s * a) hPot
  simp only [h01, h02, h12, h03, h13, h23, R, Fin.sum_univ_four] at hPot' ⊢
  have hInv' : Z ^ s * Z ^ (-(s : ℤ)) = 1 := by rw [mul_comm, hInv]
  simp only [mul_add, ← mul_assoc, hInv', one_mul] at hPot'
  change _ = Z ^ s * (algebraMap k F U - Z ^ n * _)
  linear_combination hPot'

end SaariVerification
