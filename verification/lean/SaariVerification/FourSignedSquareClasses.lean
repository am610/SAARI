import SaariVerification.DifferentialPolynomials

/-!
For four nonzero square roots with a zero sum, either all four
ratios lie in the base field or the terms cancel in opposite pairs.
-/

namespace SaariVerification

private theorem four_signed_pair_classes {F : Type*} [Field F] [CharZero F]
    (L : Subfield F) (a b c d : F) (hc : c ≠ 0) (hd : d ≠ 0)
    (haSq : a ^ 2 ∈ L) (hbSq : b ^ 2 ∈ L) (hcSq : c ^ 2 ∈ L) (hdSq : d ^ 2 ∈ L)
    (hSum : a + b + c + d = 0) (hDifferent : a * d ≠ b * c) :
    (a / d ∈ L ∧ b / d ∈ L ∧ c / d ∈ L) ∨ (a + d = 0 ∧ b + c = 0) := by
  by_cases hOpp : a + d = 0
  · exact Or.inr ⟨hOpp, by linear_combination hSum - hOpp⟩
  have hOther : b + c ≠ 0 := by
    intro he
    exact hOpp (by linear_combination hSum - he)
  have h₂ : (2 : F) ∈ L := by simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem
  have h₂Ne : (2 : F) ≠ 0 := by norm_num
  have hSub : a * d - b * c ∈ L := by
    have hS : (a + d) ^ 2 = (b + c) ^ 2 := by
      have he : a + d = -(b + c) := by linear_combination hSum
      rw [he, neg_sq]
    have he : a * d - b * c = (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2) / 2 := by
      apply (eq_div_iff h₂Ne).mpr
      linear_combination hS
    rw [he]
    exact L.div_mem (L.sub_mem (L.sub_mem (L.add_mem hbSq hcSq) haSq) hdSq) h₂
  have hAdd : a * d + b * c ∈ L := by
    have he : a * d + b * c = (a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2) / (a * d - b * c) := by
      apply (eq_div_iff (sub_ne_zero.mpr hDifferent)).mpr
      ring
    rw [he]
    exact L.div_mem (L.sub_mem (L.mul_mem haSq hdSq) (L.mul_mem hbSq hcSq)) hSub
  have hAD : a * d ∈ L := by
    have he : a * d = ((a * d + b * c) + (a * d - b * c)) / 2 := by
      apply (eq_div_iff h₂Ne).mpr
      ring
    rw [he]
    exact L.div_mem (L.add_mem hAdd hSub) h₂
  have hBC : b * c ∈ L := by
    have he : b * c = ((a * d + b * c) - (a * d - b * c)) / 2 := by
      apply (eq_div_iff h₂Ne).mpr
      ring
    rw [he]
    exact L.div_mem (L.sub_mem hAdd hSub) h₂
  have hA : a / d ∈ L := by
    have he : a / d = (a * d) / (d ^ 2) := by field_simp [hd]; ring
    rw [he]
    exact L.div_mem hAD hdSq
  have hB : b / c ∈ L := by
    have he : b / c = (b * c) / (c ^ 2) := by field_simp [hc]; ring
    rw [he]
    exact L.div_mem hBC hcSq
  have hCD : c / d ∈ L := by
    have he : c / d = -(a / d + 1) / (b / c + 1) := by
      have hD : b / c + 1 ≠ 0 := by
        rw [show b / c + 1 = (b + c) / c by field_simp [hc]]
        exact div_ne_zero hOther hc
      apply (eq_div_iff hD).mpr
      rw [show b / c + 1 = (b + c) / c by field_simp [hc],
        show a / d + 1 = (a + d) / d by field_simp [hd]]
      calc
        _ = (b + c) / d := by
          field_simp [hc, hd]
          ring
        _ = _ := by rw [← neg_div]; congr 1; linear_combination hSum
    rw [he]
    exact L.div_mem (L.neg_mem (L.add_mem hA L.one_mem)) (L.add_mem hB L.one_mem)
  refine Or.inl ⟨hA, ?_, hCD⟩
  have he : b / d = (b / c) * (c / d) := by field_simp [hc, hd]
  rw [he]
  exact L.mul_mem hB hCD

/-- Four signed roots with base-field squares and zero sum have a
common square class unless they cancel in two opposite pairs. -/
theorem four_signed_square_classes {F : Type*} [Field F] [CharZero F]
    (L : Subfield F) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (haSq : a ^ 2 ∈ L) (hbSq : b ^ 2 ∈ L) (hcSq : c ^ 2 ∈ L) (hdSq : d ^ 2 ∈ L)
    (hSum : a + b + c + d = 0) :
    (a / d ∈ L ∧ b / d ∈ L ∧ c / d ∈ L) ∨
      (a + d = 0 ∧ b + c = 0) ∨ (b + d = 0 ∧ a + c = 0) ∨ (c + d = 0 ∧ a + b = 0) := by
  by_cases hAD : a * d = b * c
  · by_cases hBD : b * d = a * c
    · by_cases hCD : c * d = a * b
      · have hAC : a ^ 2 = c ^ 2 := by
          apply mul_right_cancel₀ hd
          linear_combination a * hAD - c * hCD
        have hAB : a ^ 2 = b ^ 2 := by
          apply mul_right_cancel₀ hc
          linear_combination b * hAD - a * hBD
        have hDC : d ^ 2 = c ^ 2 := by
          apply mul_right_cancel₀ ha
          linear_combination d * hAD + c * hBD
        have hRatio (x : F) (he : x ^ 2 = d ^ 2) : x / d ∈ L := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
          · rw [he, div_self hd]
            exact L.one_mem
          · rw [he, neg_div, div_self hd]
            exact L.neg_mem L.one_mem
        exact Or.inl ⟨hRatio _ (hAC.trans hDC.symm),
          hRatio _ (hAB.symm.trans (hAC.trans hDC.symm)), hRatio _ hDC.symm⟩
      · have hSum' : c + a + b + d = 0 := by linear_combination hSum
        rcases four_signed_pair_classes L c a b d hb hd hcSq haSq hbSq hdSq hSum' hCD with h | h
        · exact Or.inl ⟨h.2.1, h.2.2, h.1⟩
        · exact Or.inr (Or.inr (Or.inr h))
    · have hSum' : b + a + c + d = 0 := by linear_combination hSum
      rcases four_signed_pair_classes L b a c d hc hd hbSq haSq hcSq hdSq hSum' hBD with h | h
      · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
      · exact Or.inr (Or.inr (Or.inl h))
  · rcases four_signed_pair_classes L a b c d hc hd haSq hbSq hcSq hdSq hSum hAD with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end SaariVerification
