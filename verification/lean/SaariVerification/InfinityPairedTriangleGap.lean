import SaariVerification.InfinityPairedStarGauge

namespace SaariVerification

open scoped LaurentSeries BigOperators

/-- A bounded triangle with nonzero length residues and variation in
the leading large column has distinct large residues. Every difference
in its other circular column has the opposite Laurent order. -/
theorem paired_triangle_small_column_order
    {K : Type*} [Field K] {p : ℤ}
    (X Y : Fin 3 → K⸨X⸩) (x : Fin 3 → K)
    (R : Fin 3 → Fin 3 → K⸨X⸩) (r : Fin 3 → Fin 3 → K)
    (hX : ∀ a, LaurentTermAt (X a) p (x a))
    (hR : ∀ a b, a ≠ b → LaurentTermAt (R a b) 0 (r a b))
    (hNZ : ∀ a b, a ≠ b → r a b ≠ 0)
    (hSq : ∀ a b, a ≠ b → (X a - X b) * (Y a - Y b) = R a b ^ 2)
    (hVar : ∃ a b, x a ≠ x b) :
    Function.Injective x ∧ ∀ a b, LaurentTermAt (Y a - Y b) (-p) ((Y a - Y b).coeff (-p)) := by
  have hTerm {a b : Fin 3} (h : x a ≠ x b) :
      LaurentTermAt (Y a - Y b) (-p) (r a b ^ 2 * (x a - x b)⁻¹) := by
    have hab : a ≠ b := fun hEq => h (congrArg x hEq)
    have hδ := (hX a).sub (hX b)
    have hNonzero := hδ.ne_zero (sub_ne_zero.mpr h)
    have hEq : Y a - Y b = R a b ^ 2 * (X a - X b)⁻¹ := by
      rw [← hSq a b hab, mul_comm (X a - X b), mul_assoc,
        mul_inv_cancel₀ hNonzero, mul_one]
    rw [hEq]
    simpa only [mul_zero, zero_add] using (hR a b hab).sq.mul (hδ.inv (sub_ne_zero.mpr h))
  have hY (a b : Fin 3) : LaurentTermAt (Y a - Y b) (-p) ((Y a - Y b).coeff (-p)) := by
    by_cases hab : x a = x b
    · obtain ⟨i, j, hij⟩ := hVar
      obtain ⟨k, hk⟩ : ∃ k, x a ≠ x k := by
        by_cases hi : x a = x i
        · exact ⟨j, hi ▸ hij⟩
        · exact ⟨i, hi⟩
      have hk' : x k ≠ x b := hab ▸ hk.symm
      have h := (hTerm hk).add (hTerm hk')
      rw [show Y a - Y k + (Y k - Y b) = Y a - Y b by ring] at h
      exact ⟨h.lower, rfl⟩
    · exact ⟨(hTerm hab).lower, rfl⟩
  refine ⟨?_, hY⟩
  intro a b he
  by_contra hab
  have hProd := ((hX a).sub (hX b)).mul (hY a b)
  rw [hSq a b hab, add_neg_cancel, he, sub_self, zero_mul] at hProd
  have hR₂ := (hR a b hab).sq
  rw [mul_zero] at hR₂
  exact pow_ne_zero 2 (hNZ a b hab) (hR₂.coeff.symm.trans hProd.coeff)

end SaariVerification
