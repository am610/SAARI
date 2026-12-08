import SaariVerification.InfinityAdjacentLargeVariation

namespace SaariVerification

/-- A varying signed ratio is still detected when the reference pole
is changed to the edge joining the outer ends of the two zeros. -/
theorem infinity_adjacent_pole_ratios_vary_from_any_pivot {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (d : Derivation k F F)
    (r : Fin 6 → F) (p : Fin 6) (h₀ : r 0 = 0) (h₁ : r 1 = 0) (h₃ : r 3 ≠ 0)
    (hVar : ∃ i, d (r i / r p) ≠ 0) :
    ∃ i : Fin 4, d ((![r 3, r 2, r 4, r 5] : Fin 4 → F) i / r 3) ≠ 0 := by
  classical
  by_contra! h
  have hAll (i : Fin 6) : d (r i / r 3) = 0 := by
    fin_cases i
    · change d (r 0 / r 3) = 0
      rw [h₀, zero_div, map_zero]
    · change d (r 1 / r 3) = 0
      rw [h₁, zero_div, map_zero]
    · exact h 1
    · exact h 0
    · exact h 2
    · exact h 3
  obtain ⟨i, hi⟩ := hVar
  apply hi
  rw [← div_div_div_cancel_right₀ h₃ (r i) (r p), d.leibniz_div_const _ _ (hAll p), hAll i, smul_zero]

end SaariVerification
