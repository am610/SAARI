import SaariVerification.FiniteAlternatingPathGeometry

namespace SaariVerification

open scoped BigOperators

/-- Opposite large end differences would make all three exterior
signed-length residues constant on an alternating path. -/
theorem finite_path_end_residue_sum_ne_zero_of_variation {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (X Y : Fin 4 → K) (hX : ∑ i, X i = 0)
    (hX₀ : X 0 = X 1) (hX₂ : X 2 = X 3) (hY₁ : Y 1 = Y 2)
    (I : k) (hMoment : (∑ i, X i * Y i) = algebraMap k K I) (w : Fin 3 → K)
    (hSq₀ : w 0 ^ 2 = (X 0 - X 2) * (Y 0 - Y 2))
    (hSq₁ : w 1 ^ 2 = (X 0 - X 3) * (Y 0 - Y 3))
    (hSq₂ : w 2 ^ 2 = (X 1 - X 3) * (Y 1 - Y 3))
    (hVar : ∃ i, w i ∉ (algebraMap k K).range) :
    (Y 0 - Y 1) + (Y 3 - Y 2) ≠ 0 := by
  intro hOpp
  obtain ⟨hInertia, h₀, h₁, h₂⟩ := alternating_path_inertia_and_exterior_squares X Y hX hX₀ hX₂ hY₁
  rw [hMoment] at hInertia
  let a := Y 0 - Y 1
  let b := X 2 - X 1
  let c := Y 3 - Y 2
  have hc : c = -a := eq_neg_of_add_eq_zero_right hOpp
  have hV : b * (c - a) = 2 * algebraMap k K I := hInertia
  have hResidue : -b * a = algebraMap k K I := by
    rw [hc] at hV
    linear_combination hV / 2
  obtain ⟨i, hi⟩ := hVar
  apply hi
  apply in_groundField_of_square_in_groundField
  fin_cases i
  · exact ⟨I, (hSq₀.trans h₀ |>.trans hResidue).symm⟩
  · refine ⟨2 * I, ?_⟩
    calc
      algebraMap k K (2 * I) = 2 * algebraMap k K I := by rw [map_mul, map_ofNat]
      _ = b * (c - a) := hV.symm
      _ = (X 0 - X 3) * (Y 0 - Y 3) := h₁.symm
      _ = w 1 ^ 2 := hSq₁.symm
  · have hC : b * c = algebraMap k K I := by rw [hc, mul_neg, ← neg_mul]; exact hResidue
    exact ⟨I, (hSq₂.trans h₂ |>.trans hC).symm⟩

end SaariVerification
