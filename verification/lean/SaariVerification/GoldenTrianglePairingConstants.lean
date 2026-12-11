import SaariVerification.FiniteTriangleForce

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3400000 in
/-- The canonical golden profile has independent inertia and potential
pairings, and its constant inner potential is nonzero. -/
theorem golden_triangle_pairing_constants {K : Type*} [Field K] [CharZero K]
    (φ : K) (h : φ ^ 2 = φ + 1) :
    let z : Fin 3 → K := ![1, 1 - φ, φ - 2]
    let y : Fin 3 → K := ![-(2 + φ) / 3, (1 - φ) / 3, (1 + 2 * φ) / 3]
    let f := triangleWeightedForce (fun i => z i ^ 3) y
    let d := (y 0 - y 2) * (f 1 - f 2) - (y 1 - y 2) * (f 0 - f 2)
    let C := -(4 / 3 : K) * (∑ i, f i * f i)
    d = 12 - 4 * φ ∧ d ≠ 0 ∧ C = 80 * φ - 400 / 3 ∧ C ≠ 0 := by
  intro z y f d C
  have h₀ : f 0 = 3 * φ - 4 := by
    change ((1 - φ) / 3 - (-(2 + φ) / 3)) * (1 : K) ^ 3 +
      ((1 + 2 * φ) / 3 - (-(2 + φ) / 3)) * (φ - 2) ^ 3 = 3 * φ - 4
    linear_combination (φ ^ 2 - 4 * φ + 3) * h
  have h₁ : f 1 = φ - 3 := by
    change (-(2 + φ) / 3 - (1 - φ) / 3) * (1 : K) ^ 3 +
      ((1 + 2 * φ) / 3 - (1 - φ) / 3) * (1 - φ) ^ 3 = φ - 3
    linear_combination (-φ ^ 2 + 2 * φ - 2) * h
  have h₂ : f 2 = 7 - 4 * φ := by
    change ((1 - φ) / 3 - (1 + 2 * φ) / 3) * (1 - φ) ^ 3 +
      (-(2 + φ) / 3 - (1 + 2 * φ) / 3) * (φ - 2) ^ 3 = 7 - 4 * φ
    linear_combination (2 * φ - 1) * h
  have hd : d = 12 - 4 * φ := by
    dsimp only [d]
    rw [h₀, h₁, h₂]
    change (-(2 + φ) / 3 - (1 + 2 * φ) / 3) * ((φ - 3) - (7 - 4 * φ)) -
      ((1 - φ) / 3 - (1 + 2 * φ) / 3) * ((3 * φ - 4) - (7 - 4 * φ)) = 12 - 4 * φ
    linear_combination 2 * h
  have hC : C = 80 * φ - 400 / 3 := by
    dsimp only [C]
    rw [Fin.sum_univ_three, h₀, h₁, h₂]
    linear_combination -(104 / 3 : K) * h
  refine ⟨hd, ?_, hC, ?_⟩
  · rw [hd]
    intro hn
    have hφ : φ = 3 := by linear_combination (-1 / 4 : K) * hn
    rw [hφ] at h
    norm_num at h
  · rw [hC]
    intro hn
    have hφ : φ = (5 / 3 : K) := by linear_combination (1 / 80 : K) * hn
    rw [hφ] at h
    norm_num at h

end SaariVerification
