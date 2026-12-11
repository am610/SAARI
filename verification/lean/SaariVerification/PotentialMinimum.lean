import SaariVerification.PotentialSublevel

namespace SaariVerification

open scoped BigOperators
open Set

variable {ι : Type*} [Fintype ι]

/-- Cartesian shapes at unit inertia with center of mass zero and no collisions. -/
def centeredUnitShapeSet (ι : Type*) [Fintype ι] : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | (∑ i, p.1 i) = 0 ∧ (∑ i, p.2 i) = 0 ∧ inertia p.1 p.2 = 1 ∧
    ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)}

/-- A nonempty collision-free centered unit-inertia shape space has a
global minimum of the Newtonian potential. -/
theorem exists_min_centered_unit_potential (h : (centeredUnitShapeSet ι).Nonempty) :
    ∃ p ∈ centeredUnitShapeSet ι,
      IsMinOn (fun p : (ι → ℝ) × (ι → ℝ) => newtonPotential p.1 p.2) (centeredUnitShapeSet ι) p := by
  obtain ⟨p₀, hp₀⟩ := h
  let U (p : (ι → ℝ) × (ι → ℝ)) := newtonPotential p.1 p.2
  let c := U p₀ + 1
  have hc : 0 < c := by
    dsimp [c, U, newtonPotential, newtonDistance]
    positivity
  let V := centeredUnitShapeSet ι ∩ {p : (ι → ℝ) × (ι → ℝ) | U p ≤ c}
  have hCompact : IsCompact V := by
    simpa only [V, centeredUnitShapeSet, Set.setOf_and, Set.inter_assoc, U] using
      isCompact_centered_unit_potential_sublevel (ι := ι) c hc
  have hU : ContinuousOn U V := continuousOn_newtonPotential_collisionFree.mono fun _ hp => hp.1.2.2.2
  have hNonempty : V.Nonempty := ⟨p₀, hp₀, le_add_of_nonneg_right (by norm_num : 0 ≤ (1 : ℝ))⟩
  obtain ⟨p, hp, hMin⟩ := hCompact.exists_isMinOn hNonempty hU
  refine ⟨p, hp.1, ?_⟩
  change IsMinOn U (centeredUnitShapeSet ι) p
  intro q hq
  by_cases hLow : U q ≤ c
  · exact hMin (show q ∈ V from ⟨hq, hLow⟩)
  · exact le_trans hp.2 (le_of_lt (lt_of_not_ge hLow))

end SaariVerification
