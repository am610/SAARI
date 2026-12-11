import SaariVerification.FiniteCentralRotationCircles

namespace SaariVerification

open Set Metric

private abbrev E := EuclideanSpace ℝ (Fin 6)
private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

/-- On every positive unit-inertia potential level, transitivity on
the local minima gives transitivity of the regular level components. -/
theorem centeredUnit_regularLevel_transitive_of_minima_below {G : Type*}
    (U : ℝ) (hU : 0 < U) (e : G → ShapeSphere ≃ₜ ShapeSphere)
    (hInv : ∀ g p, orderedUnitPotential (e g p) = orderedUnitPotential p)
    (hPreserve : ∀ g p, p ∈ unitPotentialCriticalSet U ↔ e g p ∈ unitPotentialCriticalSet U)
    (hMin : ∀ x y, orderedUnitPotential x < -U⁻¹ → orderedUnitPotential y < -U⁻¹ →
      IsLocalMin orderedUnitPotential x → IsLocalMin orderedUnitPotential y → ∃ g, e g x = y)
    {x y : ShapeSphere} (hx : orderedUnitPotential x = -U⁻¹) (hy : orderedUnitPotential y = -U⁻¹)
    (hxR : x ∉ unitPotentialCriticalSet U) (hyR : y ∉ unitPotentialCriticalSet U) :
    ∃ g, ∃ S ⊆ {p | p ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential p = -U⁻¹},
      IsPreconnected S ∧ e g x ∈ S ∧ y ∈ S := by
  classical
  obtain ⟨P, hP, hCritical⟩ := unitPotentialCriticalSet_finite_rotation_planes U hU
  let Q : Option P → Submodule ℝ E
    | none => ⊥
    | some p => p.val
  refine centeredUnit_regularLevel_components_transitive_below U hU Q ?_ ?_ e hInv hPreserve hMin hx hy hxR hyR
  · intro i
    cases i with
    | none => simp [Q]
    | some p => exact hP p.val p.property
  · intro z
    rw [hCritical, Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp, hz⟩
      exact ⟨some ⟨p, hp⟩, hz⟩
    · rintro ⟨_ | p, h⟩
      · have hz : z.val = 0 := by simpa using (show z.val ∈ (⊥ : Submodule ℝ E) from h)
        have hn := norm_eq_of_mem_sphere z
        rw [hz, norm_zero] at hn
        norm_num at hn
      · exact ⟨p.val, p.property, h⟩

/-- Transitivity on all local minima suffices for the regular level. -/
theorem centeredUnit_regularLevel_transitive_of_minima {G : Type*}
    (U : ℝ) (hU : 0 < U) (e : G → ShapeSphere ≃ₜ ShapeSphere)
    (hInv : ∀ g p, orderedUnitPotential (e g p) = orderedUnitPotential p)
    (hPreserve : ∀ g p, p ∈ unitPotentialCriticalSet U ↔ e g p ∈ unitPotentialCriticalSet U)
    (hMin : ∀ x y, IsLocalMin orderedUnitPotential x → IsLocalMin orderedUnitPotential y → ∃ g, e g x = y)
    {x y : ShapeSphere} (hx : orderedUnitPotential x = -U⁻¹) (hy : orderedUnitPotential y = -U⁻¹)
    (hxR : x ∉ unitPotentialCriticalSet U) (hyR : y ∉ unitPotentialCriticalSet U) :
    ∃ g, ∃ S ⊆ {p | p ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential p = -U⁻¹},
      IsPreconnected S ∧ e g x ∈ S ∧ y ∈ S :=
  centeredUnit_regularLevel_transitive_of_minima_below U hU e hInv hPreserve
    (fun p q _ _ => hMin p q) hx hy hxR hyR

end SaariVerification
