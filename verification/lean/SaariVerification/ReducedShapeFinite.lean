import SaariVerification.ReducedShapeField

/-!
The reduced shape field is generated over the signed-distance field by
finitely many integral reduced coordinates.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 170000

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]

set_option maxHeartbeats 1700000 in
/-- The reduced shape field is finite over the signed-distance field. -/
theorem reducedShapeField_finite_over_signedDistances (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    letI : Algebra q.SignedDistanceField (q.ReducedShapeField i j) :=
      (q.signedDistanceFieldToReducedShapeField hij).toRingHom.toAlgebra
    FiniteDimensional q.SignedDistanceField (q.ReducedShapeField i j) := by
  let R := q.reducedShapeRing i j
  let F := q.ReducedShapeField i j
  let E := q.SignedDistanceField
  let b := q.signedDistanceFieldToReducedShapeField hij
  letI : Algebra E F := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ E F := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  have hInt : Algebra.IsIntegral E F := q.reducedShapeField_isIntegral hcenter hij hI
  let m := algebraMap R F
  let coords : (ι ⊕ ι) ⊕ (ι × ι) → F :=
    Sum.elim (Sum.elim (fun a => m (q.shapeX i j a)) (fun a => m (q.shapeY i j a)))
      (fun e => m (q.shapeReciprocal i j e))
  let T := IntermediateField.adjoin E (Set.range coords)
  have hRing (a : R) : m a ∈ T := by
    change m ⟨a.val, a.property⟩ ∈ T
    apply Algebra.adjoin_induction (p := fun z hz => m ⟨z, hz⟩ ∈ T) _ _ _ _ a.property
    · intro z hz
      rcases hz with (hx | hy) | hw
      · obtain ⟨k, rfl⟩ := hx
        exact IntermediateField.subset_adjoin E _ (Set.mem_range_self (f := coords) (.inl (.inl k)))
      · obtain ⟨k, rfl⟩ := hy
        exact IntermediateField.subset_adjoin E _ (Set.mem_range_self (f := coords) (.inl (.inr k)))
      · obtain ⟨e, rfl⟩ := hw
        exact IntermediateField.subset_adjoin E _ (Set.mem_range_self (f := coords) (.inr e))
    · intro c
      change algebraMap R F (algebraMap ℂ R c) ∈ T
      rw [← IsScalarTower.algebraMap_apply ℂ R F, IsScalarTower.algebraMap_apply ℂ E F]
      exact T.algebraMap_mem (algebraMap ℂ E c)
    · intro x y hx hy hxi hyi
      change m ((⟨x, hx⟩ : R) + ⟨y, hy⟩) ∈ T
      rw [map_add]
      exact T.add_mem hxi hyi
    · intro x y hx hy hxi hyi
      change m ((⟨x, hx⟩ : R) * ⟨y, hy⟩) ∈ T
      rw [map_mul]
      exact T.mul_mem hxi hyi
  have hTop : T = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, d, _, he⟩ := IsFractionRing.div_surjective (A := R) z
    rw [← he]
    exact T.div_mem (hRing a) (hRing d)
  letI : Finite (Set.range coords) := (Set.finite_range _).to_subtype
  letI : FiniteDimensional E T :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => hInt.isIntegral z)
  exact FiniteDimensional.of_surjective T.val.toLinearMap (fun z =>
    ⟨⟨z, hTop.symm ▸ IntermediateField.mem_top⟩, rfl⟩)

end
end SaariVerification.NewtonianTrajectory
