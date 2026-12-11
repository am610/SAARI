import SaariVerification.PotentialLevelBoundary
import SaariVerification.RegularLevelCriticalDeletion
import SaariVerification.FiniteSubspaceComplement

namespace SaariVerification

open Set Metric

private abbrev E := EuclideanSpace ℝ (Fin 6)
private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

/-- Central configurations of the centered unit sphere at potential `U`. -/
def unitPotentialCriticalSet (U : ℝ) : Set ShapeSphere :=
  {p | orderedUnitPotential p = -U⁻¹ ∧
    (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.1 i = -newtonPotential p.val.1 p.val.2 * p.val.1 i) ∧
    (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.2 i = -newtonPotential p.val.1 p.val.2 * p.val.2 i)}

private theorem collisionFree_of_orderedUnitPotential_eq (p : ShapeSphere) {U : ℝ} (hU : 0 < U)
    (hp : orderedUnitPotential p = -U⁻¹) : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j) := by
  classical
  by_contra h
  rw [orderedUnitPotential, extendedInversePotential, if_neg h, neg_zero] at hp
  exact (neg_ne_zero.mpr (inv_pos.mpr hU).ne') hp.symm

private def sphereDiffHomeomorph (B : Set E) :
    (↥(sphere (0 : E) 1 \ B)) ≃ₜ ({z : sphere (0 : E) 1 | z.val ∉ B} : Set (sphere (0 : E) 1)) where
  toFun z := ⟨⟨z.val, z.property.1⟩, z.property.2⟩
  invFun z := ⟨z.val.val, z.val.property, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk (fun z => z.property.1)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The regular Cartesian level at unit inertia inherits component
transitivity when its central configurations are a finite union of
rotation circles and the local minima are transitive. Collinear
regular points are included in this level. -/
theorem centeredUnit_regularLevel_components_transitive_below {ι G : Type*} [Finite ι] [Nonempty ι]
    (U : ℝ) (hU : 0 < U) (P : ι → Submodule ℝ E) (hDim : ∀ i, Module.finrank ℝ (P i) ≤ 2)
    (hCritical : ∀ z : sphere (0 : E) 1, centeredUnitSphereHomeomorph z ∈ unitPotentialCriticalSet U ↔
      z.val ∈ ⋃ i, (P i : Set E)) (e : G → ShapeSphere ≃ₜ ShapeSphere)
    (hInv : ∀ g p, orderedUnitPotential (e g p) = orderedUnitPotential p)
    (hPreserve : ∀ g p, p ∈ unitPotentialCriticalSet U ↔ e g p ∈ unitPotentialCriticalSet U)
    (hMin : ∀ x y, orderedUnitPotential x < -U⁻¹ → orderedUnitPotential y < -U⁻¹ →
      IsLocalMin orderedUnitPotential x → IsLocalMin orderedUnitPotential y → ∃ g, e g x = y)
    {x y : ShapeSphere} (hx : orderedUnitPotential x = -U⁻¹) (hy : orderedUnitPotential y = -U⁻¹)
    (hxR : x ∉ unitPotentialCriticalSet U) (hyR : y ∉ unitPotentialCriticalSet U) :
    ∃ g, ∃ S ⊆ {p | p ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential p = -U⁻¹},
      IsPreconnected S ∧ e g x ∈ S ∧ y ∈ S := by
  classical
  let B := ⋃ i, (P i : Set E)
  let V := (unitPotentialCriticalSet U)ᶜ
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i => (P i).closed_of_finiteDimensional)
  have hOpen : IsOpen V := by
    have hEq : V = centeredUnitSphereHomeomorph.symm ⁻¹' {z | z.val ∈ Bᶜ} := by
      ext p
      have h := (hCritical (centeredUnitSphereHomeomorph.symm p)).not
      rw [centeredUnitSphereHomeomorph.apply_symm_apply] at h
      exact h
    rw [hEq]
    exact centeredUnitSphereHomeomorph.symm.continuous.isOpen_preimage _
      (continuous_subtype_val.isOpen_preimage _ hB.isOpen_compl)
  let eqV : (↥(sphere (0 : E) 1 \ B)) ≃ₜ V := (sphereDiffHomeomorph B).trans
    (centeredUnitSphereHomeomorph.subtype (fun z => (hCritical z).not.symm))
  have hCodim (i : ι) : Module.finrank ℝ (P i) + 2 < Module.finrank ℝ E := by
    have h := hDim i
    have hRank : Module.finrank ℝ E = 6 := by norm_num [E]
    omega
  letI : SimplyConnectedSpace (↥(sphere (0 : E) 1 \ B)) :=
    simplyConnectedSpace_sphere_diff_iUnion_submodule P hCodim
  letI : SimplyConnectedSpace V := ⟨⟨(FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (X := TopCat.of V) (Y := TopCat.of (↥(sphere (0 : E) 1 \ B)))
    eqV.symm.toHomotopyEquiv).trans (SimplyConnectedSpace.equiv_unit (X := ↥(sphere (0 : E) 1 \ B))).some⟩⟩
  letI : LocPathConnectedSpace (sphere (0 : E) 1) :=
    ChartedSpace.locPathConnectedSpace (EuclideanSpace ℝ (Fin 5)) (sphere (0 : E) 1)
  letI : LocPathConnectedSpace ShapeSphere := centeredUnitSphereHomeomorph.symm.isOpenEmbedding.locPathConnectedSpace
  letI : LocPathConnectedSpace V := hOpen.locPathConnectedSpace
  letI : CompactSpace ShapeSphere := isCompact_iff_compactSpace.mp isCompact_centeredUnitInertiaSphere
  have hUpper : IsConnected {p | -U⁻¹ < orderedUnitPotential p} := by
    have hEq : {p | -U⁻¹ < orderedUnitPotential p} = {p : ShapeSphere | extendedInversePotential p.val < U⁻¹} := by
      ext p
      change -U⁻¹ < -(extendedInversePotential p.val) ↔ extendedInversePotential p.val < U⁻¹
      exact neg_lt_neg_iff
    rw [hEq]
    refine ⟨?_, strictPotentialSuperlevel_with_collisions_isPreconnected_on_sphere U hU⟩
    obtain ⟨p, hp⟩ := centeredUnitCollisionSet_nonempty
    refine ⟨p, ?_⟩
    change extendedInversePotential p.val < U⁻¹
    simpa only [extendedInversePotential, if_neg hp] using inv_pos.mpr hU
  refine level_components_transitive_after_level_deletion orderedUnitPotential continuous_orderedUnitPotential
    (-U⁻¹) V hOpen (fun p hp => ?_) e hInv (fun g p => (hPreserve g p).not) hUpper ?_ ?_ ?_
    hxR hyR hx hy
  · have hp' : p ∈ unitPotentialCriticalSet U := of_not_not hp
    exact hp'.1
  · intro p _ hp hm
    have hMinInv : IsLocalMin (fun z : ShapeSphere => extendedInversePotential z.val) p := by
      simpa only [orderedUnitPotential, neg_neg] using hm.neg
    exact centeredUnit_inversePotential_no_localMin p (collisionFree_of_orderedUnitPotential_eq p hU hp) hMinInv
  · intro p hp hpL
    have hR : ¬((∀ i, newtonAcceleration p.val.1 p.val.2 p.val.1 i = -newtonPotential p.val.1 p.val.2 * p.val.1 i) ∧
        (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.2 i = -newtonPotential p.val.1 p.val.2 * p.val.2 i)) :=
      fun h => hp ⟨hpL, h⟩
    simpa only [hpL] using noncentral_unitShape_mem_closure_sublevel_component p
      (collisionFree_of_orderedUnitPotential_eq p hU hpL) hR
  · intro p q hp hq
    exact strictSublevel_components_transitive_below orderedUnitPotential continuous_orderedUnitPotential (-U⁻¹)
      (isClosed_le continuous_orderedUnitPotential continuous_const).isCompact e hInv hMin hp hq

/-- Transitivity on all local minima suffices for the regular level. -/
theorem centeredUnit_regularLevel_components_transitive {ι G : Type*} [Finite ι] [Nonempty ι]
    (U : ℝ) (hU : 0 < U) (P : ι → Submodule ℝ E) (hDim : ∀ i, Module.finrank ℝ (P i) ≤ 2)
    (hCritical : ∀ z : sphere (0 : E) 1, centeredUnitSphereHomeomorph z ∈ unitPotentialCriticalSet U ↔
      z.val ∈ ⋃ i, (P i : Set E)) (e : G → ShapeSphere ≃ₜ ShapeSphere)
    (hInv : ∀ g p, orderedUnitPotential (e g p) = orderedUnitPotential p)
    (hPreserve : ∀ g p, p ∈ unitPotentialCriticalSet U ↔ e g p ∈ unitPotentialCriticalSet U)
    (hMin : ∀ x y, IsLocalMin orderedUnitPotential x → IsLocalMin orderedUnitPotential y → ∃ g, e g x = y)
    {x y : ShapeSphere} (hx : orderedUnitPotential x = -U⁻¹) (hy : orderedUnitPotential y = -U⁻¹)
    (hxR : x ∉ unitPotentialCriticalSet U) (hyR : y ∉ unitPotentialCriticalSet U) :
    ∃ g, ∃ S ⊆ {p | p ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential p = -U⁻¹},
      IsPreconnected S ∧ e g x ∈ S ∧ y ∈ S :=
  centeredUnit_regularLevel_components_transitive_below U hU P hDim hCritical e hInv hPreserve
    (fun p q _ _ => hMin p q) hx hy hxR hyR

end SaariVerification
