import SaariVerification.PotentialSublevel
import SaariVerification.PotentialNoLocalMaximum
import SaariVerification.ProperSublevelComponents

namespace SaariVerification

open Filter Topology

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- The reciprocal of the potential extends by zero on the collision set. -/
noncomputable def extendedInversePotential (p : (ι → ℝ) × (ι → ℝ)) : ℝ := by
  classical
  exact if ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j) then
    (newtonPotential p.1 p.2)⁻¹ else 0

private theorem shapePotential_pos (p : (ι → ℝ) × (ι → ℝ))
    (hp : ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)) : 0 < newtonPotential p.1 p.2 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact (inv_pos.mpr (newtonDistance_pos _ _ _ _ (hp i j hij))).trans_le (inverse_distance_le_potential _ _ hij)

theorem extendedInversePotential_nonneg (p : (ι → ℝ) × (ι → ℝ)) : 0 ≤ extendedInversePotential p := by
  classical
  unfold extendedInversePotential
  split_ifs with h
  · exact (inv_pos.mpr (shapePotential_pos p h)).le
  · exact le_rfl

theorem extendedInversePotential_le_distance (p : (ι → ℝ) × (ι → ℝ)) {i j : ι} (hij : i ≠ j) :
    extendedInversePotential p ≤ newtonDistance p.1 p.2 i j := by
  classical
  unfold extendedInversePotential
  split_ifs with h
  · exact (inv_le_comm₀ (shapePotential_pos p h) (newtonDistance_pos _ _ _ _ (h i j hij))).mpr
      (inverse_distance_le_potential _ _ hij)
  · exact Real.sqrt_nonneg _

theorem continuous_extendedInversePotential : Continuous (@extendedInversePotential ι _) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p | ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)}
  by_cases hp : p ∈ S
  · have hCoord (i : ι) : Continuous (fun q : (ι → ℝ) × (ι → ℝ) => (q.1 i, q.2 i)) :=
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
    have hNear (i j : ι) : ∀ᶠ q in 𝓝 p, i ≠ j → (q.1 i, q.2 i) ≠ (q.1 j, q.2 j) := by
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      · exact ((ContinuousAt.ne_iff_eventually_ne (hCoord i).continuousAt (hCoord j).continuousAt).mp
          (hp i j hij)).mono fun _ h _ => h
    have hN : S ∈ 𝓝 p := eventually_all.mpr fun i => eventually_all.mpr (hNear i)
    have hU : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => newtonPotential q.1 q.2) p :=
      (continuousOn_newtonPotential_collisionFree (ι := ι) p hp).continuousAt hN
    have he : (fun q : (ι → ℝ) × (ι → ℝ) => (newtonPotential q.1 q.2)⁻¹) =ᶠ[𝓝 p] extendedInversePotential := by
      filter_upwards [hN] with q hq
      change (∀ i j, i ≠ j → (q.1 i, q.2 i) ≠ (q.1 j, q.2 j)) at hq
      simp only [extendedInversePotential, if_pos hq]
    exact (hU.inv₀ (shapePotential_pos p hp).ne').congr he
  · change ¬(∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)) at hp
    have hF₀ : extendedInversePotential p = 0 := by simp only [extendedInversePotential, if_neg hp]
    push_neg at hp
    obtain ⟨i, j, hij, hEq⟩ := hp
    have hD : Continuous (fun q : (ι → ℝ) × (ι → ℝ) => newtonDistance q.1 q.2 i j) := by
      unfold newtonDistance squaredDistance
      fun_prop
    have hD₀ : newtonDistance p.1 p.2 i j = 0 := by
      unfold newtonDistance squaredDistance
      rw [hEq]
      simp
    change Tendsto extendedInversePotential (𝓝 p) (𝓝 (extendedInversePotential p))
    rw [hF₀]
    have hDT : Tendsto (fun q : (ι → ℝ) × (ι → ℝ) => newtonDistance q.1 q.2 i j) (𝓝 p) (𝓝 0) := by
      simpa only [hD₀] using (show Tendsto (fun q => newtonDistance q.1 q.2 i j) (𝓝 p)
        (𝓝 (newtonDistance p.1 p.2 i j)) from hD.continuousAt)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDT
      extendedInversePotential_nonneg (fun q => extendedInversePotential_le_distance q hij)

/-- The collision set on the centered unit-inertia sphere. -/
def centeredUnitCollisionSet : Set (centeredUnitInertiaSphere (Fin 4)) :=
  {p | ¬∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)}

/-- The extended reciprocal potential has no local minimum at a
collision-free point of the unit-inertia sphere. -/
theorem centeredUnit_inversePotential_no_localMin (p : centeredUnitInertiaSphere (Fin 4))
    (hp : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)) :
    ¬IsLocalMin (fun q : centeredUnitInertiaSphere (Fin 4) => extendedInversePotential q.val) p := by
  classical
  intro hm
  let S := centeredUnitInertiaSphere (Fin 4)
  have hS : p.val ∈ centeredUnitShapeSet (Fin 4) := ⟨p.property.1, p.property.2.1, p.property.2.2, hp⟩
  have hpVal : extendedInversePotential p.val = (newtonPotential p.val.1 p.val.2)⁻¹ := by
    simp only [extendedInversePotential, if_pos hp]
  have hPot : 0 < newtonPotential p.val.1 p.val.2 := shapePotential_pos p.val hp
  have hMin : ∀ᶠ q : S in 𝓝 p, extendedInversePotential p.val ≤ extendedInversePotential q.val := hm
  have hMin' : ∀ᶠ q in 𝓝[S] p.val, extendedInversePotential p.val ≤ extendedInversePotential q := by
    rw [← map_nhds_subtype_val p]
    exact hMin
  have hSub : centeredUnitShapeSet (Fin 4) ⊆ S := fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hMax : IsLocalMaxOn (fun q => newtonPotential q.1 q.2) (centeredUnitShapeSet (Fin 4)) p.val := by
    filter_upwards [hMin'.filter_mono (nhdsWithin_mono p.val hSub), self_mem_nhdsWithin] with q hq hqS
    have hqD : ∀ i j, i ≠ j → (q.1 i, q.2 i) ≠ (q.1 j, q.2 j) := hqS.2.2.2
    rw [hpVal] at hq
    simp only [extendedInversePotential, if_pos hqD] at hq
    exact (inv_le_inv₀ hPot (shapePotential_pos q hqD)).mp hq
  exact centeredUnit_potential_no_localMax p.val.1 p.val.2 hS hMax

/-- Once the collision set is known to be preconnected, adjoining it to
each strict potential superlevel gives a preconnected set. -/
theorem strictPotentialSuperlevel_with_collisions_isPreconnected
    [LocallyConnectedSpace (centeredUnitInertiaSphere (Fin 4))]
    (U : ℝ) (hU : 0 < U) (hCollision : IsPreconnected centeredUnitCollisionSet) :
    IsPreconnected {p : centeredUnitInertiaSphere (Fin 4) | extendedInversePotential p.val < U⁻¹} := by
  classical
  let S := centeredUnitInertiaSphere (Fin 4)
  let f (p : S) := extendedInversePotential p.val
  letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_centeredUnitInertiaSphere
  have hC : Continuous f := continuous_extendedInversePotential.comp continuous_subtype_val
  refine strictSuperlevel_isPreconnected_of_localMax_set (Y := ℝᵒᵈ) f hC (U⁻¹)
    (isClosed_le hC continuous_const).isCompact hCollision ?_ ?_
  · intro p hp
    have hp' : ¬∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j) := hp
    change f p < U⁻¹
    simpa only [f, extendedInversePotential, if_neg hp'] using inv_pos.mpr hU
  · exact fun p _ hm hp => centeredUnit_inversePotential_no_localMin p hp hm

end SaariVerification
