import SaariVerification.CentralKiteNoLocalMinimum
import SaariVerification.FourBodyCentralProfiles
import SaariVerification.PotentialLevelBoundary

namespace SaariVerification

open Set Filter Topology
open scoped BigOperators

private abbrev Shape := (Fin 4 → ℝ) × (Fin 4 → ℝ)
private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

private theorem potential_localMin_transport (f : Shape → Shape) (p q : Shape)
    (hF : Continuous f) (hShape : MapsTo f (centeredUnitShapeSet (Fin 4)) (centeredUnitShapeSet (Fin 4)))
    (hU : ∀ a, newtonPotential (f a).1 (f a).2 = newtonPotential a.1 a.2)
    (hEq : f q = p)
    (hMin : IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) p) :
    IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) q := by
  have hT := hF.continuousAt.continuousWithinAt.tendsto_nhdsWithin (x := q) hShape
  rw [hEq] at hT
  have hBase := hU q
  rw [hEq] at hBase
  filter_upwards [hT.eventually hMin] with a ha
  change newtonPotential p.1 p.2 ≤ newtonPotential (f a).1 (f a).2 at ha
  rw [hU, hBase] at ha
  exact ha

private theorem reflect_preserves_unitShape :
    MapsTo (fun p : Shape => (p.1, -p.2)) (centeredUnitShapeSet (Fin 4)) (centeredUnitShapeSet (Fin 4)) := by
  rintro ⟨x, y⟩ ⟨hx, hy, hI, hD⟩
  refine ⟨hx, ?_, ?_, ?_⟩
  · simpa only [Pi.neg_apply, Finset.sum_neg_distrib, hy, neg_zero]
  · simpa only [inertia, Pi.neg_apply, neg_sq] using hI
  · intro i j hij he
    have hX := congrArg Prod.fst he
    have hY : -y i = -y j := congrArg Prod.snd he
    exact hD i j hij (Prod.ext hX (neg_injective hY))

private theorem potential_localMin_reflect (p : Shape)
    (hMin : IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) p) :
    IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) (p.1, -p.2) := by
  refine potential_localMin_transport (fun p => (p.1, -p.2)) p (p.1, -p.2)
    (by fun_prop) reflect_preserves_unitShape (fun a => ?_) (by simp) hMin
  simp only [newtonPotential, newtonDistance_reflect_vertical]

private theorem potential_localMin_rotate (p : Shape) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (hMin : IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) p) :
    IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) (rotateShape c s p) := by
  have hh : c ^ 2 + (-s) ^ 2 = 1 := by simpa only [neg_sq] using h
  refine potential_localMin_transport (rotateShape c (-s)) p (rotateShape c s p)
    (rotateShape_continuous c (-s)) (rotateShape_preserves_unitShape c (-s) hh)
    (rotateShape_preserves_potential c (-s) hh) ?_ hMin
  apply Prod.ext <;> funext i <;> dsimp only [rotateShape]
  · linear_combination p.1 i * h
  · linear_combination p.2 i * h

private theorem potential_localMin_relabel (p : Shape) (e : Equiv.Perm (Fin 4))
    (hMin : IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) p) :
    IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) (p.1 ∘ e, p.2 ∘ e) := by
  refine potential_localMin_transport (fun a => (a.1 ∘ e.symm, a.2 ∘ e.symm)) p (p.1 ∘ e, p.2 ∘ e)
    ?_ (fun a ha => unitShape_relabel a.1 a.2 e.symm ha)
    (fun a => NewtonianTrajectory.newtonPotential_relabel a.1 a.2 e.symm) ?_ hMin
  · exact (continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_snd)
  · apply Prod.ext <;> funext i <;> simp only [Function.comp_apply, Equiv.apply_symm_apply]

private theorem potential_localMin_of_ordered_min (p : ShapeSphere) (hD :
    ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j))
    (hMin : IsLocalMin orderedUnitPotential p) :
    IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) p.val := by
  classical
  have hM : ∀ᶠ a in 𝓝[centeredUnitInertiaSphere (Fin 4)] p.val,
      -(extendedInversePotential p.val) ≤ -(extendedInversePotential a) := by
    rw [← map_nhds_subtype_val p]
    exact hMin
  have hSub : centeredUnitShapeSet (Fin 4) ⊆ centeredUnitInertiaSphere (Fin 4) :=
    fun a ha => ⟨ha.1, ha.2.1, ha.2.2.1⟩
  have hPos (a : Shape) (hd : ∀ i j, i ≠ j → (a.1 i, a.2 i) ≠ (a.1 j, a.2 j)) :
      0 < newtonPotential a.1 a.2 :=
    (inv_pos.mpr (newtonDistance_pos _ _ _ _ (hd 0 1 (by decide)))).trans_le
      (inverse_distance_le_potential _ _ (by decide : (0 : Fin 4) ≠ 1))
  filter_upwards [hM.filter_mono (nhdsWithin_mono p.val hSub), self_mem_nhdsWithin] with a ha hA
  have haD := hA.2.2.2
  rw [extendedInversePotential, if_pos hD, extendedInversePotential, if_pos haD, neg_le_neg_iff] at ha
  exact (inv_le_inv₀ (hPos a haD) (hPos p.val hD)).mp ha

private theorem centeredKite_square_unitProfile : centeredKiteUnitProfile 1 0 = fourBodySquareProfile := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredKiteUnitProfile, fourBodySquareProfile, centeredKiteCoordinates, newtonDistance_sq, squaredDistance,
      inertia, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private theorem localMin_reflected_pair_square (x y : Fin 4 → ℝ) (lam : ℝ) (hLam : 0 < lam)
    (hShape : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i)
    (h02 : newtonDistance x y 0 2 = newtonDistance x y 0 3)
    (h12 : newtonDistance x y 1 2 = newtonDistance x y 1 3)
    (hMin : IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) (x, y)) :
    fourBodyDistanceSquareProfile x y = fourBodySquareProfile := by
  obtain ⟨c, s, r, z, t, hcs, hr, hz, hxR, hyR, hAX, hAY⟩ :=
    central_unit_reflected_pair_coordinates x y lam hShape hAx hAy h02 h12
  let X (i : Fin 4) := r * (centeredKiteCoordinates z t).1 i
  let Y (i : Fin 4) := r * (centeredKiteCoordinates z t).2 i
  have hMinR := potential_localMin_rotate (x, y) c s hcs hMin
  have hCanonical : (X, Y) ∈ centeredUnitShapeSet (Fin 4) ∧
      IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) (X, Y) := by
    rcases hyR with hyR | hyR
    · have h : rotateShape c s (x, y) = (X, Y) := Prod.ext hxR hyR
      exact ⟨h ▸ rotateShape_preserves_unitShape c s hcs hShape, h ▸ hMinR⟩
    · have h : rotateShape c s (x, y) = (X, -Y) := Prod.ext hxR hyR
      have hS : (X, -Y) ∈ centeredUnitShapeSet (Fin 4) := h ▸ rotateShape_preserves_unitShape c s hcs hShape
      have hM : IsLocalMinOn (fun a => newtonPotential a.1 a.2) (centeredUnitShapeSet (Fin 4)) (X, -Y) := h ▸ hMinR
      exact ⟨by simpa only [neg_neg] using reflect_preserves_unitShape hS,
        by simpa only [neg_neg] using potential_localMin_reflect (X, -Y) hM⟩
  rcases centeredKite_separation_relation z t hz (by positivity : 0 < lam * r ^ 3) hAX hAY with
    ⟨ht, hz1⟩ | ⟨ht, _⟩
  · have hI := hCanonical.1.2.2.1
    have hScaled : r ^ 2 * inertia (centeredKiteCoordinates z t).1 (centeredKiteCoordinates z t).2 = 1 :=
      (inertia_coordinate_scale _ _ r).symm.trans hI
    funext i j
    change newtonDistance x y i j ^ 2 = fourBodySquareProfile i j
    have hDist := (NewtonianTrajectory.rotate_distance c s hcs x y i j).symm
    have hY : newtonDistance x y i j = r * newtonDistance (centeredKiteCoordinates z t).1
        (centeredKiteCoordinates z t).2 i j := by
      rw [hxR] at hDist
      rcases hyR with hyR | hyR
      · rw [hyR, newtonDistance_coordinate_scale _ _ r hr.le] at hDist
        exact hDist
      · rw [hyR, show (fun i => -(r * (centeredKiteCoordinates z t).2 i)) =
          (fun i => r * (-(centeredKiteCoordinates z t).2) i) by funext i; simp only [Pi.neg_apply, mul_neg],
          newtonDistance_coordinate_scale _ _ r hr.le, newtonDistance_reflect_vertical] at hDist
        exact hDist
    have hR : r ^ 2 = 1 / inertia (centeredKiteCoordinates z t).1 (centeredKiteCoordinates z t).2 :=
      (eq_div_iff (by intro he; rw [he, mul_zero] at hScaled; norm_num at hScaled)).mpr hScaled
    rw [hz1, ht] at hY hR
    rw [hY, mul_pow, hR, ← centeredKite_square_unitProfile, centeredKiteUnitProfile]
    ring
  · exact (centralKite_unit_no_localMin z t r (lam * r ^ 3) hz hr (by positivity) ht hAX hAY
      hCanonical.1 hCanonical.2).elim

/-- Every collision-free local minimum at unit inertia has the square
distance profile after a relabeling. -/
theorem orderedUnitPotential_localMin_square_profile (p : ShapeSphere)
    (hD : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j))
    (hMin : IsLocalMin orderedUnitPotential p) :
    ∃ e : Equiv.Perm (Fin 4),
      relabelFourBodyProfile e (fourBodyDistanceSquareProfile p.val.1 p.val.2) = fourBodySquareProfile := by
  let x := p.val.1
  let y := p.val.2
  let lam := newtonPotential x y
  have hLam : 0 < lam :=
    (inv_pos.mpr (newtonDistance_pos _ _ _ _ (hD 0 1 (by decide)))).trans_le
      (inverse_distance_le_potential _ _ (by decide : (0 : Fin 4) ≠ 1))
  have hs : (x, y) ∈ centeredUnitShapeSet (Fin 4) := ⟨p.property.1, p.property.2.1, p.property.2.2, hD⟩
  have hLocal := potential_localMin_of_ordered_min p hD hMin
  obtain ⟨hAx, hAy⟩ := orderedUnitPotential_localMin_isCentral p hD hMin
  by_cases hTri : ∃ i j k : Fin 4, (x i - x k) * (y j - y k) - (x j - x k) * (y i - y k) ≠ 0
  · obtain ⟨e, he | ⟨he0, he1⟩⟩ := noncollinear_central_square_or_reflected_pair x y hLam hs hAx hAy hTri
    · exact ⟨e, he⟩
    · refine ⟨e, localMin_reflected_pair_square (x ∘ e) (y ∘ e) lam hLam (unitShape_relabel x y e hs)
        (fun i => (NewtonianTrajectory.acceleration_relabel x y x e i).trans (hAx (e i)))
        (fun i => (NewtonianTrajectory.acceleration_relabel x y y e i).trans (hAy (e i))) he0 he1
        (potential_localMin_relabel p.val e hLocal)⟩
  · exfalso
    apply centeredUnit_collinear_potential_no_localMin x y hs _ hLocal
    intro i j k
    rw [mul_comm (y i - y k)]
    exact not_not.mp (fun h => hTri ⟨i, j, k, h⟩)

end SaariVerification
