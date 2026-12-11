import SaariVerification.ReducedPhase
import SaariVerification.ProjectiveVelocityForms
import SaariVerification.ProjectiveVelocitySpecialization

/-!
The velocity coordinates in a reference-edge frame are integral over
the actual reduced shape field. At each time, freeze the rotation in
that frame and apply the physical velocity identities to the rotated
Newtonian trajectory.
-/
namespace SaariVerification.NewtonianTrajectory

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

private theorem eval_reducedVelocity {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    (e : VelocityIndex ι) :
    q.evalPhaseCoordinateRing t ht (q.reducedVelocity i j e) =
      (q.rotatedAt ht hij).actualVelocityPoint t e := by
  obtain ⟨k, l⟩ := e
  fin_cases k <;> simp [reducedVelocity, phaseValue, actualVelocityPoint, rotatedAt, rotate]

private theorem eval₂_reducedShapeVelocityTest_actual [Nontrivial ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {N : ℕ} (l : VelocityTestIndex N) :
    eval₂ (q.reducedShapeRing i j).val.toRingHom (q.reducedVelocity i j)
      (shapeVelocityTest (q.shapeX i j) (q.shapeY i j) (q.shapeReciprocal i j)
        (algebraMap ℂ (q.reducedShapeRing i j) ((q.potential t₀ : ℂ)⁻¹))
        ((2 * q.potential t₀ : ℝ) : ℂ) l) =
      if l = none then algebraMap ℂ q.PhaseCoordinateRing (q.potential t₀ : ℂ) else 0 := by
  classical
  apply sub_eq_zero.mp
  apply q.phaseCoordinateRing_eq_zero_of_eval
  intro t ht
  let r := q.rotatedAt ht hij
  let ev := q.evalReducedShapeRing i j t ht
  let φ := q.evalPhaseCoordinateRing t ht
  let I := algebraMap ℂ (q.reducedShapeRing i j) ((q.potential t₀ : ℂ)⁻¹)
  let U := ((2 * q.potential t₀ : ℝ) : ℂ)
  let f := shapeVelocityTest (q.shapeX i j) (q.shapeY i j) (q.shapeReciprocal i j) I U l
  have hv : φ.toRingHom ∘ q.reducedVelocity i j = r.actualVelocityPoint t :=
    funext (q.eval_reducedVelocity ht hij)
  have hmap : φ.toRingHom.comp (q.reducedShapeRing i j).val.toRingHom = ev.toRingHom := rfl
  have hp : r.potential t = q.potential t₀ :=
    (q.rotatedAt_potential ht hij t).trans (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  have hX (k : ι) : ev (q.shapeX i j k) = (r.x t k : ℂ) := q.eval_reducedX ht hij k
  have hY (k : ι) : ev (q.shapeY i j k) = (r.y t k : ℂ) := q.eval_reducedY ht hij k
  have hW (e : ι × ι) : ev (q.shapeReciprocal i j e) = r.phaseValue t (.inr e) :=
    (q.eval_phaseCoordinate t ht (.inr e)).trans (q.rotatedAt_reciprocal ht hij t e).symm
  have hInv : ev I = (r.potential t : ℂ)⁻¹ := by
    rw [ev.commutes, hp]
    rfl
  have hU : U = ((2 * r.potential t : ℝ) : ℂ) := by rw [hp]
  have hI' (τ : ℝ) (hτ : τ ∈ times) : r.moment τ = r.moment t := by
    rw [q.rotatedAt_moment ht hij τ, q.rotatedAt_moment ht hij t]
    exact (hI τ hτ).trans (hI t ht).symm
  have htest : φ (eval₂ (q.reducedShapeRing i j).val.toRingHom (q.reducedVelocity i j) f) =
      if l = none then (q.potential t₀ : ℂ) else 0 := by
    change φ.toRingHom (eval₂ (q.reducedShapeRing i j).val.toRingHom (q.reducedVelocity i j) f) = _
    rw [eval₂_comp_left, hv, hmap, eval₂_eq_eval_map]
    change aeval (r.actualVelocityPoint t) (map ev.toRingHom f) = _
    rw [r.map_shapeVelocityTest ev _ _ _ _ _ t hX hY hW hInv hU l,
      r.eval_finiteVelocityTest_actual ho hc (q.rotatedAt_centered ht hij hcenter) ht hI' l, hp]
  rw [map_sub, sub_eq_zero]
  change φ (eval₂ (q.reducedShapeRing i j).val.toRingHom (q.reducedVelocity i j) f) =
    φ (if l = none then algebraMap ℂ q.PhaseCoordinateRing (q.potential t₀ : ℂ) else 0)
  rw [htest]
  by_cases h : l = none <;> simp [h]

variable [q.phaseIdeal.IsPrime]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1400000 in
/-- Each reduced velocity coordinate is integral over the fraction field
    of the actual reference-edge shape ring. -/
theorem reducedVelocity_isIntegral_over_shape_field [Nontrivial ι] [DecidableEq ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (e : VelocityIndex ι) :
    letI : Algebra (q.ReducedShapeField i j) q.PhaseField :=
      (q.reducedShapeFieldToPhaseField i j).toRingHom.toAlgebra
    IsIntegral (q.ReducedShapeField i j) (algebraMap q.PhaseCoordinateRing q.PhaseField
      (q.reducedVelocity i j e)) := by
  let R := q.reducedShapeRing i j
  let F := q.ReducedShapeField i j
  let P := q.PhaseCoordinateRing
  let L := q.PhaseField
  let b := q.reducedShapeFieldToPhaseField i j
  letI : Algebra F L := b.toRingHom.toAlgebra
  let v (k : VelocityIndex ι) := algebraMap P L (q.reducedVelocity i j k)
  let ev := q.evalReducedShapeRing i j t₀ ht₀
  let I := algebraMap ℂ R ((q.potential t₀ : ℂ)⁻¹)
  let U := ((2 * q.potential t₀ : ℝ) : ℂ)
  let level := algebraMap ℂ F (q.potential t₀ : ℂ)
  let r := q.rotatedAt ht₀ hij
  have hp : r.potential t₀ = q.potential t₀ := q.rotatedAt_potential ht₀ hij t₀
  have hInv : ev I = (r.potential t₀ : ℂ)⁻¹ := by
    rw [ev.commutes, hp]
    rfl
  have hU : U = ((2 * r.potential t₀ : ℝ) : ℂ) := by rw [hp]
  have hAlg : (algebraMap F L).comp (algebraMap R F) = (algebraMap P L).comp R.val.toRingHom := by
    ext a
    exact q.reducedShapeFieldToPhaseField_algebraMap i j a
  have hv (N : ℕ) (l : VelocityTestIndex N) :
      aeval v (map (algebraMap R F) (shapeVelocityTest (q.shapeX i j) (q.shapeY i j)
        (q.shapeReciprocal i j) I U l)) = if l = none then algebraMap F L level else 0 := by
    have h := congrArg (algebraMap P L)
      (q.eval₂_reducedShapeVelocityTest_actual ho hc hcenter hij ht₀ hI l)
    rw [eval₂_comp_left] at h
    have heq : eval₂ ((algebraMap P L).comp R.val.toRingHom) v
        (shapeVelocityTest (q.shapeX i j) (q.shapeY i j) (q.shapeReciprocal i j) I U l) =
        algebraMap P L (if l = none then algebraMap ℂ P (q.potential t₀ : ℂ) else 0) := h
    rw [aeval_def, eval₂_map, hAlg, heq]
    by_cases hl : l = none
    · rw [if_pos hl, if_pos hl]
      change algebraMap P L (algebraMap ℂ P (q.potential t₀ : ℂ)) = b (algebraMap ℂ F _)
      rw [b.commutes, IsScalarTower.algebraMap_apply ℂ P L]
    · simp [hl]
  exact r.velocity_integral_over_shape_field ev (q.shapeX i j) (q.shapeY i j) (q.shapeReciprocal i j)
    I U level v ht₀ (fun k => q.eval_reducedX ht₀ hij k) (fun k => q.eval_reducedY ht₀ hij k)
    (fun k => (q.eval_phaseCoordinate t₀ ht₀ (.inr k)).trans (q.rotatedAt_reciprocal ht₀ hij t₀ k).symm)
    hInv hU hv e

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 5200000 in
/-- Every specialization of the reduced shape coordinate ring of a
centered constant-inertia trajectory carries a nonzero complex velocity
solving the radial, centering, and homogeneous potential tests. -/
theorem reducedShape_exists_projective_velocity [Nontrivial ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (N : ℕ) :
    ∃ v : VelocityIndex ι → ℂ, v ≠ 0 ∧ ∀ l : VelocityTestIndex N,
      eval₂ ev.toRingHom v
        (projectiveShapeVelocityTest (q.shapeX i j) (q.shapeY i j) (q.shapeReciprocal i j)
          (algebraMap ℂ _ ((q.potential t₀ : ℂ)⁻¹)) ((2 * q.potential t₀ : ℝ) : ℂ) l) = 0 := by
  classical
  let R := q.reducedShapeRing i j
  let P := q.PhaseCoordinateRing
  let L := q.PhaseField
  let a := algebraMap P L
  let b := R.val.toRingHom
  let v := q.reducedVelocity i j
  let I := algebraMap ℂ R ((q.potential t₀ : ℂ)⁻¹)
  let U := ((2 * q.potential t₀ : ℝ) : ℂ)
  let f : VelocityTestIndex N → MvPolynomial (VelocityIndex ι) R :=
    projectiveShapeVelocityTest (q.shapeX i j) (q.shapeY i j) (q.shapeReciprocal i j) I U
  have hv : a ∘ v ≠ 0 := by
    intro h
    have hZero : v = 0 := by
      funext e
      apply IsFractionRing.injective P L
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun h e
    have hK := q.eval₂_reducedShapeVelocityTest_actual ho hc hcenter hij ht₀ hI (N := N) none
    rw [if_pos rfl] at hK
    change eval₂ b v (kineticFormOver R) = _ at hK
    simp only [hZero, kineticFormOver, eval₂_sum, eval₂_add, eval₂_pow, eval₂_X, Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0), add_zero, Finset.sum_const_zero] at hK
    exact (map_ne_zero_iff (algebraMap ℂ P) (algebraMap ℂ P).injective).mpr
      (Complex.ofReal_ne_zero.mpr (q.potential_positive ht₀).ne') hK.symm
  apply exists_nonzero_zero_of_homogeneous_specialization ev (a.comp b)
    ((IsFractionRing.injective P L).comp Subtype.val_injective) f projectiveVelocityTestDegree
    (projectiveShapeVelocityTest_isHomogeneous _ _ _ _ _) (a ∘ v) hv
  intro l
  have hZero : eval₂ b v (f l) = 0 := by
    cases l with
    | none =>
      apply q.phaseCoordinateRing_eq_zero_of_eval
      intro t ht
      let φ := q.evalPhaseCoordinateRing t ht
      let r := q.rotatedAt ht hij
      let e := q.evalReducedShapeRing i j t ht
      have hRadial := (r.hasDerivAt_moment ht).unique
        ((hasDerivAt_const t (r.moment t₀)).congr_of_eventuallyEq (by
          filter_upwards [ho.mem_nhds ht] with τ hτ
          rw [q.rotatedAt_moment ht hij τ, q.rotatedAt_moment ht hij t₀, hI τ hτ]))
      change 2 * (∑ d, (r.x t d * r.vx t d + r.y t d * r.vy t d)) = 0 at hRadial
      have hR := (mul_eq_zero.mp hRadial).resolve_left (by norm_num)
      change φ.toRingHom (eval₂ b v (radialVelocityForm (q.shapeX i j) (q.shapeY i j))) = 0
      rw [eval₂_comp_left, eval₂_radialVelocityForm]
      have hMap : φ.toRingHom.comp b = e.toRingHom := rfl
      have hVel : φ.toRingHom ∘ v = r.actualVelocityPoint t :=
        funext (q.eval_reducedVelocity ht hij)
      rw [hMap, hVel]
      have hX (d : ι) : e (q.shapeX i j d) = r.x t d := q.eval_reducedX ht hij d
      have hY (d : ι) : e (q.shapeY i j d) = r.y t d := q.eval_reducedY ht hij d
      change (∑ d, (e (q.shapeX i j d) * (r.vx t d : ℂ) +
        e (q.shapeY i j d) * (r.vy t d : ℂ))) = 0
      simp_rw [hX, hY]
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_zero] using
        congrArg (fun v : ℝ => (v : ℂ)) hR
    | some k =>
      simpa only [f, projectiveShapeVelocityTest, Option.some_ne_none, if_false] using
        q.eval₂_reducedShapeVelocityTest_actual ho hc hcenter hij ht₀ hI (some k)
  rw [← eval₂_comp_left, hZero, map_zero]

end
end SaariVerification.NewtonianTrajectory
