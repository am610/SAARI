import SaariVerification.ReducedPhaseProjection
import SaariVerification.ProjectiveVelocityRealShape

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Specialize the projective equations coefficient by coefficient. -/
theorem map_projectiveShapeVelocityTest {R : Type*} [CommRing R] [Algebra ℂ R]
    (ev : R →ₐ[ℂ] ℂ) (x y : ι → R) (w : ι × ι → R) (uInv : R) (twoU : ℂ)
    {N : ℕ} (l : VelocityTestIndex N) :
    map ev.toRingHom (projectiveShapeVelocityTest x y w uInv twoU l) =
      projectiveShapeVelocityTest (ev ∘ x) (ev ∘ y) (ev ∘ w) (ev uInv) twoU l := by
  have hSub : (mapAlgHom ev).comp (shapeVelocitySubstitution x y w uInv) =
      shapeVelocitySubstitution (ev ∘ x) (ev ∘ y) (ev ∘ w) (ev uInv) := by
    apply MvPolynomial.algHom_ext
    intro e
    cases e with
    | none => simp [shapeVelocitySubstitution, kineticFormOver, mapAlgHom]
    | some e =>
      rcases e with ⟨k, i⟩ | ⟨i, j⟩
      · fin_cases k <;> simp [shapeVelocitySubstitution, mapAlgHom]
      · simp [shapeVelocitySubstitution, mapAlgHom]
  cases l with
  | none => simp [projectiveShapeVelocityTest, radialVelocityForm]
  | some k =>
    rcases k with k | n
    · simp [projectiveShapeVelocityTest, shapeVelocityTest, velocityCenterFormOver]
    · change map ev.toRingHom (homogeneousComponent n.val
        (shapeVelocitySubstitution x y w uInv
          (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) n.val))) =
        homogeneousComponent n.val (shapeVelocitySubstitution (ev ∘ x) (ev ∘ y) (ev ∘ w) (ev uInv)
          (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) n.val))
      have he : map ev.toRingHom (homogeneousComponent n.val
          (shapeVelocitySubstitution x y w uInv
            (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) n.val))) =
          homogeneousComponent n.val (map ev.toRingHom (shapeVelocitySubstitution x y w uInv
            (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) n.val))) := by
        ext d
        rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
        by_cases h : d.degree = n.val <;> simp [h]
      rw [he]
      exact congrArg (homogeneousComponent n.val) (DFunLike.congr_fun hSub _)

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6200000 in
/-- At a collision-free real specialization of the orbit's reduced
shape ring, some complex velocity satisfies the affine virial equation
and the potential tests through order 57, with the physical force law. -/
theorem reducedShape_exists_real_shape_velocity
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (x y : Fin 4 → ℝ)
    (hDistinct : ∀ a b, a ≠ b → (x a, y a) ≠ (x b, y b))
    (hx : ∀ a, ev (q.shapeX i j a) = (x a : ℂ))
    (hy : ∀ a, ev (q.shapeY i j a) = (y a : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance x y e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ v : VelocityIndex (Fin 4) → ℂ,
      (∀ k : Fin 2, ∑ a, v (k, a) = 0) ∧
      (∑ a, ((x a : ℂ) * v (0, a) + (y a : ℂ) * v (1, a))) = 0 ∧
      aeval v kineticForm = (q.potential t₀ : ℂ) ∧
      ∀ n < 58, aeval (realShapeVelocityPhaseValue x y (fun a => v (0, a)) (fun a => v (1, a)) 1)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * (q.potential t₀ : ℂ))) n) = 0 := by
  obtain ⟨v, hv, hTest⟩ := q.reducedShape_exists_projective_velocity ho hc hcenter hij ht₀ hI ev 57
  let U := (q.potential t₀ : ℂ)
  have hU : U ≠ 0 := Complex.ofReal_ne_zero.mpr (q.potential_positive ht₀).ne'
  apply exists_virial_velocity_of_projective_real_shape (show Fintype.card (Fin 4) = 4 by simp)
    x y hDistinct U hU v hv
  · intro k
    have he := hTest (some (.inl k))
    simpa only [projectiveShapeVelocityTest, shapeVelocityTest, velocityCenterFormOver,
      eval₂_sum, eval₂_X] using he
  · have he := hTest none
    simp only [projectiveShapeVelocityTest, eval₂_radialVelocityForm] at he
    change ∑ a, (ev (q.shapeX i j a) * v (0, a) + ev (q.shapeY i j a) * v (1, a)) = 0 at he
    simpa only [hx, hy] using he
  · intro n
    have he := hTest (some (.inr n))
    rw [eval₂_eq_eval_map, map_projectiveShapeVelocityTest] at he
    have hX : ev ∘ q.shapeX i j = fun a => (x a : ℂ) := funext hx
    have hY : ev ∘ q.shapeY i j = fun a => (y a : ℂ) := funext hy
    have hW : ev ∘ q.shapeReciprocal i j = fun e => (((newtonDistance x y e.1 e.2)⁻¹ : ℝ) : ℂ) :=
      funext hw
    have hU₂ : ((2 * q.potential t₀ : ℝ) : ℂ) = 2 * U := by push_cast; rfl
    rw [hX, hY, hW, ev.commutes, hU₂] at he
    exact he

end

end SaariVerification.NewtonianTrajectory
