import SaariVerification.ProjectiveVelocityForms

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem scale_shapeVelocitySubstitution (x y : ι → ℂ) (w : ι × ι → ℂ)
    (uInv c : ℂ) :
    (scalePolynomial c).comp (shapeVelocitySubstitution x y w uInv) =
      (shapeVelocitySubstitution x y w uInv).comp (scalePhaseVariables c) := by
  apply MvPolynomial.algHom_ext
  intro e
  cases e with
  | none =>
    simp only [AlgHom.comp_apply, shapeVelocitySubstitution, scalePhaseVariables, scalingWeight,
      aeval_X, map_mul, aeval_C, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    have hK : scalePolynomial c (kineticForm (ι := ι)) =
        C (c ^ 2) * kineticForm := by
      simp only [kineticForm, kineticFormOver, map_sum, map_add, map_pow, scalePolynomial,
        aeval_X, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hK, show scalePolynomial c (C uInv : PhasePolynomial (VelocityIndex ι)) = C uInv by
      simp [scalePolynomial]]
    ring
  | some e =>
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k <;> simp [shapeVelocitySubstitution, scalePhaseVariables, scalingWeight, scalePolynomial]
    · simp [shapeVelocitySubstitution, scalePhaseVariables, scalingWeight, scalePolynomial]

theorem shapeVelocitySubstitution_potentialJet_homogeneous (x y : ι → ℂ) (w : ι × ι → ℂ)
    (uInv twoU : ℂ) (n : ℕ) :
    (shapeVelocitySubstitution x y w uInv
      (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) n)).IsHomogeneous n := by
  apply isHomogeneous_of_scalePolynomial_two
  have h := DFunLike.congr_fun (scale_shapeVelocitySubstitution x y w uInv 2)
    (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) n)
  have hC : shapeVelocitySubstitution x y w uInv (C ((2 : ℂ) ^ n)) = C ((2 : ℂ) ^ n) := by
    simp [shapeVelocitySubstitution]
  simpa only [AlgHom.comp_apply, scale_potential_lieJet, map_mul, hC] using h

/-- Evaluate a homogeneous potential test at a real shape with an
arbitrary complex velocity. The force multiplier is the kinetic norm
divided by the potential. -/
theorem aeval_projectiveShapeVelocityTest_potential
    (x y : ι → ℝ) (U : ℂ) (v : VelocityIndex ι → ℂ) {N : ℕ} (n : Fin (N + 1)) :
    let X (i : ι) := (x i : ℂ)
    let Y (i : ι) := (y i : ℂ)
    let W (e : ι × ι) := ((newtonDistance x y e.1 e.2)⁻¹ : ℝ)
    aeval v (projectiveShapeVelocityTest X Y (fun e => W e) U⁻¹ (2 * U) (some (.inr n))) =
      aeval (realShapeVelocityPhaseValue x y (fun i => v (0, i)) (fun i => v (1, i))
        (U⁻¹ * aeval v kineticForm))
        (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) n.val) := by
  intro X Y W
  let f := shapeVelocitySubstitution X Y (fun e => (W e : ℂ)) U⁻¹
  let K := aeval v (kineticForm (ι := ι))
  have hComp : (aeval v).comp f =
      aeval (realShapeVelocityPhaseValue x y (fun i => v (0, i)) (fun i => v (1, i)) (U⁻¹ * K)) := by
    apply MvPolynomial.algHom_ext
    intro e
    cases e with
    | none => simp [f, shapeVelocitySubstitution, realShapeVelocityPhaseValue, K]
    | some e =>
      rcases e with ⟨k, i⟩ | ⟨i, j⟩
      · fin_cases k <;> simp [f, shapeVelocitySubstitution, realShapeVelocityPhaseValue, X, Y]
      · simp [f, shapeVelocitySubstitution, realShapeVelocityPhaseValue, W]
  let p : PhasePolynomial (ScaledPhaseIndex ι) :=
    lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) n.val
  change aeval v (homogeneousComponent n.val (f p)) = _
  have hP := shapeVelocitySubstitution_potentialJet_homogeneous X Y (fun e => (W e : ℂ)) U⁻¹ (2 * U) n.val
  rw [homogeneousComponent_of_mem hP, if_pos rfl]
  exact DFunLike.congr_fun hComp p

/-- A projective solution at a real four-body shape has nonzero kinetic
norm. Rescaling it restores the affine virial condition and gives the
unscaled physical potential tests through order 57. -/
theorem exists_virial_velocity_of_projective_real_shape [DecidableEq ι] [Nontrivial ι]
    (hFour : Fintype.card ι = 4)
    (x y : ι → ℝ) (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (U : ℂ) (hU : U ≠ 0) (v : VelocityIndex ι → ℂ) (hv : v ≠ 0)
    (hC : ∀ k : Fin 2, ∑ i, v (k, i) = 0)
    (hR : ∑ i, ((x i : ℂ) * v (0, i) + (y i : ℂ) * v (1, i)) = 0)
    (hjet : ∀ n : Fin 58, aeval v
      (projectiveShapeVelocityTest (fun i => (x i : ℂ)) (fun i => (y i : ℂ))
        (fun e => (((newtonDistance x y e.1 e.2)⁻¹ : ℝ) : ℂ)) U⁻¹ (2 * U)
        (N := 57) (some (.inr n))) = 0) :
    ∃ v' : VelocityIndex ι → ℂ,
      (∀ k : Fin 2, ∑ i, v' (k, i) = 0) ∧
      (∑ i, ((x i : ℂ) * v' (0, i) + (y i : ℂ) * v' (1, i))) = 0 ∧
      aeval v' kineticForm = U ∧
      ∀ n < 58, aeval (realShapeVelocityPhaseValue x y (fun i => v' (0, i)) (fun i => v' (1, i)) 1)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) n) = 0 := by
  let K := aeval v (kineticForm (ι := ι))
  let B := U⁻¹ * K
  have hJet (n : ℕ) (hn : n < 58) :
      aeval (realShapeVelocityPhaseValue x y (fun i => v (0, i)) (fun i => v (1, i)) B)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) n) = 0 :=
    (aeval_projectiveShapeVelocityTest_potential x y U v (N := 57) ⟨n, hn⟩).symm.trans (hjet ⟨n, hn⟩)
  have hB : B ≠ 0 := by
    intro hz
    have hZ := zero_velocity_of_zero_force_real_shape_through_57 hFour x y hDistinct
      (fun i => v (0, i)) (fun i => v (1, i)) (hC 0) (hC 1) (2 * U)
      (mul_ne_zero (by norm_num) hU) (fun n hn => by simpa only [hz] using hJet n hn)
    apply hv
    funext a
    obtain ⟨k, i⟩ := a
    fin_cases k
    · exact hZ.1 i
    · exact hZ.2 i
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq B⁻¹ (show 0 < 2 by decide)
  have hForce : c ^ 2 * B = 1 := by rw [hc, inv_mul_cancel₀ hB]
  let v' (e : VelocityIndex ι) := c * v e
  have hCs (k : Fin 2) : ∑ i, v' (k, i) = 0 := by
    simp only [v', ← Finset.mul_sum, hC, mul_zero]
  have hRs : (∑ i, ((x i : ℂ) * v' (0, i) + (y i : ℂ) * v' (1, i))) = 0 := by
    have he : (∑ i, ((x i : ℂ) * v' (0, i) + (y i : ℂ) * v' (1, i))) =
        c * ∑ i, ((x i : ℂ) * v (0, i) + (y i : ℂ) * v (1, i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [v']; ring)
    rw [he, hR, mul_zero]
  have hK : aeval v' kineticForm = c ^ 2 * K := by
    simp only [kineticForm, kineticFormOver, K, map_sum, map_add, map_pow, aeval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by dsimp only [v']; ring)
  have hKU : c ^ 2 * K = U := by
    change c ^ 2 * (U⁻¹ * K) = 1 at hForce
    calc
      c ^ 2 * K = U * U⁻¹ * (c ^ 2 * K) := by rw [mul_inv_cancel₀ hU, one_mul]
      _ = U * (c ^ 2 * (U⁻¹ * K)) := by ring
      _ = U := by rw [hForce, mul_one]
  refine ⟨v', hCs, hRs, hK.trans hKU, fun n hn => ?_⟩
  let s := realShapeVelocityPhaseValue x y (fun i => v (0, i)) (fun i => v (1, i)) B
  let s' := realShapeVelocityPhaseValue x y (fun i => v' (0, i)) (fun i => v' (1, i)) 1
  have he : aeval s' = (aeval s).comp (scalePhaseVariables c) := by
    apply MvPolynomial.algHom_ext
    intro e
    cases e with
    | none => simp [s, s', realShapeVelocityPhaseValue, scalePhaseVariables, scalingWeight, hForce]
    | some e =>
      rcases e with ⟨k, i⟩ | ⟨i, j⟩
      · fin_cases k <;> simp [s, s', realShapeVelocityPhaseValue, scalePhaseVariables, scalingWeight, v']
      · simp [s, s', realShapeVelocityPhaseValue, scalePhaseVariables, scalingWeight]
  change aeval s' (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) n) = 0
  rw [he, AlgHom.comp_apply, scale_potential_lieJet, map_mul, hJet n hn, mul_zero]

end

end SaariVerification.NewtonianTrajectory
