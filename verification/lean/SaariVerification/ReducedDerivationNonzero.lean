import SaariVerification.ConstantDistances
import SaariVerification.ReducedPhaseAlgebra

/-!
If the reduced phase derivation vanishes on its function field, the
reciprocal distances have zero derivative throughout the real orbit.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

set_option maxHeartbeats 1300000 in
/-- A nonrigid Newtonian trajectory induces a nonzero derivation
    of its reduced phase function field. -/
theorem reducedPhaseFieldDerivation_ne_zero (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times) {i j : ι} (hij : i ≠ j)
    (hn : ¬ q.IsRigidRotation) :
    q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij ≠ 0 := by
  intro hD
  letI : (q.reducedPhaseIdeal i j).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ hij
  let R := q.ReducedPhaseCoordinateRing i j
  let L := q.ReducedPhaseFunctionField i j
  have hZero (p : PhasePolynomial (PhaseIndex ι)) :
      lieDerivative (reducedPhaseVectorField i j) p ∈ q.reducedPhaseIdeal i j := by
    let a := Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) p
    have h := q.reducedPhaseFieldDerivation_algebraMap ho hc ⟨t₀, ht₀⟩ hij a
    rw [hD, Derivation.zero_apply] at h
    have he : q.reducedPhaseDerivation ho hij a = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective R L)).mp h.symm
    rw [q.reducedPhaseDerivation_apply_mk ho hij p] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  have hDeriv (e : PhaseIndex ι) (t : ℝ) (ht : t ∈ times) :
      HasDerivAt (fun u => q.reducedPhaseValue i j u e) 0 t := by
    have h := mem_polynomialFlowIdeal.mp (hZero (MvPolynomial.X e)) t ht
    rw [lieDerivative_X] at h
    simpa only [h] using q.hasDerivAt_reducedPhaseValue ht hij e
  apply hn (q.rigid_of_constant_distances ho hc hcenter ht₀ ?_)
  intro t ht a b
  let e : PhaseIndex ι := .inr (a, b)
  have h := ho.is_const_of_deriv_eq_zero hc
    (fun u hu => (hDeriv e u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hDeriv e u hu).deriv) ht ht₀
  change (((newtonDistance (q.x t) (q.y t) a b)⁻¹ : ℝ) : ℂ) =
    (((newtonDistance (q.x t₀) (q.y t₀) a b)⁻¹ : ℝ) : ℂ) at h
  exact congrArg (fun d : ℝ => d ^ 2) (inv_injective (Complex.ofReal_injective h))

end
end SaariVerification.NewtonianTrajectory
