import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import SaariVerification.ConstantDistances

/-!
The complex affine coordinate ring of the ordered squared-distance data.
A zero-dimensional Noetherian ring has finitely many prime ideals.
Each complex point evaluation is determined by its kernel.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- A complex polynomial in the ordered squared distances. -/
abbrev DistancePolynomial (ι : Type*) := MvPolynomial (ι × ι) ℂ

/-- Evaluate a squared-distance polynomial at the physical configuration. -/
def distanceEvaluation (t : ℝ) : DistancePolynomial ι →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun e => (q.squaredDistanceProfile t e : ℂ))

/-- The vanishing ideal of the complex Zariski closure of the real
    squared-distance image. -/
def distanceIdeal : Ideal (DistancePolynomial ι) :=
  ⨅ t : times, RingHom.ker (q.distanceEvaluation t).toRingHom

/-- The coordinate ring of the squared-distance closure. -/
abbrev DistanceCoordinateRing := DistancePolynomial ι ⧸ q.distanceIdeal

private def distanceEvaluationOnQuotient (t : ℝ) (ht : t ∈ times) :
    q.DistanceCoordinateRing →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ q.distanceIdeal (q.distanceEvaluation t) (fun p hp => by
    have h := (Ideal.mem_iInf.mp hp) ⟨t, ht⟩
    exact RingHom.mem_ker.mp h)

private theorem eq_of_same_kernel {R : Type*} [CommRing R] [Algebra ℂ R]
    {a b : R →ₐ[ℂ] ℂ} (h : RingHom.ker a.toRingHom = RingHom.ker b.toRingHom) :
    a = b := by
  ext z
  have hz : z - algebraMap ℂ R (a z) ∈ RingHom.ker a.toRingHom := by
    change a (z - algebraMap ℂ R (a z)) = 0
    rw [map_sub, a.commutes]
    exact sub_self (a z)
  rw [h] at hz
  have he : b (z - algebraMap ℂ R (a z)) = 0 := RingHom.mem_ker.mp hz
  rw [map_sub, b.commutes, sub_eq_zero] at he
  exact he.symm

/-- If the complex distance closure has dimension zero, the Newtonian
    trajectory is a uniform rigid rotation. -/
theorem rigid_of_zero_dimensional_distance_ring [Nontrivial ι]
    [Ring.KrullDimLE 0 q.DistanceCoordinateRing]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (h₀ : t₀ ∈ times) : q.IsRigidRotation := by
  have hprimes : {I : Ideal q.DistanceCoordinateRing | I.IsPrime}.Finite := by
    have hmin := (⊥ : Ideal q.DistanceCoordinateRing).finite_minimalPrimes_of_isNoetherianRing
    have he : (⊥ : Ideal q.DistanceCoordinateRing).minimalPrimes =
        {I : Ideal q.DistanceCoordinateRing | I.IsPrime} := by
      ext I
      simp only [Ring.KrullDimLE.mem_minimalPrimes_iff, bot_le, and_true, Set.mem_setOf_eq]
    rwa [he] at hmin
  letI : Finite {I : Ideal q.DistanceCoordinateRing | I.IsPrime} := hprimes.to_subtype
  let primeKernel (a : q.DistanceCoordinateRing →ₐ[ℂ] ℂ) :
      {I : Ideal q.DistanceCoordinateRing | I.IsPrime} :=
    ⟨RingHom.ker a.toRingHom, RingHom.ker_isPrime a.toRingHom⟩
  have hinj : Function.Injective primeKernel := fun _ _ h =>
    eq_of_same_kernel (congrArg Subtype.val h)
  letI : Finite (q.DistanceCoordinateRing →ₐ[ℂ] ℂ) := Finite.of_injective primeKernel hinj
  let profile (a : q.DistanceCoordinateRing →ₐ[ℂ] ℂ) (e : ι × ι) :=
    (a (Ideal.Quotient.mkₐ ℂ q.distanceIdeal (MvPolynomial.X e))).re
  apply q.rigid_of_finite_distance_image ho hc hcenter h₀
  refine (Set.finite_range profile).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨q.distanceEvaluationOnQuotient t ht, ?_⟩
  funext e
  change ((q.distanceEvaluation t) (MvPolynomial.X e)).re = _
  simp only [distanceEvaluation, MvPolynomial.aeval_X, Complex.ofReal_re]

end
end SaariVerification.NewtonianTrajectory
