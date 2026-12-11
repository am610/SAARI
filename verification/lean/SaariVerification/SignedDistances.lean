import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import SaariVerification.DistanceAlgebra

/-!
The signed-length closure, obtained by adjoining square roots of the
squared distances. The morphism respects the physical branch, is injective
and is finite. The construction also applies to reducible distance closures.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- The positive lengths on the physical trajectory. Their complex
    Zariski closure encodes the signed lengths used at the boundary. -/
def signedDistanceProfile (t : ℝ) (e : ι × ι) : ℝ :=
  newtonDistance (q.x t) (q.y t) e.1 e.2

theorem signedDistanceProfile_sq (t : ℝ) (e : ι × ι) :
    q.signedDistanceProfile t e ^ 2 = q.squaredDistanceProfile t e :=
  newtonDistance_sq (q.x t) (q.y t) e.1 e.2

/-- Evaluate a signed-distance polynomial on the physical branch. -/
def signedDistanceEvaluation (t : ℝ) : DistancePolynomial ι →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun e => (q.signedDistanceProfile t e : ℂ))

/-- The complex vanishing ideal of the physical signed-distance image. -/
def signedDistanceIdeal : Ideal (DistancePolynomial ι) :=
  ⨅ t : times, RingHom.ker (q.signedDistanceEvaluation t).toRingHom

/-- The coordinate ring of the signed-distance closure. -/
abbrev SignedDistanceCoordinateRing := DistancePolynomial ι ⧸ q.signedDistanceIdeal

abbrev SignedDistanceField := FractionRing q.SignedDistanceCoordinateRing

/-- The signed coordinate function for an ordered edge. -/
def signedCoordinate (e : ι × ι) : q.SignedDistanceCoordinateRing :=
  Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal (MvPolynomial.X e)

/-- Point evaluation on the signed-distance coordinate ring. -/
def evalSignedCoordinateRing (t : ℝ) (ht : t ∈ times) :
    q.SignedDistanceCoordinateRing →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ q.signedDistanceIdeal (q.signedDistanceEvaluation t) (fun _ hp =>
    RingHom.mem_ker.mp ((Ideal.mem_iInf.mp hp) ⟨t, ht⟩))

@[simp] theorem eval_signedCoordinate (t : ℝ) (ht : t ∈ times) (e : ι × ι) :
    q.evalSignedCoordinateRing t ht (q.signedCoordinate e) = q.signedDistanceProfile t e := by
  change q.signedDistanceEvaluation t (MvPolynomial.X e) = _
  simp only [signedDistanceEvaluation, MvPolynomial.aeval_X]

/-- A regular function on the signed-distance closure is determined by
    its values on the physical trajectory. -/
theorem signedCoordinateRing_ext {a b : q.SignedDistanceCoordinateRing}
    (h : ∀ t (ht : t ∈ times),
      q.evalSignedCoordinateRing t ht a = q.evalSignedCoordinateRing t ht b) : a = b := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal b
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_iInf.mpr
  rintro ⟨t, ht⟩
  apply RingHom.mem_ker.mpr
  have ht' : q.signedDistanceEvaluation t f = q.signedDistanceEvaluation t g := h t ht
  change q.signedDistanceEvaluation t (f - g) = 0
  rw [map_sub, ht', sub_self]

theorem signedCoordinate_comm (i j : ι) : q.signedCoordinate (i, j) = q.signedCoordinate (j, i) := by
  apply q.signedCoordinateRing_ext
  simpa only [eval_signedCoordinate, signedDistanceProfile] using
    fun t (_ : t ∈ times) => congrArg (fun r : ℝ => (r : ℂ))
      (newtonDistance_comm (q.x t) (q.y t) i j)

@[simp] theorem signedCoordinate_self (i : ι) : q.signedCoordinate (i, i) = 0 := by
  apply q.signedCoordinateRing_ext
  intro t ht
  simp [signedDistanceProfile]

private def squareSubstitution (ι : Type*) : DistancePolynomial ι →ₐ[ℂ] DistancePolynomial ι :=
  MvPolynomial.aeval (fun e => MvPolynomial.X e ^ 2)

private theorem evaluate_squareSubstitution (t : ℝ) (p : DistancePolynomial ι) :
    q.signedDistanceEvaluation t (squareSubstitution ι p) = q.distanceEvaluation t p := by
  have he : (q.signedDistanceEvaluation t).comp (squareSubstitution ι) =
      q.distanceEvaluation t := by
    apply MvPolynomial.algHom_ext
    intro e
    simp only [AlgHom.comp_apply, squareSubstitution, MvPolynomial.aeval_X,
      map_pow, signedDistanceEvaluation, distanceEvaluation]
    exact_mod_cast q.signedDistanceProfile_sq t e
  exact DFunLike.congr_fun he p

private theorem squareSubstitution_mem_iff (p : DistancePolynomial ι) :
    squareSubstitution ι p ∈ q.signedDistanceIdeal ↔ p ∈ q.distanceIdeal := by
  simp only [signedDistanceIdeal, distanceIdeal, Ideal.mem_iInf, RingHom.mem_ker]
  change (∀ t : times, q.signedDistanceEvaluation t (squareSubstitution ι p) = 0) ↔
    (∀ t : times, q.distanceEvaluation t p = 0)
  simp only [evaluate_squareSubstitution]

theorem distanceIdeal_isPrime_of_signed [q.signedDistanceIdeal.IsPrime] :
    q.distanceIdeal.IsPrime := by
  have he : q.distanceIdeal =
      q.signedDistanceIdeal.comap (squareSubstitution ι).toRingHom := by
    ext p
    exact (q.squareSubstitution_mem_iff p).symm
  rw [he]
  exact Ideal.IsPrime.comap (squareSubstitution ι).toRingHom

/-- Pull back squared-distance functions along coordinatewise squaring. -/
def squaredToSigned : q.DistanceCoordinateRing →ₐ[ℂ] q.SignedDistanceCoordinateRing :=
  Ideal.Quotient.liftₐ q.distanceIdeal
    ((Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal).comp (squareSubstitution ι))
    (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr ((q.squareSubstitution_mem_iff p).mpr hp))

theorem squaredToSigned_injective : Function.Injective q.squaredToSigned := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro a ha
  rw [Ideal.mem_bot]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.distanceIdeal a
  have hp : Ideal.Quotient.mk q.signedDistanceIdeal (squareSubstitution ι p) = 0 :=
    RingHom.mem_ker.mp ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((q.squareSubstitution_mem_iff p).mp (Ideal.Quotient.eq_zero_iff_mem.mp hp))

theorem squaredToSigned_X (e : ι × ι) :
    q.squaredToSigned (Ideal.Quotient.mkₐ ℂ q.distanceIdeal (MvPolynomial.X e)) =
      (Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal (MvPolynomial.X e)) ^ 2 := by
  change Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal (squareSubstitution ι (MvPolynomial.X e)) = _
  rw [squareSubstitution, MvPolynomial.aeval_X, map_pow]

/-- Every signed-distance function is integral over the squared-distance
    coordinate ring. Each coordinate satisfies its monic square equation. -/
theorem squaredToSigned_isIntegral : q.squaredToSigned.toRingHom.IsIntegral := by
  letI : Algebra q.DistanceCoordinateRing q.SignedDistanceCoordinateRing :=
    q.squaredToSigned.toRingHom.toAlgebra
  have hcoord (e : ι × ι) : IsIntegral q.DistanceCoordinateRing
      (Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal (MvPolynomial.X e)) := by
    let d := Ideal.Quotient.mkₐ ℂ q.distanceIdeal (MvPolynomial.X e)
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change _ - q.squaredToSigned d = 0
    rw [q.squaredToSigned_X, sub_self]
  intro s
  change IsIntegral q.DistanceCoordinateRing s
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal s
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal (MvPolynomial.C c) =
        algebraMap q.DistanceCoordinateRing q.SignedDistanceCoordinateRing
          (algebraMap ℂ q.DistanceCoordinateRing c) := by
      change algebraMap ℂ q.SignedDistanceCoordinateRing c =
        q.squaredToSigned (algebraMap ℂ q.DistanceCoordinateRing c)
      exact (q.squaredToSigned.commutes c).symm
    rw [he]
    exact isIntegral_algebraMap
  | add p r hp hr =>
    simpa only [map_add] using hp.add hr
  | mul_X p e hp =>
    simpa only [map_mul] using hp.mul (hcoord e)

/-- The signed-distance coordinate ring is finite over the squared-distance
    coordinate ring. -/
theorem squaredToSigned_finite : q.squaredToSigned.toRingHom.Finite := by
  have hcomp : algebraMap ℂ q.SignedDistanceCoordinateRing =
      q.squaredToSigned.toRingHom.comp (algebraMap ℂ q.DistanceCoordinateRing) :=
    RingHom.ext fun c => (q.squaredToSigned.commutes c).symm
  have htype : q.squaredToSigned.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ q.DistanceCoordinateRing)
    rw [← hcomp, algebraMap_finiteType_iff_algebra_finiteType]
    infer_instance
  exact q.squaredToSigned_isIntegral.to_finite htype

end
end SaariVerification.NewtonianTrajectory
