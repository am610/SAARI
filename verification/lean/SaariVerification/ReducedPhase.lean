import SaariVerification.NewtonianPolynomialFlow
import SaariVerification.PlanarRotation

/-!
Fixing the real axis along a labelled reference edge gives polynomial
observables in the extended Newtonian phase coordinates. The reduced
positions, velocities, and reciprocal lengths have a common evaluation
on the orbit. At each instant the velocity is the inertial velocity
expressed in the rotated axes at that instant.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

abbrev phaseIdeal := polynomialFlowIdeal q.phaseValue times

abbrev PhaseCoordinateRing := PhasePolynomial (PhaseIndex ι) ⧸ q.phaseIdeal

abbrev PhaseField := FractionRing q.PhaseCoordinateRing

theorem phaseIdeal_isPrime (ho : IsOpen times) (hc : IsPreconnected times)
    (hn : times.Nonempty) : q.phaseIdeal.IsPrime :=
  polynomialFlowIdeal_isPrime phaseVectorField q.phaseValue ho hc hn
    (fun _ ht i => q.hasDerivAt_phaseValue ht i)

def evalPhaseCoordinateRing (t : ℝ) (ht : t ∈ times) : q.PhaseCoordinateRing →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ q.phaseIdeal (MvPolynomial.aeval (q.phaseValue t))
    (fun _ hp => mem_polynomialFlowIdeal.mp hp t ht)

theorem phaseCoordinateRing_eq_zero_of_eval (a : q.PhaseCoordinateRing)
    (h : ∀ t (ht : t ∈ times), q.evalPhaseCoordinateRing t ht a = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.phaseIdeal a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_polynomialFlowIdeal.mpr h)

def phaseCoordinate (i : PhaseIndex ι) : q.PhaseCoordinateRing :=
  Ideal.Quotient.mkₐ ℂ q.phaseIdeal (MvPolynomial.X i)

@[simp] theorem eval_phaseCoordinate (t : ℝ) (ht : t ∈ times) (i : PhaseIndex ι) :
    q.evalPhaseCoordinateRing t ht (q.phaseCoordinate i) = q.phaseValue t i :=
  MvPolynomial.aeval_X (q.phaseValue t) i

def frameCos (i j : ι) : q.PhaseCoordinateRing :=
  (q.phaseCoordinate (.inl (0, i)) - q.phaseCoordinate (.inl (0, j))) *
    q.phaseCoordinate (.inr (i, j))

def frameSin (i j : ι) : q.PhaseCoordinateRing :=
  (q.phaseCoordinate (.inl (1, i)) - q.phaseCoordinate (.inl (1, j))) *
    q.phaseCoordinate (.inr (i, j))

def frameCosAt (t : ℝ) (i j : ι) : ℝ :=
  (q.x t i - q.x t j) * (newtonDistance (q.x t) (q.y t) i j)⁻¹

def frameSinAt (t : ℝ) (i j : ι) : ℝ :=
  (q.y t i - q.y t j) * (newtonDistance (q.x t) (q.y t) i j)⁻¹

theorem frameAt_unit {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    (q.frameCosAt t i j) ^ 2 + (q.frameSinAt t i j) ^ 2 = 1 := by
  have hne := (newtonDistance_pos _ _ _ _ (q.distinct t ht i j hij)).ne'
  simp only [frameCosAt, frameSinAt, mul_pow, ← add_mul]
  change squaredDistance (q.x t i, q.y t i) (q.x t j, q.y t j) *
    ((newtonDistance (q.x t) (q.y t) i j)⁻¹) ^ 2 = 1
  rw [← newtonDistance_sq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hne)]

@[simp] theorem eval_frameCos (t : ℝ) (ht : t ∈ times) (i j : ι) :
    q.evalPhaseCoordinateRing t ht (q.frameCos i j) = (q.frameCosAt t i j : ℂ) := by
  simp [frameCos, frameCosAt, phaseValue]

@[simp] theorem eval_frameSin (t : ℝ) (ht : t ∈ times) (i j : ι) :
    q.evalPhaseCoordinateRing t ht (q.frameSin i j) = (q.frameSinAt t i j : ℂ) := by
  simp [frameSin, frameSinAt, phaseValue]

def reducedX (i j k : ι) : q.PhaseCoordinateRing :=
  q.frameCos i j * q.phaseCoordinate (.inl (0, k)) +
    q.frameSin i j * q.phaseCoordinate (.inl (1, k))

def reducedY (i j k : ι) : q.PhaseCoordinateRing :=
  q.frameCos i j * q.phaseCoordinate (.inl (1, k)) -
    q.frameSin i j * q.phaseCoordinate (.inl (0, k))

def reducedVelocity (i j : ι) (e : Fin 2 × ι) : q.PhaseCoordinateRing :=
  let k := e.2
  (![q.frameCos i j * q.phaseCoordinate (.inl (2, k)) +
      q.frameSin i j * q.phaseCoordinate (.inl (3, k)),
    q.frameCos i j * q.phaseCoordinate (.inl (3, k)) -
      q.frameSin i j * q.phaseCoordinate (.inl (2, k))] :
    Fin 2 → q.PhaseCoordinateRing) e.1

def rotatedAt {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    NewtonianTrajectory ι times :=
  q.rotate (q.frameCosAt t i j) (q.frameSinAt t i j) (q.frameAt_unit ht hij)

@[simp] theorem eval_reducedX {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) (k : ι) :
    q.evalPhaseCoordinateRing t ht (q.reducedX i j k) = ((q.rotatedAt ht hij).x t k : ℂ) := by
  simp [reducedX, phaseValue, rotatedAt, rotate]

@[simp] theorem eval_reducedY {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) (k : ι) :
    q.evalPhaseCoordinateRing t ht (q.reducedY i j k) = ((q.rotatedAt ht hij).y t k : ℂ) := by
  simp [reducedY, phaseValue, rotatedAt, rotate]

theorem rotatedAt_moment {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) (τ : ℝ) :
    (q.rotatedAt ht hij).moment τ = q.moment τ :=
  q.rotate_moment _ _ _ τ

theorem rotatedAt_potential {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) (τ : ℝ) :
    (q.rotatedAt ht hij).potential τ = q.potential τ := by
  simp [potential, newtonPotential, rotatedAt, rotate, rotate_distance _ _ (q.frameAt_unit ht hij)]

theorem rotatedAt_centered {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    (hc : q.IsCentered) : (q.rotatedAt ht hij).IsCentered :=
  q.rotate_centered _ _ _ hc

theorem rotatedAt_reciprocal {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    (τ : ℝ) (e : ι × ι) :
    (q.rotatedAt ht hij).phaseValue τ (.inr e) = q.phaseValue τ (.inr e) := by
  rcases e with ⟨a, b⟩
  simp [phaseValue, rotatedAt, rotate, rotate_distance _ _ (q.frameAt_unit ht hij)]

/-- The ring generated by coordinates in the reference-edge frame and the
    reciprocal pair distances, inside the full phase coordinate ring. -/
def reducedShapeRing (i j : ι) : Subalgebra ℂ q.PhaseCoordinateRing :=
  Algebra.adjoin ℂ (Set.range (q.reducedX i j) ∪ Set.range (q.reducedY i j) ∪
    Set.range (fun e : ι × ι => q.phaseCoordinate (.inr e)))

abbrev ReducedShapeField (i j : ι) := FractionRing (q.reducedShapeRing i j)

def shapeX (i j k : ι) : q.reducedShapeRing i j :=
  ⟨q.reducedX i j k,
    Algebra.subset_adjoin (Or.inl (Or.inl (Set.mem_range_self k)))⟩

def shapeY (i j k : ι) : q.reducedShapeRing i j :=
  ⟨q.reducedY i j k,
    Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_range_self k)))⟩

def shapeReciprocal (i j : ι) (e : ι × ι) : q.reducedShapeRing i j :=
  ⟨q.phaseCoordinate (.inr e), Algebra.subset_adjoin (Or.inr (Set.mem_range_self e))⟩

def evalReducedShapeRing (i j : ι) (t : ℝ) (ht : t ∈ times) :
    (q.reducedShapeRing i j) →ₐ[ℂ] ℂ :=
  (q.evalPhaseCoordinateRing t ht).comp (q.reducedShapeRing i j).val

variable [q.phaseIdeal.IsPrime]

private def reducedShapeToPhaseField (i j : ι) : q.reducedShapeRing i j →ₐ[ℂ] q.PhaseField :=
  (IsScalarTower.toAlgHom ℂ q.PhaseCoordinateRing q.PhaseField).comp (q.reducedShapeRing i j).val

omit [q.phaseIdeal.IsPrime] in
private theorem reducedShapeToPhaseField_injective (i j : ι) :
    Function.Injective (q.reducedShapeToPhaseField i j) :=
  (IsFractionRing.injective q.PhaseCoordinateRing q.PhaseField).comp Subtype.val_injective

set_option synthInstance.maxHeartbeats 150000 in
/-- The fraction field of the reduced shape ring embeds in the full
    phase field. -/
def reducedShapeFieldToPhaseField (i j : ι) : q.ReducedShapeField i j →ₐ[ℂ] q.PhaseField :=
  IsFractionRing.liftAlgHom (q.reducedShapeToPhaseField_injective i j)

theorem reducedShapeFieldToPhaseField_algebraMap (i j : ι) (a : q.reducedShapeRing i j) :
    q.reducedShapeFieldToPhaseField i j (algebraMap _ (q.ReducedShapeField i j) a) =
      algebraMap q.PhaseCoordinateRing q.PhaseField a.val :=
  IsFractionRing.lift_algebraMap (K := q.ReducedShapeField i j)
    (q.reducedShapeToPhaseField_injective i j) a

end
end SaariVerification.NewtonianTrajectory
