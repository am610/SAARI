import SaariVerification.VelocityProjection

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]

/-- The first inertia condition in the bilinear Cartesian variables. -/
def radialVelocityForm (x y : ι → R) : MvPolynomial (VelocityIndex ι) R :=
  ∑ i, (C (x i) * X (0, i) + C (y i) * X (1, i))

omit [Algebra ℂ R] in
theorem radialVelocityForm_isHomogeneous (x y : ι → R) :
    (radialVelocityForm x y).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact ((isHomogeneous_X R (0, i)).C_mul (x i)).add ((isHomogeneous_X R (1, i)).C_mul (y i))

omit [Algebra ℂ R] in
theorem eval₂_radialVelocityForm {S : Type*} [CommRing S]
    (g : R →+* S) (v : VelocityIndex ι → S) (x y : ι → R) :
    eval₂ g v (radialVelocityForm x y) =
      ∑ i, (g (x i) * v (0, i) + g (y i) * v (1, i)) := by
  simp only [radialVelocityForm, eval₂_sum, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]

/-- The projective tests replace the affine kinetic constraint by the
radial velocity equation. The kinetic form is already substituted for
the force multiplier in each potential jet. -/
def projectiveShapeVelocityTest (x y : ι → R) (w : ι × ι → R) (uInv : R) (twoPotential : ℂ)
    {N : ℕ} (j : VelocityTestIndex N) : MvPolynomial (VelocityIndex ι) R :=
  match j with
  | none => radialVelocityForm x y
  | some k => shapeVelocityTest x y w uInv twoPotential (some k)

def projectiveVelocityTestDegree {N : ℕ} : VelocityTestIndex N → ℕ
  | none => 1
  | some k => velocityTestDegree (some k)

theorem projectiveShapeVelocityTest_isHomogeneous
    (x y : ι → R) (w : ι × ι → R) (uInv : R) (twoPotential : ℂ)
    {N : ℕ} (j : VelocityTestIndex N) :
    (projectiveShapeVelocityTest x y w uInv twoPotential j).IsHomogeneous
      (projectiveVelocityTestDegree j) := by
  cases j with
  | none => exact radialVelocityForm_isHomogeneous x y
  | some k => exact shapeVelocityTest_isHomogeneous x y w uInv twoPotential (some k)

end

end SaariVerification.NewtonianTrajectory
