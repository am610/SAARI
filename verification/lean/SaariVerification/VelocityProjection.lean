import SaariVerification.FiniteVelocityAlgebra
import SaariVerification.VelocityTests

/-!
The homogeneous finite jet system at a real shape can be specialized
from a complex shape coordinate ring. The lifted coefficient matrix
gives integrality of the velocity coordinates over the shape field
on the physical kinetic level.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Substitute the shape coordinates and dependent force multiplier into
    a polynomial in the extended Newtonian phase coordinates. -/
def shapeVelocitySubstitution (x y : ι → R) (w : ι × ι → R) (uInv : R) :
    PhasePolynomial (ScaledPhaseIndex ι) →ₐ[ℂ] MvPolynomial (VelocityIndex ι) R :=
  MvPolynomial.aeval (fun e => match e with
    | none => C uInv * kineticFormOver R
    | some (.inl (k, i)) =>
      (![C (x i), C (y i), X (0, i), X (1, i)] : Fin 4 → MvPolynomial (VelocityIndex ι) R) k
    | some (.inr e) => C (w e))

/-- Homogeneous velocity tests with coefficients in a shape ring. -/
def shapeVelocityTest (x y : ι → R) (w : ι × ι → R) (uInv : R) (twoPotential : ℂ)
    {N : ℕ} (j : VelocityTestIndex N) : MvPolynomial (VelocityIndex ι) R :=
  match j with
  | none => kineticFormOver R
  | some (.inl k) => velocityCenterFormOver R k
  | some (.inr n) => homogeneousComponent n.val
    (shapeVelocitySubstitution x y w uInv
      (lieJet scaledPhaseVectorField (scaledPotentialObservable twoPotential) n.val))

theorem shapeVelocityTest_isHomogeneous (x y : ι → R) (w : ι × ι → R) (uInv : R)
    (twoPotential : ℂ) {N : ℕ} (j : VelocityTestIndex N) :
    (shapeVelocityTest x y w uInv twoPotential j).IsHomogeneous (velocityTestDegree j) := by
  cases j with
  | none =>
    apply IsHomogeneous.sum
    intro i _
    exact (isHomogeneous_X_pow (0, i) 2).add (isHomogeneous_X_pow (1, i) 2)
  | some j =>
    rcases j with k | n
    · apply IsHomogeneous.sum
      intro i _
      exact isHomogeneous_X R (k, i)
    · exact homogeneousComponent_isHomogeneous _ _

omit [Fintype ι] in
private theorem map_homogeneousComponent (ev : R →ₐ[ℂ] ℂ) (n : ℕ)
    (p : MvPolynomial (VelocityIndex ι) R) :
    map ev.toRingHom (homogeneousComponent n p) = homogeneousComponent n (map ev.toRingHom p) := by
  ext d
  rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
  by_cases h : d.degree = n <;> simp [h]

variable {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- Specializing the shape coefficients to a physical configuration
    gives exactly the homogeneous velocity tests at that configuration. -/
theorem map_shapeVelocityTest (ev : R →ₐ[ℂ] ℂ) (x y : ι → R)
    (w : ι × ι → R) (uInv : R) (twoPotential : ℂ) (t : ℝ)
    (hx : ∀ i, ev (x i) = q.x t i) (hy : ∀ i, ev (y i) = q.y t i)
    (hw : ∀ e, ev (w e) = q.phaseValue t (.inr e))
    (hu : ev uInv = (q.potential t : ℂ)⁻¹)
    (hU : twoPotential = ((2 * q.potential t : ℝ) : ℂ))
    {N : ℕ} (j : VelocityTestIndex N) :
    map ev.toRingHom (shapeVelocityTest x y w uInv twoPotential j) = q.finiteVelocityTest t j := by
  have hsub : (MvPolynomial.mapAlgHom ev).comp (shapeVelocitySubstitution x y w uInv) =
      q.velocityTestSubstitution t := by
    apply MvPolynomial.algHom_ext
    intro e
    cases e with
    | none =>
      simp [shapeVelocitySubstitution, velocityTestSubstitution, hu, kineticFormOver,
        MvPolynomial.mapAlgHom]
    | some e =>
      rcases e with ⟨k, i⟩ | ⟨i, j⟩
      · fin_cases k <;> simp [shapeVelocitySubstitution, velocityTestSubstitution,
          MvPolynomial.mapAlgHom, hx, hy]
      · simp [shapeVelocitySubstitution, velocityTestSubstitution, MvPolynomial.mapAlgHom, hw]
  cases j with
  | none => simp [shapeVelocityTest, finiteVelocityTest, kineticFormOver]
  | some j =>
    rcases j with k | n
    · simp [shapeVelocityTest, finiteVelocityTest, velocityCenterFormOver]
    · rw [shapeVelocityTest, map_homogeneousComponent, hU]
      have he := DFunLike.congr_fun hsub
        (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n.val)
      change map ev.toRingHom
        (shapeVelocitySubstitution x y w uInv
          (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ))
            n.val)) = q.potentialVelocityTest t n.val at he
      rw [he, homogeneousComponent_of_mem (q.potentialVelocityTest_isHomogeneous t n.val),
        if_pos rfl]
      rfl

private theorem velocity_integral_of_shape_specialization [DecidableEq ι] [Nontrivial ι]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {A : Type*} [CommRing A] [Algebra F A]
    (ev : R →ₐ[ℂ] ℂ) (x y : ι → R) (w : ι × ι → R) (uInv : R)
    (twoPotential : ℂ) (level : F) (v : VelocityIndex ι → A)
    {t : ℝ}
    (hx : ∀ i, ev (x i) = q.x t i) (hy : ∀ i, ev (y i) = q.y t i)
    (hw : ∀ e, ev (w e) = q.phaseValue t (.inr e))
    (hu : ev uInv = (q.potential t : ℂ)⁻¹)
    (hU : twoPotential = ((2 * q.potential t : ℝ) : ℂ))
    {N D : ℕ} (hD : 0 < D)
    (hspan : ∀ m : VelocityIndex ι →₀ ℕ, m.degree = D →
      monomial m (1 : ℂ) ∈ Ideal.span (Set.range (q.finiteVelocityTest t (N := N))))
    (hv : ∀ j : VelocityTestIndex N,
      aeval v (map (algebraMap R F) (shapeVelocityTest x y w uInv twoPotential j)) =
        if j = none then algebraMap F A level else 0)
    (i : VelocityIndex ι) : IsIntegral F (v i) := by
  let f (j : VelocityTestIndex N) := shapeVelocityTest x y w uInv twoPotential j
  have hmap (j : VelocityTestIndex N) :
      map ev.toRingHom (f j) = q.finiteVelocityTest t j :=
    q.map_shapeVelocityTest ev x y w uInv twoPotential t hx hy hw hu hU j
  have hn (m : VelocityIndex ι →₀ ℕ) (hm : m.degree = D) :
      monomial m (1 : F) ∈ Ideal.span (Set.range (fun j => map (algebraMap R F) (f j))) := by
    refine degree_monomials_mem_span_of_specialization ev D velocityTestDegree f
      (shapeVelocityTest_isHomogeneous x y w uInv twoPotential) ?_ m hm
    simpa only [hmap] using hspan
  exact isIntegral_of_homogeneous_span_and_slice (fun j => map (algebraMap R F) (f j))
    velocityTestDegree (fun j => ((shapeVelocityTest_isHomogeneous x y w uInv twoPotential j).map _))
    hD hn none (by change 0 < 2; decide) level v hv i

/-- Over the fraction field of a shape ring, velocity coordinates
    satisfying the jet equations and the physical kinetic level are
    integral if the shape has one real collision-free specialization. -/
theorem velocity_integral_over_shape_field [DecidableEq ι] [Nontrivial ι]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {A : Type*} [CommRing A] [Algebra F A]
    (ev : R →ₐ[ℂ] ℂ) (x y : ι → R) (w : ι × ι → R) (uInv : R)
    (twoPotential : ℂ) (level : F) (v : VelocityIndex ι → A)
    {t : ℝ} (ht : t ∈ times)
    (hx : ∀ i, ev (x i) = q.x t i) (hy : ∀ i, ev (y i) = q.y t i)
    (hw : ∀ e, ev (w e) = q.phaseValue t (.inr e))
    (hu : ev uInv = (q.potential t : ℂ)⁻¹)
    (hU : twoPotential = ((2 * q.potential t : ℝ) : ℂ))
    (hv : ∀ (N : ℕ) (j : VelocityTestIndex N),
      aeval v (map (algebraMap R F) (shapeVelocityTest x y w uInv twoPotential j)) =
        if j = none then algebraMap F A level else 0)
    (i : VelocityIndex ι) : IsIntegral F (v i) := by
  obtain ⟨N, D, hD, hspan⟩ := q.exists_finite_velocity_test_degree ht
  exact q.velocity_integral_of_shape_specialization ev x y w uInv twoPotential level v
    hx hy hw hu hU hD hspan (hv N) i

/-- In a four-body shape chart, velocity integrality follows from
    the jet equations through inertia order 59 at the kinetic level. -/
theorem velocity_integral_over_shape_field_through_57 [DecidableEq ι] [Nontrivial ι]
    (hFour : Fintype.card ι = 4)
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {A : Type*} [CommRing A] [Algebra F A]
    (ev : R →ₐ[ℂ] ℂ) (x y : ι → R) (w : ι × ι → R) (uInv : R)
    (twoPotential : ℂ) (level : F) (v : VelocityIndex ι → A)
    {t : ℝ} (ht : t ∈ times)
    (hx : ∀ i, ev (x i) = q.x t i) (hy : ∀ i, ev (y i) = q.y t i)
    (hw : ∀ e, ev (w e) = q.phaseValue t (.inr e))
    (hu : ev uInv = (q.potential t : ℂ)⁻¹)
    (hU : twoPotential = ((2 * q.potential t : ℝ) : ℂ))
    (hv : ∀ j : VelocityTestIndex 57,
      aeval v (map (algebraMap R F) (shapeVelocityTest x y w uInv twoPotential j)) =
        if j = none then algebraMap F A level else 0)
    (i : VelocityIndex ι) : IsIntegral F (v i) := by
  obtain ⟨D, hD, hspan⟩ := q.exists_velocity_test_degree_through_57 hFour ht
  exact q.velocity_integral_of_shape_specialization ev x y w uInv twoPotential level v
    hx hy hw hu hU hD hspan hv i

end
end SaariVerification.NewtonianTrajectory
