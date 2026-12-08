import SaariVerification.ReducedCurveFiniteTripleChart
import SaariVerification.OrbitBoundaryDivisor

namespace SaariVerification.NewtonianTrajectory

open scoped LaurentSeries PowerSeries BigOperators

/-- The field of signed distances has transcendence degree one in
the dimension-one case. -/
theorem signedDistanceField_trdeg_toNat_eq_one (q : NewtonianTrajectory (Fin 4) times)
    [q.signedDistanceIdeal.IsPrime] (hDim : ringKrullDim q.DistanceCoordinateRing = 1) :
    ((Algebra.trdeg ℂ q.SignedDistanceField).toNat : WithBot ℕ∞) = 1 := by
  rw [← ringKrullDim_eq_trdeg_fractionField_of_affine_domain ℂ q.SignedDistanceCoordinateRing
    q.SignedDistanceField, q.distance_ring_krullDim_eq]
  exact hDim

set_option synthInstance.maxHeartbeats 265000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 13000000 in
/-- A nonrigid dimension-one orbit has an inertial finite Laurent chart
with three zero lengths, or all complementary partial potentials are
positive real constants. -/
theorem dimension_one_finite_triple_or_constant_complementaryPotentials
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
    {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (hDim : ringKrullDim q.DistanceCoordinateRing = 1) :
    (∃ (F : Type) (hField : Field F),
      letI : Field F := hField
      ∃ (_hChar : CharZero F) (hAlg : Algebra ℂ F),
      letI : Algebra ℂ F := hAlg
      letI : DecidableEq F := Classical.decEq _
      let t : F⸨X⸩ := HahnSeries.single 1 1
      ∃ (N : ℕ) (c : F⟦X⟧ˣ)
        (S : FiniteLaurentNewtonianSystem ℂ F
          (scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : F⟦X⟧) : F⸨X⸩)) (0 : Derivation ℂ F F))
          (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)),
        0 < N ∧ 3 ≤ (Finset.univ.filter (fun a => PowerSeries.constantCoeff F (S.edge a) = 0)).card) ∨
    ∃ C : Fin 3 → ℝ, (∀ j, 0 < C j) ∧
      ∀ j, q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C j : ℂ) := by
  classical
  by_cases h : ∀ j, q.complementaryPotential j ∈ (algebraMap ℂ q.SignedDistanceField).range
  · right
    choose C hC hValue using fun j => q.complementaryPotential_eq_positive_constant ht₀ j (h j)
    exact ⟨C, hC, hValue⟩
  · left
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact q.reducedField_curve_finite_triple_inertial_chart hij ho hc hcenter ht₀ hI hn
      (q.signedDistanceField_trdeg_toNat_eq_one hDim) j hj

end SaariVerification.NewtonianTrajectory
