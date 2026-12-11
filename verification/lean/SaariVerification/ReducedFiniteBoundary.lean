import SaariVerification.FiniteBoundaryKinetics
import SaariVerification.ReducedConservation
import SaariVerification.ReducedPositionRegularity

/-!
At a finite boundary in the edge frame, a negative exponent in the
pole-removed reduced derivation is impossible. It would make all
shape derivatives vanish in the residue field.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

set_option maxHeartbeats 1700000 in
/-- A regular finite shape and strict angular inequality force any
    scaling exponent which regularizes the derivation to be nonnegative. -/
theorem reduced_finite_boundary_scale_nonneg {i j : ι} (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A F : Type*} [CommRing A] [Field F] [Algebra ℂ A] [(q.reducedPhaseIdeal i j).IsPrime]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f) (r : A →+* F)
    (hX : ∀ a, q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) ∈ f.range)
    (hY : ∀ a, q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) ∈ f.range)
    (z : A) (hz₀ : f z ≠ 0) (hz : r z = 0) (n : ℤ)
    (hRegular : ∀ a, (f z) ^ n * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f a) ∈ f.range) :
    0 ≤ n := by
  by_contra! hneg
  let m := n.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hneg.ne
  have hn' : (m : ℤ) + n = 0 := by
    dsimp [m]
    have hnAbs := Int.natAbs_eq n
    omega
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hZero (a : A) : ∃ b : A, f b = D (f a) ∧ r b = 0 := by
    obtain ⟨b, hb⟩ := hRegular a
    change f b = (f z) ^ n * D (f a) at hb
    refine ⟨z ^ m * b, ?_, ?_⟩
    · rw [map_mul, map_pow, hb, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz₀, hn',
        zpow_zero, one_mul]
    · rw [map_mul, map_pow, hz, zero_pow hm.ne', zero_mul]
  choose x hx using hX
  choose y hy using hY
  change ∀ a, f (x a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) at hx
  change ∀ a, f (y a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) at hy
  choose dx hdx hdx₀ using fun a => hZero (x a)
  choose dy hdy hdy₀ using fun a => hZero (y a)
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let ω := q.reducedFieldAngularRate (i := i) (j := j)
  have hvx (a : ι) : f (dx a) - ω * f (y a) = v (.inl (2, a)) := by
    have hk := (q.reducedField_kinematics hij ho hc ⟨t₀, ht₀⟩ a).1
    change D (v (.inl (0, a))) = v (.inl (2, a)) + ω * v (.inl (1, a)) at hk
    rw [hdx a, hx a, hy a, hk, add_sub_cancel_right]
  have hvy (a : ι) : f (dy a) + ω * f (x a) = v (.inl (3, a)) := by
    have hk := (q.reducedField_kinematics hij ho hc ⟨t₀, ht₀⟩ a).2
    change D (v (.inl (1, a))) = v (.inl (3, a)) - ω * v (.inl (0, a)) at hk
    rw [hdy a, hy a, hx a, hk, sub_add_cancel]
  obtain ⟨hIn, hAng, hKin⟩ := q.reducedField_invariants hij ho hc ht₀ hI
  have hStrict : q.moment t₀ * q.potential t₀ ≠ q.angular t₀ ^ 2 := by
    intro h
    have hv := (q.nonrigid_invariant_range ho hc ht₀ hI hn).2
    rw [← h] at hv
    nlinarith only [hv]
  have hIn₀ : (q.moment t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne'
  have hStrictC : (q.moment t₀ : ℂ) * q.potential t₀ ≠ (q.angular t₀ : ℂ) ^ 2 := by
    exact_mod_cast hStrict
  refine finite_boundary_no_zero_shape_velocity f hf r x y dx dy ω
    (q.moment t₀ : ℂ) (q.angular t₀ : ℂ) (q.potential t₀ : ℂ)
    hIn₀ hStrictC ?_ ?_ ?_ hdx₀ hdy₀
  · simpa only [hx, hy] using hIn
  · refine Eq.trans (Finset.sum_congr rfl (fun a _ => ?_)) hAng
    rw [hvx a, hvy a, hx a, hy a]
  · simpa only [hvx, hvy] using hKin

set_option maxHeartbeats 1600000 in
/-- The nonnegative scaling conclusion applies when signed distances
    are regular and the chosen reference distance is a unit. -/
theorem reduced_finite_signed_boundary_scale_nonneg [q.phaseIdeal.IsPrime]
    [q.signedDistanceIdeal.IsPrime] {i j : ι} (hij : i ≠ j) [(q.reducedPhaseIdeal i j).IsPrime]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation)
    {A F : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (hDistances : let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
      let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      ∀ e, b (m (q.signedCoordinate e)) ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range)
    (hReference : let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
      let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      (b (m (q.signedCoordinate (i, j))))⁻¹ ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range)
    (r : A →+* F) (z : A) (hz₀ : z ≠ 0) (hz : r z = 0) (n : ℤ)
    (hRegular : let f := algebraMap A (q.ReducedPhaseFunctionField i j)
      ∀ a, (f z) ^ n * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f a) ∈ f.range) :
    0 ≤ n := by
  let L := q.ReducedPhaseFunctionField i j
  let f := IsScalarTower.toAlgHom ℂ A L
  have hInj : Function.Injective f := IsFractionRing.injective A L
  have h := q.reduced_positions_regular_of_signedDistances hij hcenter hI A hDistances hReference
  exact q.reduced_finite_boundary_scale_nonneg hij ho hc ht₀ hI hn f hInj r
    (fun a => (h a).1) (fun a => (h a).2) z ((map_ne_zero_iff f hInj).mpr hz₀) hz n hRegular

end
end SaariVerification.NewtonianTrajectory
