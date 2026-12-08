import SaariVerification.ReducedAdjacentFinite
import SaariVerification.ReducedAdjacentTransverse

/-!
The transverse adjacent exclusion with a unit reference length accepts
the integer scaling exponent supplied by the discrete valuation.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1900000 in
/-- The finite transverse adjacent pair is impossible when the signed
    lengths are regular and the reference length is a unit. -/
theorem reducedField_finite_signed_transverse_adjacent_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)] (z : A) (hz : Irreducible z) (m : ℤ) :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    ∀ (r : Fin 6 → A), (∀ a, f (r a) = b (q.signedLength a)) →
    (b (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
    (∀ a, f z ^ m * D (f a) ∈ f.range) → (∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) →
    r 0 ∈ IsLocalRing.maximalIdeal A → (∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) → False := by
  intro L f b D r hLength hRef hRegular hTransverse hZero hUnits
  let g : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  have hg : Function.Injective g := IsFractionRing.injective A L
  obtain ⟨hNonneg, hPositions⟩ :=
    q.reducedField_finite_signed_local_inputs hij ho hc ht₀ hcenter hI hn z hz m r hLength hRef hRegular
  let n := m.toNat
  have hnCast : (n : ℤ) = m := Int.toNat_of_nonneg hNonneg
  have hRegular' (a : A) : g z ^ n * D (g a) ∈ g.toRingHom.range := by
    change f z ^ n * D (f a) ∈ f.range
    simpa only [← hnCast, zpow_natCast] using hRegular a
  have hTransverse' : ∃ u : Aˣ, g z ^ n * D (g z) = g (u : A) := by
    change ∃ u : Aˣ, f z ^ n * D (f z) = f (u : A)
    simpa only [← hnCast, zpow_natCast] using hTransverse
  exact q.reducedField_finite_transverse_adjacent_false hij ho hc ht₀ hI g hg z hz n
    hPositions hRegular' hTransverse' r hLength hZero hUnits

end

end SaariVerification.NewtonianTrajectory
