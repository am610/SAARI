import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.ReducedAdjacentFinite
import SaariVerification.ReducedFiniteTransverseLaurent

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open Polynomial
open scoped LaurentSeries PowerSeries BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 255000 in
set_option maxRecDepth 3800 in
set_option maxHeartbeats 9000000 in
/-- A finite transverse valuation in a frame with unit reference
length gives an exact inertial solution with the original edge residues. -/
theorem reducedField_finite_transverse_signed_chart (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ) (r : Fin 6 → A) :
    let F := q.ReducedPhaseFunctionField i j
    let f := algebraMap A F
    let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    (∀ e, f (r e) = b (q.signedLength e)) →
    (b (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
    (∀ a, f z ^ m * D (f a) ∈ f.range) →
    f z ^ m * D (f z) = f (u : A) →
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let K := IsLocalRing.ResidueField B
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let N := m.toNat + 1
    let ρ := PowerSeries.constantCoeff K
    ∃ (c : K⟦X⟧ˣ)
      (S : FiniteLaurentNewtonianSystem ℂ K
        (scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)) (0 : Derivation ℂ K K))
        (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)),
      ∀ e, ρ (S.edge e) = localPolynomialResidueAlgHom (k := ℂ) (IsLocalRing.residue A (r e)) := by
  intro F f b D hr hRef hReg hTrans B K t N ρ
  obtain ⟨hm, hPos⟩ :=
    q.reducedField_finite_signed_local_inputs hij ho hc ht₀ hcenter hI hn z hz m r hr hRef hReg
  let n := m.toNat
  have hn' : (n : ℤ) = m := Int.toNat_of_nonneg hm
  have hReg' (a : A) : f z ^ n * D (f a) ∈ f.range := by
    simpa only [← hn', zpow_natCast] using hReg a
  have hTrans' : f z ^ n * D (f z) = f (u : A) := by
    simpa only [← hn', zpow_natCast] using hTrans
  let value (p : Fin 4 × Fin 4) := b (algebraMap _ q.SignedDistanceField (q.signedCoordinate p))
  have hMatrix (a d : Fin 4) : ∃ w : A, f w = value (a, d) := by
    rcases fourPairs_exhaustive a d with h | ⟨e, h | h⟩
    · subst d
      refine ⟨0, ?_⟩
      simp only [value, q.signedCoordinate_self, map_zero]
    · rw [← h]
      exact ⟨r e, hr e⟩
    · refine ⟨r e, ?_⟩
      rw [show value (a, d) = value (d, a) from congrArg (fun c => b (algebraMap _ _ c))
        (q.signedCoordinate_comm a d), ← h]
      exact hr e
  choose w hw using hMatrix
  have hwEdge (e : Fin 6) : w (fourPairs e).1 (fourPairs e).2 = r e := by
    apply IsFractionRing.injective A F
    exact (hw (fourPairs e).1 (fourPairs e).2).trans (hr e).symm
  obtain ⟨c, x, y, R, hResidue, hSym, hNe, hSq, hFX, hFY, hX, hY, hM, hJ, hK, hU⟩ :=
    q.reducedField_finite_transverse_inertial_laurent hij ho hc ht₀ hcenter hI Complex.I Complex.I_sq
      hz n u w hw hPos hReg' hTrans'
  refine ⟨c, ⟨x, y, R, hSym, hNe, hSq, ?_, ?_, hX, hY, hM, ?_, ?_, hU⟩, ?_⟩
  · simpa only [N, n, Nat.cast_add, Nat.cast_one] using hFX
  · simpa only [N, n, Nat.cast_add, Nat.cast_one] using hFY
  · simpa only [N, n, Nat.cast_add, Nat.cast_one] using hJ
  · simpa only [N, n, Nat.cast_add, Nat.cast_one] using hK
  · intro e
    change ρ (R (fourPairs e).1 (fourPairs e).2) = _
    rw [hResidue, hwEdge]

end

end SaariVerification.NewtonianTrajectory
