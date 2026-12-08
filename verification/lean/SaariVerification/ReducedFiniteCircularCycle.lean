import SaariVerification.FiniteCircularCycle
import SaariVerification.ReducedPositionRegularity
import SaariVerification.DistanceField

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 5400000 in
/-- An exact four-cycle of zero lengths on a finite reduced Newtonian
chart contradicts positive inertia. The diagonals are units. -/
theorem reducedField_finite_signed_cycle_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)] :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let ρ := IsLocalRing.residue A
    ∀ r : Fin 6 → A, (∀ a, f (r a) = s (q.signedLength a)) →
      (s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
      ρ (r 0) = 0 → ρ (r 1) = 0 → ρ (r 4) = 0 → ρ (r 5) = 0 →
      IsUnit (r 2) → IsUnit (r 3) → False := by
  intro L f s ρ r hr hRef h01 h02 h13 h23 h03 h12
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let g := IsScalarTower.toAlgHom ℂ A L
  have hg : Function.Injective g := IsFractionRing.injective A L
  have hLength (a : Fin 6) : g (r a) = s (q.signedLength a) := hr a
  have hDistances (p : Fin 4 × Fin 4) :
      s (algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField (q.signedCoordinate p)) ∈ f.range := by
    rcases p with ⟨a, d⟩
    rcases fourPairs_exhaustive a d with he | ⟨edge, he | he⟩
    · subst d
      simp only [q.signedCoordinate_self, map_zero]
      exact f.range.zero_mem
    · rw [← he]
      exact ⟨r edge, hr edge⟩
    · rw [q.signedCoordinate_comm, ← he]
      exact ⟨r edge, hr edge⟩
  have h := q.reduced_positions_regular_of_signedDistances hij hcenter hI A hDistances hRef
  have hx (a : Fin 4) : ∃ x : A, g x = v (.inl (0, a)) := (h a).1
  have hy (a : Fin 4) : ∃ y : A, g y = v (.inl (1, a)) := (h a).2
  choose x hx using hx
  choose y hy using hy
  have hCenter := q.reducedField_centered hij hcenter
  have hCenterX : ∑ a, x a = 0 := hg (by simpa only [map_sum, hx, map_zero] using hCenter.1)
  have hCenterY : ∑ a, y a = 0 := hg (by simpa only [map_sum, hy, map_zero] using hCenter.2)
  let η := algebraMap ℂ A Complex.I
  have hη : η ^ 2 = -1 := by
    change (algebraMap ℂ A Complex.I) ^ 2 = -1
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  let P (a : Fin 4) := x a + η * y a
  let Q (a : Fin 4) := x a - η * y a
  have hP : ∑ a, P a = 0 := by
    simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, hCenterX, hCenterY, mul_zero, add_zero]
  have hQ : ∑ a, Q a = 0 := by
    simp only [Q, Finset.sum_sub_distrib, ← Finset.mul_sum, hCenterX, hCenterY, mul_zero, sub_zero]
  have hProduct (u w : A) : (u + η * w) * (u - η * w) = u ^ 2 + w ^ 2 := by
    linear_combination -(w ^ 2) * hη
  have hCartInertia : (∑ a, (x a ^ 2 + y a ^ 2)) = algebraMap ℂ A (q.moment t₀ : ℂ) := by
    apply hg
    simpa only [map_sum, map_add, map_pow, hx, hy, g.commutes] using
      (q.reducedField_invariants hij ho hc ht₀ hI).1
  have hInertia : (∑ a, P a * Q a) = algebraMap ℂ A (q.moment t₀ : ℂ) := by
    simpa only [P, Q, hProduct] using hCartInertia
  have hDistance (a : Fin 6) : (P (fourPairs a).1 - P (fourPairs a).2) *
      (Q (fourPairs a).1 - Q (fourPairs a).2) = r a ^ 2 := by
    let b := (fourPairs a).1
    let d := (fourPairs a).2
    have hp : P b - P d = (x b - x d) + η * (y b - y d) := by dsimp [P]; ring
    have hq : Q b - Q d = (x b - x d) - η * (y b - y d) := by dsimp [Q]; ring
    change (P b - P d) * (Q b - Q d) = _
    rw [hp, hq, hProduct]
    apply hg
    simp only [map_add, map_sub, map_pow, hx, hy, hLength]
    exact q.reducedField_signedDistance_sq hij b d
  have hResidue (a : Fin 6) : ρ ((P (fourPairs a).1 - P (fourPairs a).2) *
      (Q (fourPairs a).1 - Q (fourPairs a).2)) = (ρ (r a)) ^ 2 := by rw [hDistance, map_pow]
  refine finite_circular_cycle_false P Q hP hQ (q.moment t₀ : ℂ)
    (Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne') hInertia ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hResidue 0).trans (by rw [h01]; norm_num)
  · exact (hResidue 1).trans (by rw [h02]; norm_num)
  · exact (hResidue 4).trans (by rw [h13]; norm_num)
  · exact (hResidue 5).trans (by rw [h23]; norm_num)
  · change ρ ((P (fourPairs 2).1 - P (fourPairs 2).2) * (Q (fourPairs 2).1 - Q (fourPairs 2).2)) ≠ 0
    rw [hResidue 2]
    exact pow_ne_zero 2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h03)
  · change ρ ((P (fourPairs 3).1 - P (fourPairs 3).2) * (Q (fourPairs 3).1 - Q (fourPairs 3).2)) ≠ 0
    rw [hResidue 3]
    exact pow_ne_zero 2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h12)

end

end SaariVerification.NewtonianTrajectory
