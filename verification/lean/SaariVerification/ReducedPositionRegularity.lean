import SaariVerification.ReducedConservation
import SaariVerification.ReducedPhaseFinite
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
At a finite signed-distance boundary, an edge which is a unit supplies
a reference frame with regular positions. The longitudinal formula is
rational in the signed lengths, and the transverse coordinate is
integral over the local ring.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime] {i j : ι}
  [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 1700000 in
omit [q.signedDistanceIdeal.IsPrime] in
private theorem reducedCoordinates_from_shapeField (hij : i ≠ j) (a : ι) :
    let s := q.reducedShapeFieldToReducedPhaseFunctionField hij
    let m := algebraMap (q.reducedShapeRing i j) (q.ReducedShapeField i j)
    s (m (q.shapeX i j a)) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) ∧
    s (m (q.shapeY i j a)) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) := by
  let g := q.reducedPhaseFunctionFieldToPhaseField hij
  constructor
  · apply g.injective
    change q.reducedPhaseFunctionFieldToPhaseField hij (q.reducedShapeFieldToReducedPhaseFunctionField hij
      (algebraMap _ _ (q.shapeX i j a))) = q.reducedPhaseFunctionFieldToPhaseField hij
        (q.reducedPhasePolynomialValue (MvPolynomial.X (.inl (0, a))))
    rw [q.reducedShapeFieldToReducedPhaseFunctionField_apply, q.reducedShapeFieldToPhaseField_algebraMap,
      reducedPhasePolynomialValue, q.reducedPhaseFunctionFieldToPhaseField_algebraMap,
      q.reducedPhaseRingToPhaseRing_X]
    rfl
  · apply g.injective
    change q.reducedPhaseFunctionFieldToPhaseField hij (q.reducedShapeFieldToReducedPhaseFunctionField hij
      (algebraMap _ _ (q.shapeY i j a))) = q.reducedPhaseFunctionFieldToPhaseField hij
        (q.reducedPhasePolynomialValue (MvPolynomial.X (.inl (1, a))))
    rw [q.reducedShapeFieldToReducedPhaseFunctionField_apply, q.reducedShapeFieldToPhaseField_algebraMap,
      reducedPhasePolynomialValue, q.reducedPhaseFunctionFieldToPhaseField_algebraMap,
      q.reducedPhaseRingToPhaseRing_X]
    rfl

set_option maxHeartbeats 1750000 in
/-- The squared distance reconstructed in the moving frame equals the
    square of the corresponding signed length. -/
theorem reducedField_signedDistance_sq (hij : i ≠ j) (a b : ι) :
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let E := q.SignedDistanceField
    let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
    ((v (.inl (0, a)) - v (.inl (0, b))) ^ 2 + (v (.inl (1, a)) - v (.inl (1, b))) ^ 2) =
      (s (algebraMap _ E (q.signedCoordinate (a, b)))) ^ 2 := by
  let R := q.reducedShapeRing i j
  let F := q.ReducedShapeField i j
  let f := q.reducedShapeFieldToReducedPhaseFunctionField hij
  let g := f.comp (IsScalarTower.toAlgHom ℂ R F)
  let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  change ((v (.inl (0, a)) - v (.inl (0, b))) ^ 2 +
    (v (.inl (1, a)) - v (.inl (1, b))) ^ 2) = (s (m (q.signedCoordinate (a, b)))) ^ 2
  obtain ⟨hxa, hya⟩ := q.reducedCoordinates_from_shapeField hij a
  obtain ⟨hxb, hyb⟩ := q.reducedCoordinates_from_shapeField hij b
  change g (q.shapeX i j a) = v (.inl (0, a)) at hxa
  change g (q.shapeX i j b) = v (.inl (0, b)) at hxb
  change g (q.shapeY i j a) = v (.inl (1, a)) at hya
  change g (q.shapeY i j b) = v (.inl (1, b)) at hyb
  have hSq : (s (m (q.signedCoordinate (a, b)))) ^ 2 = g (q.shapeSquaredDistance i j (a, b)) := by
    rw [← map_pow, ← map_pow]
    change f (q.signedDistanceFieldToReducedShapeField hij
      (m (q.signedCoordinate (a, b) ^ 2))) = _
    rw [q.signedDistanceFieldToReducedShapeField_algebraMap,
      q.squared_signedDistancesToReducedShape_X]
    rfl
  rw [hSq, ← hxa, ← hxb, ← hya, ← hyb, shapeSquaredDistance]
  simp only [map_add, map_sub, map_pow]

set_option maxHeartbeats 2300000 in
/-- The coordinates in the reference-edge frame are regular in a
    normal local ring containing the signed lengths and the reciprocal
    of the reference edge. -/
theorem reduced_positions_regular_of_signedDistances [Nontrivial ι] (hij : i ≠ j)
    (hcenter : q.IsCentered) {t₀ : ℝ} (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (hDistances : let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
      let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      ∀ e, b (m (q.signedCoordinate e)) ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range)
    (hReference : let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
      let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      (b (m (q.signedCoordinate (i, j))))⁻¹ ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range) :
    ∀ a, q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) ∈
        (algebraMap A (q.ReducedPhaseFunctionField i j)).range ∧
      q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) ∈
        (algebraMap A (q.ReducedPhaseFunctionField i j)).range := by
  let L := q.ReducedPhaseFunctionField i j
  let F := q.ReducedShapeField i j
  let R := q.reducedShapeRing i j
  let E := q.SignedDistanceField
  let S := q.SignedDistanceCoordinateRing
  let f := q.reducedShapeFieldToReducedPhaseFunctionField hij
  let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let m := algebraMap S E
  let g := f.comp (IsScalarTower.toAlgHom ℂ R F)
  let aMap := algebraMap A L
  let T := aMap.range
  have hConst (c : ℂ) : algebraMap ℂ L c ∈ T :=
    ⟨algebraMap ℂ A c, (IsScalarTower.algebraMap_apply ℂ A L c).symm⟩
  have hCast (c : ℂ) : g (algebraMap ℂ R c) = algebraMap ℂ L c := g.commutes c
  have hComp (p : S) : g (q.signedDistancesToReducedShape hij p) = b (m p) := by
    change f (algebraMap R F (q.signedDistancesToReducedShape hij p)) =
      f (q.signedDistanceFieldToReducedShapeField hij (algebraMap S E p))
    rw [q.signedDistanceFieldToReducedShapeField_algebraMap]
  have hS (p : S) : b (m p) ∈ T := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal p
    let a := b.comp ((IsScalarTower.toAlgHom ℂ S E).comp (Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal))
    change a p ∈ T
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, a.commutes]
      exact hConst c
    | add p q hp hq =>
      rw [map_add]
      exact T.add_mem hp hq
    | mul_X p e hp =>
      rw [map_mul]
      exact T.mul_mem hp (hDistances e)
  have hRef : g (q.shapeReciprocal i j (i, j)) ∈ T := by
    have h := congrArg g (q.shapeReciprocal_inverse hij i j hij)
    rw [map_mul, map_one, ← q.signedDistancesToReducedShape_X hij (i, j), hComp] at h
    rw [eq_inv_of_mul_eq_one_right h]
    exact hReference
  have hRegular (c : ℂ) (hc : c ≠ 0) {v : L} (hv : algebraMap ℂ L c * v ∈ T) : v ∈ T := by
    have hcz := (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hc
    have h := T.mul_mem (hConst c⁻¹) hv
    rwa [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hcz, one_mul] at h
  have hCard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  intro a
  have hX : g (q.shapeX i j a) ∈ T := by
    apply hRegular (2 * Fintype.card ι) (mul_ne_zero (by norm_num) hCard)
    rw [← hCast, ← map_mul, q.shapeX_times_card_eq hij hcenter, map_mul, hComp]
    exact T.mul_mem (hS _) hRef
  have hNorm : (g (q.shapeX i j a)) ^ 2 + (g (q.shapeY i j a)) ^ 2 ∈ T := by
    apply hRegular (Fintype.card ι) hCard
    rw [← hCast, ← map_pow, ← map_pow, ← map_add, ← map_mul,
      q.shapeNorm_times_card_eq hij hcenter hI, hComp]
    exact hS _
  have hY₂ : (g (q.shapeY i j a)) ^ 2 ∈ T := by
    simpa only [add_sub_cancel_left] using T.sub_mem hNorm (T.pow_mem hX 2)
  obtain ⟨c, hc⟩ := hY₂
  have hYint : IsIntegral A (g (q.shapeY i j a)) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    simpa only [← hc] using (isIntegral_algebraMap (A := L) (x := c))
  have hY := IsIntegrallyClosed.algebraMap_eq_of_integral hYint
  have h := q.reducedCoordinates_from_shapeField hij a
  exact ⟨h.1 ▸ hX, h.2 ▸ hY⟩

end
end SaariVerification.NewtonianTrajectory
