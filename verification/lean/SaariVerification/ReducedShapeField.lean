import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import SaariVerification.ReducedShapeDistances

/-!
The reference-edge shape field is algebraic over the signed-distance
field. Reciprocal distances and longitudinal coordinates are rational
in signed distances. The transverse coordinates satisfy monic
quadratic equations.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]

private def signedDistanceRingToShapeField {i j : ι} (hij : i ≠ j) :
    q.SignedDistanceCoordinateRing →ₐ[ℂ] q.ReducedShapeField i j :=
  (IsScalarTower.toAlgHom ℂ (q.reducedShapeRing i j) (q.ReducedShapeField i j)).comp
    (q.signedDistancesToReducedShape hij)

omit [q.signedDistanceIdeal.IsPrime] [q.phaseIdeal.IsPrime] in
private theorem signedDistanceRingToShapeField_injective {i j : ι} (hij : i ≠ j) :
    Function.Injective (q.signedDistanceRingToShapeField hij) :=
  (IsFractionRing.injective (q.reducedShapeRing i j) (q.ReducedShapeField i j)).comp
    (q.signedDistancesToReducedShape_injective hij)

/-- Embed the signed-distance field in the reduced shape field. -/
def signedDistanceFieldToReducedShapeField {i j : ι} (hij : i ≠ j) :
    q.SignedDistanceField →ₐ[ℂ] q.ReducedShapeField i j :=
  IsFractionRing.liftAlgHom (q.signedDistanceRingToShapeField_injective hij)

theorem signedDistanceFieldToReducedShapeField_algebraMap {i j : ι} (hij : i ≠ j)
    (a : q.SignedDistanceCoordinateRing) :
    q.signedDistanceFieldToReducedShapeField hij (algebraMap _ q.SignedDistanceField a) =
      algebraMap (q.reducedShapeRing i j) (q.ReducedShapeField i j)
        (q.signedDistancesToReducedShape hij a) :=
  IsFractionRing.lift_algebraMap (K := q.SignedDistanceField)
    (q.signedDistanceRingToShapeField_injective hij) a

set_option maxHeartbeats 1700000 in
/-- The reduced shape function field is an algebraic extension of the
    signed-distance function field. -/
theorem reducedShapeField_isIntegral [Nontrivial ι] (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ}
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    letI : Algebra q.SignedDistanceField (q.ReducedShapeField i j) :=
      (q.signedDistanceFieldToReducedShapeField hij).toRingHom.toAlgebra
    Algebra.IsIntegral q.SignedDistanceField (q.ReducedShapeField i j) := by
  let R := q.reducedShapeRing i j
  let F := q.ReducedShapeField i j
  let E := q.SignedDistanceField
  let f := q.signedDistanceFieldToReducedShapeField hij
  letI : Algebra E F := f.toRingHom.toAlgebra
  let m := algebraMap R F
  have hSigned (a : q.SignedDistanceCoordinateRing) :
      IsIntegral E (m (q.signedDistancesToReducedShape hij a)) := by
    rw [← q.signedDistanceFieldToReducedShapeField_algebraMap hij a]
    exact isIntegral_algebraMap
  have hScalar (c : ℂ) : IsIntegral E (algebraMap ℂ F c) := by
    rw [← f.commutes c]
    exact isIntegral_algebraMap
  have hRecover (c : ℂ) (hc : c ≠ 0) (z : F)
      (hz : IsIntegral E (algebraMap ℂ F c * z)) : IsIntegral E z := by
    have hn : algebraMap ℂ F c ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr hc
    simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using (hScalar c).inv.mul hz
  have hRec (e : ι × ι) : IsIntegral E (m (q.shapeReciprocal i j e)) := by
    rcases e with ⟨a, b⟩
    by_cases h : a = b
    · subst b
      rw [q.shapeReciprocal_diag, map_zero]
      exact isIntegral_zero
    · have he := congrArg m (q.shapeReciprocal_inverse hij a b h)
      rw [map_mul, map_one, ← q.signedDistancesToReducedShape_X hij (a, b)] at he
      rw [eq_inv_of_mul_eq_one_right he]
      exact (hSigned (q.signedCoordinate (a, b))).inv
  have hCard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmc (c : ℂ) : m (algebraMap ℂ R c) = algebraMap ℂ F c :=
    (IsScalarTower.algebraMap_apply ℂ R F c).symm
  have hX (k : ι) : IsIntegral E (m (q.shapeX i j k)) := by
    apply hRecover (2 * Fintype.card ι) (mul_ne_zero (by norm_num) hCard)
    rw [← hmc, ← map_mul, q.shapeX_times_card_eq hij hcenter k, map_mul]
    exact (hSigned (q.distanceDotSum i j k)).mul (hRec (i, j))
  have hY (k : ι) : IsIntegral E (m (q.shapeY i j k)) := by
    have hNorm : IsIntegral E ((m (q.shapeX i j k)) ^ 2 + (m (q.shapeY i j k)) ^ 2) := by
      apply hRecover (Fintype.card ι) hCard
      rw [← hmc, ← map_pow, ← map_pow, ← map_add, ← map_mul,
        q.shapeNorm_times_card_eq hij hcenter hI k]
      exact hSigned (q.distanceNormSum t₀ k)
    apply IsIntegral.of_pow (n := 2) (by decide)
    simpa only [add_sub_cancel_left] using hNorm.sub ((hX k).pow 2)
  have hR (a : R) : IsIntegral E (m a) := by
    change IsIntegral E (m ⟨a.val, a.property⟩)
    apply Algebra.adjoin_induction (p := fun z hz => IsIntegral E (m ⟨z, hz⟩)) _ _ _ _ a.property
    · intro z hz
      rcases hz with (h | h) | h
      · obtain ⟨k, rfl⟩ := h
        exact hX k
      · obtain ⟨k, rfl⟩ := h
        exact hY k
      · obtain ⟨e, rfl⟩ := h
        exact hRec e
    · intro c
      change IsIntegral E (m (algebraMap ℂ R c))
      rw [hmc]
      exact hScalar c
    · intro x y hx hy hxi hyi
      change IsIntegral E (m ((⟨x, hx⟩ : R) + ⟨y, hy⟩))
      rw [map_add]
      exact hxi.add hyi
    · intro x y hx hy hxi hyi
      change IsIntegral E (m ((⟨x, hx⟩ : R) * ⟨y, hy⟩))
      rw [map_mul]
      exact hxi.mul hyi
  refine ⟨fun z => ?_⟩
  obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective (A := R) z
  rw [← h, div_eq_mul_inv]
  exact (hR a).mul (hR b).inv

end
end SaariVerification.NewtonianTrajectory
