import SaariVerification.ReducedPhase

/-!
Signed distances embed into the reference-edge shape ring. The
longitudinal coordinates are recovered from signed distances and
the transverse coordinates satisfy quadratic relations.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

theorem reducedShapeRing_ext {i j : ι} {a b : q.reducedShapeRing i j}
    (h : ∀ t (ht : t ∈ times), q.evalReducedShapeRing i j t ht a =
      q.evalReducedShapeRing i j t ht b) : a = b := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply q.phaseCoordinateRing_eq_zero_of_eval
  intro t ht
  rw [map_sub, sub_eq_zero]
  exact h t ht

def shapeSquaredDistance (i j : ι) (e : ι × ι) : q.reducedShapeRing i j :=
  (q.shapeX i j e.1 - q.shapeX i j e.2) ^ 2 + (q.shapeY i j e.1 - q.shapeY i j e.2) ^ 2

theorem eval_shapeSquaredDistance {i j : ι} (hij : i ≠ j) (t : ℝ) (ht : t ∈ times)
    (e : ι × ι) :
    q.evalReducedShapeRing i j t ht (q.shapeSquaredDistance i j e) =
      (q.signedDistanceProfile t e : ℂ) ^ 2 := by
  let r := q.rotatedAt ht hij
  let ev := q.evalReducedShapeRing i j t ht
  have hX (k : ι) : ev (q.shapeX i j k) = (r.x t k : ℂ) := q.eval_reducedX ht hij k
  have hY (k : ι) : ev (q.shapeY i j k) = (r.y t k : ℂ) := q.eval_reducedY ht hij k
  have hr : newtonDistance (r.x t) (r.y t) e.1 e.2 = q.signedDistanceProfile t e :=
    rotate_distance _ _ (q.frameAt_unit ht hij) _ _ _ _
  have he := (newtonDistance_sq (r.x t) (r.y t) e.1 e.2).symm.trans (congrArg (· ^ 2) hr)
  change ev (q.shapeSquaredDistance i j e) = _
  simp only [shapeSquaredDistance, map_add, map_sub, map_pow, hX, hY]
  simpa only [squaredDistance, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub]
    using congrArg (fun z : ℝ => (z : ℂ)) he

theorem eval_shapeReciprocal (i j : ι) (t : ℝ) (ht : t ∈ times) (e : ι × ι) :
    q.evalReducedShapeRing i j t ht (q.shapeReciprocal i j e) =
      (q.signedDistanceProfile t e : ℂ)⁻¹ := by
  change q.evalPhaseCoordinateRing t ht (q.phaseCoordinate (.inr e)) = _
  rcases e with ⟨a, b⟩
  simp [phaseValue, signedDistanceProfile]

def shapeSignedDistance (i j : ι) (e : ι × ι) : q.reducedShapeRing i j :=
  q.shapeSquaredDistance i j e * q.shapeReciprocal i j e

theorem eval_shapeSignedDistance {i j : ι} (hij : i ≠ j) (t : ℝ) (ht : t ∈ times)
    (e : ι × ι) :
    q.evalReducedShapeRing i j t ht (q.shapeSignedDistance i j e) =
      (q.signedDistanceProfile t e : ℂ) := by
  rw [shapeSignedDistance, map_mul, q.eval_shapeSquaredDistance hij t ht, q.eval_shapeReciprocal]
  by_cases h : (q.signedDistanceProfile t e : ℂ) = 0
  · simp [h]
  · rw [pow_two, mul_assoc, mul_inv_cancel₀ h, mul_one]

private def signedPolynomialToShape (i j : ι) :
    DistancePolynomial ι →ₐ[ℂ] q.reducedShapeRing i j :=
  MvPolynomial.aeval (q.shapeSignedDistance i j)

private theorem eval_signedPolynomialToShape {i j : ι} (hij : i ≠ j) (t : ℝ)
    (ht : t ∈ times) :
    (q.evalReducedShapeRing i j t ht).comp (q.signedPolynomialToShape i j) =
      q.signedDistanceEvaluation t := by
  apply MvPolynomial.algHom_ext
  intro e
  simp only [AlgHom.comp_apply, signedPolynomialToShape, signedDistanceEvaluation, MvPolynomial.aeval_X]
  exact q.eval_shapeSignedDistance hij t ht e

/-- The signed-distance coordinate ring embeds in the reduced shape ring. -/
def signedDistancesToReducedShape {i j : ι} (hij : i ≠ j) :
    q.SignedDistanceCoordinateRing →ₐ[ℂ] q.reducedShapeRing i j :=
  Ideal.Quotient.liftₐ q.signedDistanceIdeal (q.signedPolynomialToShape i j) (fun p hp => by
    apply q.reducedShapeRing_ext
    intro t ht
    change ((q.evalReducedShapeRing i j t ht).comp (q.signedPolynomialToShape i j)) p = _
    rw [q.eval_signedPolynomialToShape hij t ht, map_zero]
    exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hp ⟨t, ht⟩))

theorem eval_signedDistancesToReducedShape {i j : ι} (hij : i ≠ j) (t : ℝ) (ht : t ∈ times) :
    (q.evalReducedShapeRing i j t ht).comp (q.signedDistancesToReducedShape hij) =
      q.evalSignedCoordinateRing t ht := by
  ext a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal a
  exact DFunLike.congr_fun (q.eval_signedPolynomialToShape hij t ht) p

theorem signedDistancesToReducedShape_injective {i j : ι} (hij : i ≠ j) :
    Function.Injective (q.signedDistancesToReducedShape hij) := by
  intro a b h
  apply q.signedCoordinateRing_ext
  intro t ht
  have he := congrArg (q.evalReducedShapeRing i j t ht) h
  change ((q.evalReducedShapeRing i j t ht).comp (q.signedDistancesToReducedShape hij)) a =
    ((q.evalReducedShapeRing i j t ht).comp (q.signedDistancesToReducedShape hij)) b at he
  rw [q.eval_signedDistancesToReducedShape hij t ht] at he
  exact he

theorem signedDistancesToReducedShape_X {i j : ι} (hij : i ≠ j) (e : ι × ι) :
    q.signedDistancesToReducedShape hij (q.signedCoordinate e) = q.shapeSignedDistance i j e := by
  change q.signedPolynomialToShape i j (MvPolynomial.X e) = _
  rw [signedPolynomialToShape, MvPolynomial.aeval_X]

theorem squared_signedDistancesToReducedShape_X {i j : ι} (hij : i ≠ j) (e : ι × ι) :
    q.signedDistancesToReducedShape hij (q.signedCoordinate e ^ 2) = q.shapeSquaredDistance i j e := by
  rw [map_pow, q.signedDistancesToReducedShape_X hij e]
  apply q.reducedShapeRing_ext
  intro t ht
  rw [map_pow, q.eval_shapeSignedDistance hij, q.eval_shapeSquaredDistance hij]

theorem shapeReciprocal_inverse {i j : ι} (hij : i ≠ j) (a b : ι) (hab : a ≠ b) :
    q.shapeSignedDistance i j (a, b) * q.shapeReciprocal i j (a, b) = 1 := by
  apply q.reducedShapeRing_ext
  intro t ht
  rw [map_mul, q.eval_shapeSignedDistance hij, q.eval_shapeReciprocal, map_one]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
    (newtonDistance_pos _ _ _ _ (q.distinct t ht a b hab)).ne')

@[simp] theorem shapeReciprocal_diag (i j a : ι) : q.shapeReciprocal i j (a, a) = 0 := by
  apply q.reducedShapeRing_ext
  intro t ht
  simp [q.eval_shapeReciprocal, signedDistanceProfile]

theorem distance_dot_sum (x y : ι → ℝ) (hx : ∑ l, x l = 0) (hy : ∑ l, y l = 0)
    (i j k : ι) :
    (∑ l, (squaredDistance (x k, y k) (x j, y j) + squaredDistance (x l, y l) (x i, y i) -
      squaredDistance (x k, y k) (x i, y i) - squaredDistance (x l, y l) (x j, y j))) =
      2 * (Fintype.card ι : ℝ) * (x k * (x i - x j) + y k * (y i - y j)) := by
  have h (l : ι) :
      squaredDistance (x k, y k) (x j, y j) + squaredDistance (x l, y l) (x i, y i) -
        squaredDistance (x k, y k) (x i, y i) - squaredDistance (x l, y l) (x j, y j) =
      2 * ((x k - x l) * (x i - x j) + (y k - y l) * (y i - y j)) := by
    unfold squaredDistance
    dsimp only
    ring
  simp only [h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx, hy, sub_zero]
  ring

theorem distance_norm_sum (x y : ι → ℝ) (hx : ∑ l, x l = 0) (hy : ∑ l, y l = 0)
    (k : ι) :
    (∑ l, squaredDistance (x k, y k) (x l, y l)) - inertia x y =
      (Fintype.card ι : ℝ) * ((x k) ^ 2 + (y k) ^ 2) := by
  have h (l : ι) : squaredDistance (x k, y k) (x l, y l) =
      ((x k) ^ 2 + (y k) ^ 2) + ((x l) ^ 2 + (y l) ^ 2) -
        2 * (x k * x l + y k * y l) := by
    unfold squaredDistance
    dsimp only
    ring
  simp only [h, inertia, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hz : (∑ l, (x k * x l + y k * y l)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
    ring
  rw [hz, mul_zero, sub_zero, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

def distanceDotSum (i j k : ι) : q.SignedDistanceCoordinateRing :=
  ∑ l, (q.signedCoordinate (k, j) ^ 2 + q.signedCoordinate (l, i) ^ 2 -
    q.signedCoordinate (k, i) ^ 2 - q.signedCoordinate (l, j) ^ 2)

def distanceNormSum (t₀ : ℝ) (k : ι) : q.SignedDistanceCoordinateRing :=
  (∑ l, q.signedCoordinate (k, l) ^ 2) -
    algebraMap ℂ q.SignedDistanceCoordinateRing (q.moment t₀ : ℂ)

/-- The longitudinal coordinate is recovered from the signed lengths
    by a polarization identity and centering. -/
theorem shapeX_times_card_eq {i j : ι} (hij : i ≠ j) (hc : q.IsCentered) (k : ι) :
    algebraMap ℂ (q.reducedShapeRing i j) (2 * Fintype.card ι) * q.shapeX i j k =
      q.signedDistancesToReducedShape hij (q.distanceDotSum i j k) *
        q.shapeReciprocal i j (i, j) := by
  apply q.reducedShapeRing_ext
  intro t ht
  let ev := q.evalReducedShapeRing i j t ht
  let r := q.rotatedAt ht hij
  change ev (_ * q.shapeX i j k) = ev (_ * _)
  have hdot : ev (q.signedDistancesToReducedShape hij (q.distanceDotSum i j k)) =
      (((2 * Fintype.card ι : ℝ) *
        (q.x t k * (q.x t i - q.x t j) + q.y t k * (q.y t i - q.y t j)) : ℝ) : ℂ) := by
    change (ev.comp (q.signedDistancesToReducedShape hij)) (q.distanceDotSum i j k) = _
    rw [q.eval_signedDistancesToReducedShape hij t ht]
    rcases hc t ht with ⟨hx, hy⟩
    have h := distance_dot_sum (q.x t) (q.y t) hx hy i j k
    simp only [distanceDotSum, map_sum, map_add, map_sub, map_pow, eval_signedCoordinate,
      ← Complex.ofReal_pow, signedDistanceProfile_sq]
    simpa only [squaredDistanceProfile, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub]
      using congrArg (fun z : ℝ => (z : ℂ)) h
  have hX : ev (q.shapeX i j k) = (r.x t k : ℂ) := q.eval_reducedX ht hij k
  rw [map_mul ev (algebraMap ℂ (q.reducedShapeRing i j) (2 * Fintype.card ι)) (q.shapeX i j k),
    map_mul ev (q.signedDistancesToReducedShape hij (q.distanceDotSum i j k))
      (q.shapeReciprocal i j (i, j)),
    hdot, hX, q.eval_shapeReciprocal, ev.commutes]
  change (2 * (Fintype.card ι : ℂ)) * (r.x t k : ℂ) = _
  simp only [r, rotatedAt, rotate, frameCosAt, frameSinAt, signedDistanceProfile,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

/-- The square of the transverse coordinate is determined by the signed
    lengths and the longitudinal coordinate at fixed inertia. -/
theorem shapeNorm_times_card_eq {i j : ι} (hij : i ≠ j) (hc : q.IsCentered)
    {t₀ : ℝ} (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (k : ι) :
    algebraMap ℂ (q.reducedShapeRing i j) (Fintype.card ι) *
        (q.shapeX i j k ^ 2 + q.shapeY i j k ^ 2) =
      q.signedDistancesToReducedShape hij (q.distanceNormSum t₀ k) := by
  apply q.reducedShapeRing_ext
  intro t ht
  let ev := q.evalReducedShapeRing i j t ht
  let r := q.rotatedAt ht hij
  have hx : ev (q.shapeX i j k) = (r.x t k : ℂ) := q.eval_reducedX ht hij k
  have hy : ev (q.shapeY i j k) = (r.y t k : ℂ) := q.eval_reducedY ht hij k
  have hNorm : ev (q.signedDistancesToReducedShape hij (q.distanceNormSum t₀ k)) =
      (((Fintype.card ι : ℝ) * ((r.x t k) ^ 2 + (r.y t k) ^ 2) : ℝ) : ℂ) := by
    change (ev.comp (q.signedDistancesToReducedShape hij)) (q.distanceNormSum t₀ k) = _
    rw [q.eval_signedDistancesToReducedShape hij t ht]
    rcases q.rotatedAt_centered ht hij hc t ht with ⟨hxc, hyc⟩
    have h := distance_norm_sum (r.x t) (r.y t) hxc hyc k
    have hmoment : inertia (r.x t) (r.y t) = q.moment t₀ :=
      (q.rotatedAt_moment ht hij t).trans (hI t ht)
    rw [hmoment] at h
    have hr (l : ι) : squaredDistance (r.x t k, r.y t k) (r.x t l, r.y t l) =
        q.signedDistanceProfile t (k, l) ^ 2 := by
      rw [← newtonDistance_sq]
      congr 1
      exact rotate_distance _ _ (q.frameAt_unit ht hij) _ _ k l
    simp only [hr] at h
    have he := congrArg (fun z : ℝ => (z : ℂ)) h
    simpa only [distanceNormSum, map_sub, map_sum, map_pow, AlgHom.commutes, eval_signedCoordinate,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sum]
      using he
  change ev (_ * _) = ev _
  rw [hNorm, map_mul, map_add, map_pow, map_pow, hx, hy, ev.commutes]
  push_cast
  rfl

end
end SaariVerification.NewtonianTrajectory
