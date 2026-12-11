import SaariVerification.OrbitBoundaryDivisor
import SaariVerification.ReducedFiniteBoundary
import SaariVerification.ReducedFrameTransition

/-!
The frame change fixes the signed-distance subfield. At a finite
boundary one can use the frame of any edge whose signed length is a
unit in the local ring.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]

set_option maxHeartbeats 1700000 in
theorem signedDistance_eq_inverse_reducedReciprocal {i j : ι}
    [(q.reducedPhaseIdeal i j).IsPrime] (hij : i ≠ j) {a b : ι} (hab : a ≠ b) :
    q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b))) =
    (q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)))⁻¹ := by
  let L := q.ReducedPhaseFunctionField i j
  let F := q.ReducedShapeField i j
  let R := q.reducedShapeRing i j
  let f := q.reducedShapeFieldToReducedPhaseFunctionField hij
  let g := f.comp (IsScalarTower.toAlgHom ℂ R F)
  have hW : g (q.shapeReciprocal i j (a, b)) =
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) := by
    apply (q.reducedPhaseFunctionFieldToPhaseField hij).injective
    change q.reducedPhaseFunctionFieldToPhaseField hij
      (f (algebraMap R F (q.shapeReciprocal i j (a, b)))) =
        q.reducedPhaseFunctionFieldToPhaseField hij
          (algebraMap _ L (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j)
            (MvPolynomial.X (.inr (a, b)))))
    rw [q.reducedShapeFieldToReducedPhaseFunctionField_apply, q.reducedShapeFieldToPhaseField_algebraMap,
      q.reducedPhaseFunctionFieldToPhaseField_algebraMap, q.reducedPhaseRingToPhaseRing_X]
    rfl
  have hSigned : q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b))) =
      g (q.shapeSignedDistance i j (a, b)) := by
    change f (q.signedDistanceFieldToReducedShapeField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b)))) = _
    rw [q.signedDistanceFieldToReducedShapeField_algebraMap, q.signedDistancesToReducedShape_X]
    rfl
  have hProd := congrArg g (q.shapeReciprocal_inverse hij a b hab)
  rw [map_mul, hW, map_one] at hProd
  rw [hSigned]
  exact eq_inv_of_mul_eq_one_left hProd

theorem reducedReciprocal_comm {i j : ι}
    [(q.reducedPhaseIdeal i j).IsPrime] (hij : i ≠ j) {a b : ι} (hab : a ≠ b) :
    q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) =
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (b, a)) := by
  apply inv_injective
  rw [← q.signedDistance_eq_inverse_reducedReciprocal hij hab,
    ← q.signedDistance_eq_inverse_reducedReciprocal hij hab.symm, q.signedCoordinate_comm]

set_option maxHeartbeats 2200000 in
/-- The isomorphism of reduced function fields fixes the embedded
    signed-distance field. -/
theorem reducedPhaseFrameEquiv_signedDistances {i j k l : ι}
    [(q.reducedPhaseIdeal i j).IsPrime] [(q.reducedPhaseIdeal k l).IsPrime]
    (hij : i ≠ j) (hkl : k ≠ l) (x : q.SignedDistanceField) :
    q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl x) =
    q.signedDistanceFieldToReducedPhaseFunctionField hij x := by
  classical
  let S := q.SignedDistanceCoordinateRing
  let E := q.SignedDistanceField
  let f := (q.reducedPhaseFunctionFieldFrameEquiv hij hkl).toAlgHom.comp
    (q.signedDistanceFieldToReducedPhaseFunctionField hkl)
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
  change f x = g x
  suffices h : f.toRingHom = g.toRingHom from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A := S)
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal a
  let m := (IsScalarTower.toAlgHom ℂ S E).comp (Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal)
  change (f.comp m) p = (g.comp m) p
  apply DFunLike.congr_fun
  apply MvPolynomial.algHom_ext
  rintro ⟨a, b⟩
  change f (algebraMap S E (q.signedCoordinate (a, b))) =
    g (algebraMap S E (q.signedCoordinate (a, b)))
  by_cases hab : a = b
  · subst b
    simp only [q.signedCoordinate_self, map_zero]
  · change q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl
        (algebraMap S E (q.signedCoordinate (a, b)))) =
      q.signedDistanceFieldToReducedPhaseFunctionField hij
        (algebraMap S E (q.signedCoordinate (a, b)))
    rw [q.signedDistance_eq_inverse_reducedReciprocal hkl hab,
      q.signedDistance_eq_inverse_reducedReciprocal hij hab, map_inv₀]
    change (q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (algebraMap _ _ (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal k l)
        (MvPolynomial.X (.inr (a, b))))))⁻¹ = _
    rw [q.reducedPhaseFunctionFieldFrameEquiv_algebraMap,
      q.reducedPhaseChangeFrame_reciprocal]
    rfl

set_option maxHeartbeats 2800000 in
/-- Regular signed distances and any unit reference length imply a
    nonnegative scaling exponent in the original frame. -/
theorem reduced_finite_boundary_scale_nonneg_of_unit_reference [Nontrivial ι]
    {i j k l : ι} [(q.reducedPhaseIdeal i j).IsPrime] [(q.reducedPhaseIdeal k l).IsPrime]
    (hij : i ≠ j) (hkl : k ≠ l) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A F : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (hDistances : let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
      let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      ∀ e, b (m (q.signedCoordinate e)) ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range)
    (hReference : let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
      let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      (b (m (q.signedCoordinate (k, l))))⁻¹ ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range)
    (r : A →+* F) (z : A) (hz₀ : z ≠ 0) (hz : r z = 0) (n : ℤ)
    (hRegular : let f := algebraMap A (q.ReducedPhaseFunctionField i j)
      ∀ a, (f z) ^ n * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f a) ∈ f.range) :
    0 ≤ n := by
  let L := q.ReducedPhaseFunctionField i j
  let L' := q.ReducedPhaseFunctionField k l
  let e := q.reducedPhaseFunctionFieldFrameEquiv hij hkl
  let f := algebraMap A L
  let f' := e.symm.toRingHom.comp f
  have hf (a : A) : e (f' a) = f a := e.apply_symm_apply (f a)
  letI : Algebra A L' := f'.toAlgebra
  letI : IsScalarTower ℂ A L' := IsScalarTower.of_algebraMap_eq (fun c => by
    apply e.injective
    change e (algebraMap ℂ L' c) = e (f' (algebraMap ℂ A c))
    rw [e.commutes, hf, ← IsScalarTower.algebraMap_apply ℂ A L])
  letI : FaithfulSMul A L' := (faithfulSMul_iff_algebraMap_injective A L').mpr
    (e.symm.injective.comp (IsFractionRing.injective A L))
  letI : IsFractionRing A L' := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a, b, _, hx⟩ := IsFractionRing.div_surjective (A := A) (e x)
    refine ⟨a, b, e.injective ?_⟩
    change e x = e (f' a / f' b)
    rw [map_div₀, hf, hf]
    exact hx.symm
  let S := q.SignedDistanceCoordinateRing
  let E := q.SignedDistanceField
  let m := algebraMap S E
  let b' := q.signedDistanceFieldToReducedPhaseFunctionField hkl
  have hPull {x : L'} (hx : e x ∈ f.range) : x ∈ f'.range := by
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, e.injective ((hf a).trans ha)⟩
  have hDistances' (a : ι × ι) : b' (m (q.signedCoordinate a)) ∈ f'.range := by
    apply hPull
    change q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl (m (q.signedCoordinate a))) ∈ _
    rw [q.reducedPhaseFrameEquiv_signedDistances hij hkl]
    exact hDistances a
  have hReference' : (b' (m (q.signedCoordinate (k, l))))⁻¹ ∈ f'.range := by
    apply hPull
    rw [map_inv₀]
    change (q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl (m (q.signedCoordinate (k, l)))))⁻¹ ∈ _
    rw [q.reducedPhaseFrameEquiv_signedDistances hij hkl]
    exact hReference
  have hRegular' (a : A) :
      (f' z) ^ n * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl (f' a) ∈ f'.range := by
    apply hPull
    simp only [map_mul, map_zpow₀, hf]
    change (f z) ^ n * q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl (f' a)) ∈ f.range
    rw [← q.reducedPhaseFieldDerivation_changeFrame ho hc ⟨t₀, ht₀⟩ hij hkl, hf]
    exact hRegular a
  exact q.reduced_finite_signed_boundary_scale_nonneg hkl ho hc hcenter ht₀ hI hn
    hDistances' hReference' r z hz₀ hz n hRegular'

end

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]

set_option maxHeartbeats 2600000 in
/-- At a finite boundary of a nonrigid four-body orbit, the physical
    derivation can be made regular only by a nonnegative scaling power. -/
theorem reduced_fourBody_finite_boundary_scale_nonneg {i j : Fin 4}
    [(q.reducedPhaseIdeal i j).IsPrime] (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A F : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra ℂ A] [Algebra A (q.ReducedPhaseFunctionField i j)]
    [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (hDistances : let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
      ∀ e, b (q.signedLength e) ∈ (algebraMap A (q.ReducedPhaseFunctionField i j)).range)
    (res : A →+* F) (z : A) (hz₀ : z ≠ 0) (hz : res z = 0) (n : ℤ)
    (hRegular : let f := algebraMap A (q.ReducedPhaseFunctionField i j)
      ∀ a, (f z) ^ n * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f a) ∈ f.range) :
    0 ≤ n := by
  let L := q.ReducedPhaseFunctionField i j
  let f : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
  obtain ⟨edge, u, hu⟩ := q.finite_boundary_exists_unit_signedLength b f
    (IsFractionRing.injective A L) hcenter ht₀ hI hDistances
  let k := (fourPairs edge).1
  let l := (fourPairs edge).2
  have hkl : k ≠ l := (show ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 by decide) edge
  letI : (q.reducedPhaseIdeal k l).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ hkl
  let m := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
  have hPair (p : Fin 4 × Fin 4) : b (m (q.signedCoordinate p)) ∈ f.toRingHom.range := by
    rcases p with ⟨a, c⟩
    rcases fourPairs_exhaustive a c with he | ⟨e, he | he⟩
    · subst c
      simp only [q.signedCoordinate_self, map_zero]
      exact f.toRingHom.range.zero_mem
    · rw [← he]
      exact hDistances e
    · rw [q.signedCoordinate_comm, ← he]
      exact hDistances e
  have hRef : (b (m (q.signedCoordinate (k, l))))⁻¹ ∈ f.toRingHom.range := by
    change (b (q.signedLength edge))⁻¹ ∈ f.toRingHom.range
    rw [← hu]
    refine ⟨↑(u⁻¹ : Aˣ), (eq_inv_of_mul_eq_one_right ?_)⟩
    change f (u : A) * f (↑(u⁻¹ : Aˣ) : A) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  exact q.reduced_finite_boundary_scale_nonneg_of_unit_reference hij hkl ho hc hcenter ht₀
    hI hn hPair hRef res z hz₀ hz n hRegular

end

end SaariVerification.NewtonianTrajectory
