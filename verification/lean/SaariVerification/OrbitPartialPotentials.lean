import SaariVerification.ConstantPartialPotentials
import SaariVerification.OrbitDimension

/-!
A signed-distance closure of dimension at least two has a nonconstant
complementary partial potential. Positivity on the real trajectory
provides the nonzero parameter required by the quadric calculation.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 170000

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.signedDistanceIdeal.IsPrime]

private def firstEdge (j : Fin 3) : Fin 6 := ⟨j.val, by omega⟩

private def oppositeEdge (j : Fin 3) : Fin 6 := ⟨5 - j.val, by omega⟩

/-- The two labelled edges of a complementary pair. -/
def complementaryEdges (j : Fin 3) : Finset (Fin 6) := {firstEdge j, oppositeEdge j}

/-- The two reciprocal distances of one complementary pair. -/
def complementaryPotential (j : Fin 3) : q.SignedDistanceField :=
  (q.signedLength (firstEdge j))⁻¹ + (q.signedLength (oppositeEdge j))⁻¹

open scoped BigOperators in
theorem complementaryPotential_eq_sum (j : Fin 3) :
    q.complementaryPotential j = ∑ e ∈ complementaryEdges j, (q.signedLength e)⁻¹ := by
  have h : firstEdge j ≠ oppositeEdge j := by
    intro h
    have he := congrArg Fin.val h
    have hj := j.isLt
    change j.val = 5 - j.val at he
    omega
  rw [complementaryEdges, Finset.sum_pair h]
  rfl

/-- The six signed lengths generate the four-body distance function field. -/
theorem signedLength_generates :
    IntermediateField.adjoin ℂ (Set.range (q.signedLength)) = ⊤ := by
  apply top_unique
  rw [← q.signedLength_inverse_generates, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.inv_mem _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j))

private theorem field_pair_reciprocal_identity {t : ℝ} (ht : t ∈ times) (j : Fin 3) :
    q.complementaryPotential j * (q.signedLength (firstEdge j) *
      q.signedLength (oppositeEdge j)) =
      q.signedLength (firstEdge j) + q.signedLength (oppositeEdge j) := by
  let r := q.signedLength (firstEdge j)
  let b := q.signedLength (oppositeEdge j)
  have hr : r ≠ 0 := q.signedLength_ne_zero ht _
  have hb : b ≠ 0 := q.signedLength_ne_zero ht _
  change (r⁻¹ + b⁻¹) * (r * b) = r + b
  rw [add_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul, mul_comm r b,
    ← mul_assoc, inv_mul_cancel₀ hb, one_mul, add_comm]

set_option maxHeartbeats 1300000 in
private theorem pair_complex_constant_evaluates {t : ℝ} (ht : t ∈ times) (j : Fin 3) {C : ℂ}
    (h : q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField C) :
    (q.fourDistance t (firstEdge j) : ℂ) + (q.fourDistance t (oppositeEdge j) : ℂ) =
      C * ((q.fourDistance t (firstEdge j) : ℂ) * (q.fourDistance t (oppositeEdge j) : ℂ)) := by
  let R := q.SignedDistanceCoordinateRing
  let F := q.SignedDistanceField
  let m := algebraMap R F
  let a := q.signedEdge (firstEdge j)
  let b := q.signedEdge (oppositeEdge j)
  have hField := (q.field_pair_reciprocal_identity ht j).symm
  rw [h] at hField
  have hRing : a + b = algebraMap ℂ R (C : ℂ) * (a * b) := by
    apply IsFractionRing.injective R F
    change m (a + b) = m (algebraMap ℂ R (C : ℂ) * (a * b))
    simpa only [map_add, map_mul, ← IsScalarTower.algebraMap_apply ℂ R F,
      a, b, m, signedLength] using hField
  have hScalar (z : ℂ) : q.evalSignedCoordinateRing t ht (algebraMap ℂ R z) = z :=
    (q.evalSignedCoordinateRing t ht).commutes z
  have hEval := congrArg (q.evalSignedCoordinateRing t ht) hRing
  change q.evalSignedCoordinateRing t ht (a + b) =
    q.evalSignedCoordinateRing t ht (algebraMap ℂ R (C : ℂ) * (a * b)) at hEval
  simp only [map_add, map_mul, hScalar, a, b, eval_signedEdge] at hEval
  exact hEval

private theorem pair_constant_evaluates {t : ℝ} (ht : t ∈ times) (j : Fin 3) {C : ℝ}
    (h : q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C : ℂ)) :
    q.fourDistance t (firstEdge j) + q.fourDistance t (oppositeEdge j) =
      C * (q.fourDistance t (firstEdge j) * q.fourDistance t (oppositeEdge j)) := by
  exact_mod_cast q.pair_complex_constant_evaluates ht j h

/-- A complementary potential that belongs to the constant field is a
positive real constant, by evaluation on the collision-free trajectory. -/
theorem complementaryPotential_eq_positive_constant {t : ℝ} (ht : t ∈ times) (j : Fin 3)
    (hConst : q.complementaryPotential j ∈ (algebraMap ℂ q.SignedDistanceField).range) :
    ∃ C : ℝ, 0 < C ∧ q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C : ℂ) := by
  obtain ⟨C, hC⟩ := hConst
  have h := q.pair_complex_constant_evaluates ht j hC.symm
  have hIm := congrArg Complex.im h
  simp [Complex.mul_im] at hIm
  have hr := q.fourDistance_pos ht (firstEdge j)
  have hb := q.fourDistance_pos ht (oppositeEdge j)
  have hCim : C.im = 0 := hIm.resolve_right (fun h => h.elim hr.ne' hb.ne')
  have hCre : (C.re : ℂ) = C := by
    apply Complex.ext
    · simp
    · simp [hCim]
  have hReal : q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C.re : ℂ) := by
    rw [hCre, hC]
  refine ⟨C.re, ?_, hReal⟩
  have hEval := q.pair_constant_evaluates ht j hReal
  apply lt_of_not_ge
  intro hNonpos
  have hProduct := mul_nonpos_of_nonpos_of_nonneg hNonpos (mul_pos hr hb).le
  linarith only [hProduct, hEval, hr, hb]

set_option maxHeartbeats 1500000 in
/-- At least one pair's partial potential is nonconstant when the
    signed-distance field has transcendence degree two or three. -/
theorem exists_nonconstant_complementaryPotential {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hd : 2 ≤ Algebra.trdeg ℂ q.SignedDistanceField) :
    ∃ j, ¬ ∃ C : ℝ, q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C : ℂ) := by
  by_contra! h
  choose C hC using h
  let R := q.SignedDistanceCoordinateRing
  let K := q.SignedDistanceField
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let c : Fin 3 → ℝ := fun j => (C j)⁻¹
  let r : Fin 3 → K := fun j => q.signedLength (firstEdge j)
  let b : Fin 3 → K := fun j => q.signedLength (oppositeEdge j)
  have hReal (j : Fin 3) := q.pair_constant_evaluates ht₀ j (hC j)
  have hPos (j : Fin 3) : 0 < C j := by
    have hr := q.fourDistance_pos ht₀ (firstEdge j)
    have hb := q.fourDistance_pos ht₀ (oppositeEdge j)
    have h := hReal j
    exact pos_of_mul_pos_left (h ▸ add_pos hr hb) (mul_pos hr hb).le
  have hc₁ : c 0 ≠ 0 := inv_ne_zero (hPos 0).ne'
  have hProd (j : Fin 3) :
      r j * b j = algebraMap ℂ K (c j : ℂ) * (r j + b j) := by
    have hIdentity := q.field_pair_reciprocal_identity ht₀ j
    rw [hC j] at hIdentity
    change algebraMap ℂ K (C j : ℂ) * (r j * b j) = r j + b j at hIdentity
    have hNonzero : algebraMap ℂ K (C j : ℂ) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr (Complex.ofReal_ne_zero.mpr (hPos j).ne')
    change _ = algebraMap ℂ K ((C j)⁻¹ : ℝ) * _
    rw [Complex.ofReal_inv, map_inv₀, ← hIdentity, inv_mul_cancel_left₀ hNonzero]
  have hInertia := q.signedLength_inertia hcenter hI
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hInertia
  change (r 0) ^ 2 + ((r 1) ^ 2 + ((r 2) ^ 2 + ((b 2) ^ 2 + ((b 1) ^ 2 + (b 0) ^ 2)))) =
    algebraMap ℂ K ((4 * q.moment t₀ : ℝ) : ℂ) at hInertia
  have hQ : (r 0 + b 0 - algebraMap ℂ K (c 0)) ^ 2 +
      (r 1 + b 1 - algebraMap ℂ K (c 1)) ^ 2 +
      (r 2 + b 2 - algebraMap ℂ K (c 2)) ^ 2 =
      algebraMap ℂ K ((4 * q.moment t₀ + (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 : ℝ) : ℂ) := by
    push_cast at hInertia ⊢
    linear_combination 2 * hProd 0 + 2 * hProd 1 + 2 * hProd 2 + hInertia
  have hU : r 1 + b 1 - algebraMap ℂ K (c 1) +
      algebraMap ℂ K Complex.I * (r 2 + b 2 - algebraMap ℂ K (c 2)) ≠ 0 := by
    intro hU
    let d : Fin 6 → R := q.signedEdge
    let cast : ℂ →+* R := algebraMap ℂ R
    have hRing : d 1 + d 4 - cast (c 1) + cast Complex.I * (d 2 + d 3 - cast (c 2)) = 0 := by
      apply IsFractionRing.injective R K
      simpa only [map_zero, map_add, map_sub, map_mul, d, cast, ← IsScalarTower.algebraMap_apply,
        signedLength, r, b] using hU
    let f := q.evalSignedCoordinateRing t₀ ht₀
    have hScalar (z : ℂ) : f (algebraMap ℂ R z) = z := f.commutes z
    have hEval := congrArg f hRing
    simp only [map_add, map_sub, map_mul, map_zero, cast, d, hScalar] at hEval
    change f (q.signedEdge 1) + f (q.signedEdge 4) - (c 1 : ℂ) +
      Complex.I * (f (q.signedEdge 2) + f (q.signedEdge 3) - (c 2 : ℂ)) = 0 at hEval
    have hRe := congrArg Complex.re hEval
    simp [f, Complex.mul_re, Complex.sub_im, Complex.add_im] at hRe
    have hSum : q.fourDistance t₀ (firstEdge 1) + q.fourDistance t₀ (oppositeEdge 1) = c 1 := by
      exact sub_eq_zero.mp hRe
    have hPair : q.fourDistance t₀ (firstEdge 1) * q.fourDistance t₀ (oppositeEdge 1) =
        c 1 * (q.fourDistance t₀ (firstEdge 1) + q.fourDistance t₀ (oppositeEdge 1)) := by
      dsimp [c]
      rw [hReal 1, inv_mul_cancel_left₀ (hPos 1).ne']
    have h₁ := q.fourDistance_pos ht₀ (firstEdge 1)
    have h₂ := q.fourDistance_pos ht₀ (oppositeEdge 1)
    rw [← hSum] at hPair
    nlinarith only [hPair, mul_pos h₁ h₂, sq_nonneg (q.fourDistance t₀ (firstEdge 1)),
      sq_nonneg (q.fourDistance t₀ (oppositeEdge 1))]
  have hGen : IntermediateField.adjoin ℂ (Set.range ![r 0, r 1, r 2, b 2, b 1, b 0]) = ⊤ := by
    have he : ![r 0, r 1, r 2, b 2, b 1, b 0] = q.signedLength := by
      ext j
      fin_cases j <;> rfl
    rw [he]
    exact q.signedLength_generates
  have hGram : doubledGram ((r 0) ^ 2) ((r 1) ^ 2) ((r 2) ^ 2)
      ((b 2) ^ 2) ((b 1) ^ 2) ((b 0) ^ 2) = 0 :=
    q.signedLength_gram
  exact (not_lt_of_ge hd) (pairSumQuadric_trdeg_lt_two hc₁ (r 0) (r 1) (r 2)
    (b 0) (b 1) (b 2) (hProd 0) (hProd 1) (hProd 2) hGram hQ hU hGen)

/-- At least one complementary partial potential lies outside the
    constant field when the distance closure has transcendence degree
    at least two. -/
theorem exists_complementaryPotential_outside_constants {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hd : 2 ≤ Algebra.trdeg ℂ q.SignedDistanceField) :
    ∃ j, q.complementaryPotential j ∉ Set.range (algebraMap ℂ q.SignedDistanceField) := by
  obtain ⟨j, hj⟩ := q.exists_nonconstant_complementaryPotential ht₀ hcenter hI hd
  refine ⟨j, fun h => ?_⟩
  obtain ⟨C, _, hC⟩ := q.complementaryPotential_eq_positive_constant ht₀ j h
  exact hj ⟨C, hC⟩

/-- In particular, a squared-distance closure of Krull dimension at least
    two has a nonconstant complementary partial potential. -/
theorem exists_complementaryPotential_of_dimension_ge_two {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hd : 2 ≤ ringKrullDim q.DistanceCoordinateRing) :
    ∃ j, q.complementaryPotential j ∉ Set.range (algebraMap ℂ q.SignedDistanceField) := by
  apply q.exists_complementaryPotential_outside_constants ht₀ hcenter hI
  by_contra! ht
  have h := trdeg_le_of_injective (IsScalarTower.toAlgHom ℂ q.SignedDistanceCoordinateRing
    q.SignedDistanceField) (IsFractionRing.injective q.SignedDistanceCoordinateRing q.SignedDistanceField)
  have hlt := h.trans_lt ht
  have hTwo : (2 : Cardinal) < Cardinal.aleph0 := Cardinal.nat_lt_aleph0 2
  have hn : (Algebra.trdeg ℂ q.SignedDistanceCoordinateRing).toNat < 2 := by
    simpa using (Cardinal.toNat_lt_iff_lt_of_lt_aleph0 (hlt.trans hTwo) hTwo).mpr hlt
  rw [← q.distance_ring_krullDim_eq] at hd
  exact (not_lt_of_ge (hd.trans (ringKrullDim_le_trdeg ℂ q.SignedDistanceCoordinateRing)))
    (by exact_mod_cast hn)

end
end SaariVerification.NewtonianTrajectory
