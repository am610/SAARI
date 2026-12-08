import SaariVerification.NormalizedProjectivePole
import SaariVerification.OrbitPartialPotentials
import SaariVerification.ReducedPhaseFinite

/-!
The nonconstant complementary partial potential has a divisorial
pole on a normalized signed-distance projective chart.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

set_option synthInstance.maxHeartbeats 150000

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.signedDistanceIdeal.IsPrime]

/-- The projective signed-distance coordinates with the initial
    homogenizing coordinate equal to one. -/
def signedProjectiveCoordinates : Option (Fin 6) → q.SignedDistanceField
  | none => 1
  | some e => q.signedLength e

theorem signedProjectiveCoordinates_generate :
    IntermediateField.adjoin ℂ (Set.range q.signedProjectiveCoordinates) = ⊤ := by
  apply top_unique
  rw [← q.signedLength_generates, IntermediateField.adjoin_le_iff]
  rintro _ ⟨e, rfl⟩
  exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (f := q.signedProjectiveCoordinates) (some e))

omit [q.signedDistanceIdeal.IsPrime] in
/-- At a finite boundary some reference length has nonzero residue,
    since the sum of the squared lengths is the positive physical inertia
    multiplied by four. -/
theorem finite_boundary_exists_unit_signedLength {A K : Type*}
    [CommRing A] [IsLocalRing A] [Field K] [Algebra ℂ A] [Algebra ℂ K]
    (b : q.SignedDistanceField →ₐ[ℂ] K) (f : A →ₐ[ℂ] K) (hf : Function.Injective f)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hRegular : ∀ e, b (q.signedLength e) ∈ f.toRingHom.range) :
    ∃ (e : Fin 6) (u : Aˣ), f (u : A) = b (q.signedLength e) := by
  classical
  choose r hr using hRegular
  have hr' (e : Fin 6) : f (r e) = b (q.signedLength e) := hr e
  let I : ℂ := (4 * q.moment t₀ : ℝ)
  have hI₀ : I ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (q.moment_positive ht₀)).ne'
  have hSum : (∑ e, r e ^ 2) = algebraMap ℂ A I := by
    apply hf
    simp only [map_sum, map_pow, hr', f.commutes]
    simpa only [I, map_sum, map_pow, b.commutes] using congrArg b (q.signedLength_inertia hcenter hI)
  by_contra! h
  have hNonunit (e : Fin 6) : r e ∈ IsLocalRing.maximalIdeal A := by
    intro hu
    exact h e hu.unit (by rw [hu.unit_spec, hr'])
  have hMax : algebraMap ℂ A I ∈ IsLocalRing.maximalIdeal A := by
    rw [← hSum]
    apply Ideal.sum_mem
    intro e _
    rw [pow_two]
    exact (IsLocalRing.maximalIdeal A).mul_mem_right _ (hNonunit e)
  exact hMax ((isUnit_iff_ne_zero.mpr hI₀).map _)

/-- A pole of a complementary partial potential requires a pole of an
    individual reciprocal both inside and outside that pair. The total
    potential is regular in any local ring containing its constant value. -/
theorem complementaryPotential_pole_has_two_groups {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hU : ∀ t ∈ times, q.potential t = q.potential t₀)
    (B : Subring q.SignedDistanceField) (hConst : ∀ a : ℂ, algebraMap ℂ q.SignedDistanceField a ∈ B)
    (s : Fin 3) (hPole : q.complementaryPotential s ∉ B) :
    (∃ e ∈ complementaryEdges s, (q.signedLength e)⁻¹ ∉ B) ∧
      (∃ e ∉ complementaryEdges s, (q.signedLength e)⁻¹ ∉ B) := by
  let T := complementaryEdges s
  let w := fun e : Fin 6 => (q.signedLength e)⁻¹
  have hAll : (∑ e, w e) ∈ B := by
    change (∑ e, (q.signedLength e)⁻¹) ∈ B
    rw [q.signedLength_inverse_sum ht₀ hU]
    exact hConst _
  have hSum : q.complementaryPotential s = ∑ e ∈ T, w e := q.complementaryPotential_eq_sum s
  constructor
  · by_contra! h
    apply hPole
    rw [hSum]
    exact B.sum_mem h
  · by_contra! h
    have hC : (∑ e ∈ Finset.univ \ T, w e) ∈ B :=
      B.sum_mem (fun e he => h e (Finset.mem_sdiff.mp he).2)
    have hEq : (∑ e ∈ T, w e) = (∑ e, w e) - ∑ e ∈ Finset.univ \ T, w e := by
      exact eq_sub_of_add_eq ((add_comm _ _).trans (Finset.sum_sdiff (Finset.subset_univ T)))
    exact hPole (hSum ▸ hEq.symm ▸ B.sub_mem hAll hC)

/-- A pole of a partial potential forces poles of two reciprocal
    distances whose labelled edges have a common endpoint. -/
theorem complementaryPotential_pole_has_adjacent_edges {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hU : ∀ t ∈ times, q.potential t = q.potential t₀)
    (B : Subring q.SignedDistanceField) (hConst : ∀ a : ℂ, algebraMap ℂ q.SignedDistanceField a ∈ B)
    (s : Fin 3) (hPole : q.complementaryPotential s ∉ B) :
    ∃ e f : Fin 6, e ≠ f ∧ (q.signedLength e)⁻¹ ∉ B ∧ (q.signedLength f)⁻¹ ∉ B ∧
      ((fourPairs e).1 = (fourPairs f).1 ∨ (fourPairs e).1 = (fourPairs f).2 ∨
        (fourPairs e).2 = (fourPairs f).1 ∨ (fourPairs e).2 = (fourPairs f).2) := by
  obtain ⟨⟨e, he, hep⟩, ⟨f, hf, hfp⟩⟩ :=
    q.complementaryPotential_pole_has_two_groups ht₀ hU B hConst s hPole
  have hPair : ∀ (k : Fin 3) (a b : Fin 6), a ∈ complementaryEdges k → b ∉ complementaryEdges k →
      (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
        (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2 := by decide
  exact ⟨e, f, fun h => hf (h ▸ he), hep, hfp, hPair s e f he hf⟩

variable [q.phaseIdeal.IsPrime]

set_option maxHeartbeats 1700000 in
/-- A distance closure of dimension at least two has a normalized
    projective chart carrying a pole of a complementary partial
    potential in the reduced phase field. -/
theorem exists_complementaryPotential_pole {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hd : 2 ≤ ringKrullDim q.DistanceCoordinateRing) :
    letI : Algebra q.SignedDistanceField (q.ReducedPhaseFunctionField i j) :=
      (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    ∃ s, HasPoleOnNormalizedChart ℂ (q.ReducedPhaseFunctionField i j)
      q.signedProjectiveCoordinates (q.complementaryPotential s) := by
  letI : Algebra q.SignedDistanceField (q.ReducedPhaseFunctionField i j) :=
    (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
  letI : FiniteDimensional q.SignedDistanceField (q.ReducedPhaseFunctionField i j) :=
    q.reducedPhaseFunctionField_finite_over_signedDistances ho hc hcenter hij ht₀ hI
  obtain ⟨s, hs⟩ := q.exists_complementaryPotential_of_dimension_ge_two ht₀ hcenter hI hd
  exact ⟨s, exists_normalized_projective_discrete_pole q.signedProjectiveCoordinates
    (e := none) rfl q.signedProjectiveCoordinates_generate hs⟩

set_option maxHeartbeats 1800000 in
/-- In dimension two the selected pole divisor maps to a curve on the
    signed-distance closure. -/
theorem exists_complementaryPotential_pole_over_curve {i j : Fin 4}
    [(q.reducedPhaseIdeal i j).IsPrime] (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hDim : ringKrullDim q.DistanceCoordinateRing = 2) :
    let E := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra E L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    ∃ s, HasPoleOnNormalizedChart ℂ L q.signedProjectiveCoordinates
      (q.complementaryPotential s) (fun d => d = 1) := by
  let E := q.SignedDistanceField
  let L := q.ReducedPhaseFunctionField i j
  let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra E L := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ E L := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  letI : FiniteDimensional E L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  obtain ⟨s, hs⟩ := q.exists_complementaryPotential_of_dimension_ge_two ht₀ hcenter hI hDim.ge
  have hn : ((Algebra.trdeg ℂ E).toNat : WithBot ℕ∞) = 2 := by
    rw [← ringKrullDim_eq_trdeg_fractionField_of_affine_domain ℂ q.SignedDistanceCoordinateRing E,
      q.distance_ring_krullDim_eq]
    exact hDim
  exact ⟨s, exists_normalized_projective_discrete_pole_over_curve (L := L)
    q.signedProjectiveCoordinates (e := none) rfl q.signedProjectiveCoordinates_generate hn hs⟩

end
end SaariVerification.NewtonianTrajectory
