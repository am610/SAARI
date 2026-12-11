import SaariVerification.FiniteBoundaryGraph
import SaariVerification.ProjectiveResidueDimension

/-!
Constant inertia rules out a curve image at infinity with fewer than
three nonzero signed-distance coordinates.
-/
namespace SaariVerification

noncomputable section

open scoped BigOperators

private theorem isotropic_support_at_least_three {k F ι : Type*}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Fintype ι] [DecidableEq F]
    (x : ι → F) (j : ι) (hOne : x j = 1) (hSum : (∑ a, x a ^ 2) = 0)
    (hVar : ∃ a, x a ∉ (algebraMap k F).range) :
    3 ≤ (Finset.univ.filter (fun a => x a ≠ 0)).card := by
  classical
  obtain ⟨a, ha⟩ := hVar
  have haj : a ≠ j := by
    intro h
    apply ha
    exact ⟨1, by rw [h, hOne, map_one]⟩
  have ha₀ : x a ≠ 0 := by
    intro h
    exact ha ⟨0, (map_zero _).trans h.symm⟩
  let S := Finset.univ.filter (fun a => x a ≠ 0)
  have hPair : ({a, j} : Finset ι) ⊆ S := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl
    · exact ha₀
    · rw [hOne]
      exact one_ne_zero
  by_contra hCard
  change ¬ 3 ≤ S.card at hCard
  have h₂ : S.card ≤ 2 := by omega
  have he : ({a, j} : Finset ι) = S := Finset.eq_of_subset_of_card_le hPair (by simpa [haj] using h₂)
  have hSum' : (∑ i ∈ ({a, j} : Finset ι), x i ^ 2) = ∑ i, x i ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have h : x i = 0 := by
      simpa only [he, S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hEq : x a ^ 2 + 1 = 0 := by simpa [haj, hOne, hSum] using hSum'
  have hSquare : x a ^ 2 ∈ (algebraMap k F).range :=
    ⟨-1, by rw [map_neg, map_one, eq_neg_of_add_eq_zero_left hEq]⟩
  exact ha (in_groundField_of_square_in_groundField hSquare)

variable {k K L ι : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]

/-- Specialization of the projective chart coordinate ring at a prime
    of its normalization. -/
def normalizedChartResidue (coords : ι → K) (j : ι)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime] :
    projectiveChartRing k coords j →+* IsLocalRing.ResidueField (Localization.AtPrime p) :=
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  (IsLocalRing.residue A).comp ((algebraMap C A).comp (algebraMap R C))

private theorem ker_normalizedChartResidue (coords : ι → K) (j : ι)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime] :
    RingHom.ker (normalizedChartResidue coords j p) = p.under (projectiveChartRing k coords j) := by
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  change Ideal.comap (algebraMap R C) (Ideal.comap (algebraMap C (Localization.AtPrime p))
    (RingHom.ker (IsLocalRing.residue (Localization.AtPrime p)))) = _
  rw [IsLocalRing.ker_residue, Localization.AtPrime.comap_maximalIdeal, Ideal.under_def]

private theorem normalized_infinite_chart_isotropic [Fintype ι]
    (coords : Option ι → K) (hOne : coords none = 1) (i : k)
    (hInertia : (∑ a, coords (some a) ^ 2) = algebraMap k K i)
    {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hInfinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) = 0) :
    let f := normalizedChartResidue coords j p
    let r := projectiveChartCoordinate coords j
    (∃ b : ι, f (r (some b)) = 1) ∧ (∑ a, f (r (some a)) ^ 2) = 0 := by
  intro f r
  let R := projectiveChartRing k coords j
  have hfNone : f (r none) = 0 := hInfinite
  have hSelf : r j = 1 := by
    apply Subtype.ext
    change coords j / coords j = 1
    exact div_self hj
  have hjNone : j ≠ none := by
    intro he
    have h : f (r j) = 0 := he ▸ hfNone
    rw [hSelf, map_one] at h
    exact one_ne_zero h
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hjNone
  have hPivot : f (r (some b)) = 1 := by rw [← hb, hSelf, map_one]
  have hSq : (∑ a, r (some a) ^ 2) = algebraMap k R i * (r none) ^ 2 := by
    apply Subtype.ext
    let inc : R →+* K := R.val.toRingHom
    change inc (∑ a, r (some a) ^ 2) = inc (algebraMap k R i * (r none) ^ 2)
    simp only [map_sum inc, map_mul inc, map_pow inc]
    change (∑ a, (coords (some a) / coords j) ^ 2) =
      algebraMap k K i * (coords none / coords j) ^ 2
    simp only [div_eq_mul_inv, mul_pow, ← Finset.sum_mul, hInertia, hOne, one_mul]
  refine ⟨⟨b, hPivot⟩, ?_⟩
  have hIsotropic : (∑ a, f (r (some a)) ^ 2) = 0 := by
    have h := congrArg f hSq
    simpa only [map_sum f, map_mul f, map_pow f, hfNone, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using h
  exact hIsotropic

/-- Constant inertia gives at least two maximal poles at an infinite
normalized place, including when the place lies on a curve. -/
theorem normalized_infinite_chart_at_least_two_nonzero [Fintype ι]
    (coords : Option ι → K) (hOne : coords none = 1) (i : k)
    (hInertia : (∑ a, coords (some a) ^ 2) = algebraMap k K i)
    {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hInfinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) = 0) :
    let F := IsLocalRing.ResidueField (Localization.AtPrime p)
    letI : DecidableEq F := Classical.decEq F
    2 ≤ (Finset.univ.filter (fun a =>
      normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a)) ≠ 0)).card := by
  intro F
  classical
  let x (a : ι) : F := normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a))
  obtain ⟨⟨b, hb⟩, hSq⟩ := normalized_infinite_chart_isotropic coords hOne i hInertia hj p hInfinite
  change x b = 1 at hb
  change (∑ a, x a ^ 2) = 0 at hSq
  have hAnother : ∃ a, a ≠ b ∧ x a ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have he : (∑ a, x a ^ 2) = x b ^ 2 := by
      apply Finset.sum_eq_single b
      · intro a _ hab
        rw [h a hab, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      · simp
    rw [he, hb, one_pow] at hSq
    exact one_ne_zero hSq
  obtain ⟨a, hab, ha⟩ := hAnother
  have hPair : ({a, b} : Finset ι) ⊆ Finset.univ.filter (fun a => x a ≠ 0) := by
    simp [Finset.insert_subset_iff, ha, hb]
  simpa [hab] using Finset.card_le_card hPair

set_option maxHeartbeats 850000 in
/-- An infinite normalized divisor with positive-dimensional image and
    constant inertia has at least three maximal pole lengths. The test
    uses the nonzero residues of the normalized signed coordinates. -/
theorem normalized_infinite_chart_at_least_three_nonzero [Fintype ι] [IsAlgClosed k]
    (coords : Option ι → K) (hOne : coords none = 1) (i : k)
    (hInertia : (∑ a, coords (some a) ^ 2) = algebraMap k K i)
    {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hDim : ringKrullDim (projectiveChartRing k coords j ⧸ p.under (projectiveChartRing k coords j)) ≠ 0)
    (hInfinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) = 0) :
    let F := IsLocalRing.ResidueField (Localization.AtPrime p)
    letI : DecidableEq F := Classical.decEq F
    3 ≤ (Finset.univ.filter (fun a =>
      normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a)) ≠ 0)).card := by
  intro F
  let R := projectiveChartRing k coords j
  letI : DecidableEq F := Classical.decEq F
  letI : Algebra k F := ((normalizedChartResidue coords j p).comp (algebraMap k R)).toAlgebra
  let f : R →ₐ[k] F := { toRingHom := normalizedChartResidue coords j p, commutes' := fun _ => rfl }
  let r (a : Option ι) : R := projectiveChartCoordinate coords j a
  obtain ⟨⟨b, hPivot⟩, hIsotropic⟩ := normalized_infinite_chart_isotropic coords hOne i hInertia hj p hInfinite
  have hfNone : f (r none) = 0 := hInfinite
  have hKer : RingHom.ker f.toRingHom = p.under R := ker_normalizedChartResidue coords j p
  obtain ⟨a, ha⟩ := exists_nonconstant_projectiveChartCoordinate coords j f (hKer.symm ▸ hDim)
  have hVar : ∃ a, f (r (some a)) ∉ (algebraMap k F).range := by
    cases a with
    | none => exact (ha ⟨0, (map_zero _).trans hfNone.symm⟩).elim
    | some a => exact ⟨a, ha⟩
  exact isotropic_support_at_least_three (fun a => f (r (some a))) b hPivot hIsotropic hVar

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1300000 in
/-- Any affine coordinate regular at an infinite normalized prime has
    zero residue after division by the chart coordinate. -/
theorem normalized_infinite_chart_regular_affine_residue_zero
    (coords : Option ι → K) (hOne : coords none = 1)
    {j : Option ι}
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInfinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) = 0)
    (a : ι) (ha : algebraMap K L (coords (some a)) ∈ Set.range f) :
    normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a)) = 0 := by
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let g : R →+* A := (algebraMap C A).comp (algebraMap R C)
  let x (a : Option ι) : R := projectiveChartCoordinate coords j a
  let ρ := IsLocalRing.residue A
  have hF (a : Option ι) : f (g (x a)) = algebraMap K L (coords a / coords j) := by
    change f (algebraMap C A (algebraMap R C (x a))) = algebraMap K L (coords a / coords j)
    calc
      _ = algebraMap C L (algebraMap R C (x a)) := hfC _
      _ = algebraMap R L (x a) := (IsScalarTower.algebraMap_apply R C L _).symm
      _ = _ := IsScalarTower.algebraMap_apply R K L _
  obtain ⟨v, hv⟩ := ha
  have he : g (x (some a)) = v * g (x none) := by
    apply hf
    rw [map_mul f, hF, hF none, hv, ← map_mul (algebraMap K L)]
    exact congrArg (algebraMap K L) (by simp [hOne, div_eq_mul_inv])
  change ρ (g (x (some a))) = 0
  have hZ : ρ (g (x none)) = 0 := hInfinite
  rw [he, map_mul ρ, hZ, mul_zero]

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 1700000 in
/-- Two reciprocal poles at an infinite normalized divisor leave at most
    four maximal pole lengths. -/
theorem normalized_infinite_chart_at_most_four_nonzero [FiniteDimensional K L]
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin k (Set.range coords) = ⊤)
    {j : Option (Fin 6)} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInfinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) = 0)
    (a b : Fin 6) (hab : a ≠ b)
    (ha : (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f)
    (hb : (algebraMap K L (coords (some b)))⁻¹ ∉ Set.range f) :
    let F := IsLocalRing.ResidueField (Localization.AtPrime p)
    letI : DecidableEq F := Classical.decEq F
    (Finset.univ.filter (fun a =>
      normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a)) ≠ 0)).card ≤ 4 := by
  intro F
  letI : DecidableEq F := Classical.decEq F
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hj hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := fractionField_of_prime_localization p f hfC
  let x (a : Fin 6) : F := normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a))
  have hZero (a : Fin 6) (ha : (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f) : x a = 0 := by
    have ha' : ¬ IsLocalization.IsInteger A ((algebraMap K L (coords (some a)))⁻¹) := ha
    have hReg := (ValuationRing.isInteger_or_isInteger A (algebraMap K L (coords (some a)))).resolve_right ha'
    exact normalized_infinite_chart_regular_affine_residue_zero coords hOne p f hf hfC hInfinite a hReg
  have hSubset : Finset.univ.filter (fun c => x c ≠ 0) ⊆ Finset.univ \ ({a, b} : Finset (Fin 6)) := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc' (h.symm ▸ hZero a ha), fun h => hc' (h.symm ▸ hZero b hb)⟩
  have hCard : (Finset.univ \ ({a, b} : Finset (Fin 6))).card = 4 := by
    rw [Finset.card_sdiff (Finset.subset_univ _)]
    simp [hab]
  exact (Finset.card_le_card hSubset).trans_eq hCard

end

end SaariVerification
