import SaariVerification.GramChartRationalProfileTransfer
import SaariVerification.SignedDistanceLevelDimension

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 180000

abbrev SignedLevelFractionField (P : Ideal (DistancePolynomial (Fin 4))) :=
  FractionRing (DistancePolynomial (Fin 4) ⧸ P)

/-- A level prime expressed in a Gram chart whose coordinate functions
are defined at the chosen point. -/
structure LevelPrimeGramProfile {I U : ℝ} (M : GramChartRecoveryModel (4 * I) U)
    (atPoint : Fin 4 → ℂ) (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime] where
  coordinates : Fin 4 → SignedLevelFractionField P
  specializes : RingHom.ker (MvPolynomial.aeval coordinates : ChartPolynomials →ₐ[ℂ] SignedLevelFractionField P).toRingHom ≤
    RingHom.ker (MvPolynomial.aeval atPoint : ChartPolynomials →ₐ[ℂ] ℂ).toRingHom
  norm_zero : MvPolynomial.aeval coordinates M.norm.polynomial = 0
  lengthDen_nonzero : ∀ i, MvPolynomial.aeval coordinates (M.lengthDenominator i) ≠ 0
  length_eq : ∀ i, levelFractionEvaluation P (signedLengthEdge i) =
    MvPolynomial.aeval coordinates (M.lengthNumerator i) / MvPolynomial.aeval coordinates (M.lengthDenominator i)

theorem levelFractionEvaluation_ker (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime] :
    RingHom.ker (levelFractionEvaluation P).toRingHom = P := by
  ext p
  constructor
  · intro hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (DistancePolynomial (Fin 4) ⧸ P) (SignedLevelFractionField P)
    exact (RingHom.mem_ker.mp hp).trans (map_zero _).symm
  · exact fun hp => RingHom.mem_ker.mpr (levelFractionEvaluation_eq_zero P hp)

private theorem LevelPrimeGramProfile.recovered_kernel {I U : ℝ} {M : GramChartRecoveryModel (4 * I) U}
    {atPoint : Fin 4 → ℂ} {P : Ideal (DistancePolynomial (Fin 4))} [P.IsPrime]
    (c : LevelPrimeGramProfile M atPoint P) (hP : signedLengthLevelIdeal I U ≤ P) :
    RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths (fun i =>
      MvPolynomial.aeval c.coordinates (M.lengthNumerator i) /
        MvPolynomial.aeval c.coordinates (M.lengthDenominator i)))).toRingHom = P := by
  let r (i : Fin 6) := MvPolynomial.aeval c.coordinates (M.lengthNumerator i) /
    MvPolynomial.aeval c.coordinates (M.lengthDenominator i)
  let g := levelFractionEvaluation P
  have he : MvPolynomial.aeval (profileOfSignedLengths r) = g := by
    ext ij
    obtain ⟨i, j⟩ := ij
    rw [MvPolynomial.aeval_X]
    rcases fourPairs_exhaustive i j with rfl | ⟨k, hk | hk⟩
    · rw [profileOfSignedLengths_diag]
      exact (levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_diagonal_mem I U i))).symm
    · have h : (i, j) = fourPairs k := hk.symm
      rw [h, profileOfSignedLengths_edge]
      exact (c.length_eq k).symm
    · have h : (j, i) = fourPairs k := hk.symm
      have hSym := levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_symmetry_mem I U i j))
      have hg : g (MvPolynomial.X (i, j)) = g (MvPolynomial.X (j, i)) := by
        apply sub_eq_zero.mp
        rw [← map_sub g]
        exact hSym
      rw [profileOfSignedLengths_symm, hg, h, profileOfSignedLengths_edge]
      exact (c.length_eq k).symm
  rw [he, levelFractionEvaluation_ker]

set_option maxHeartbeats 1100000 in
/-- Uniqueness for the Gram norm component transfers to the signed
length level once the two prime charts specialize at the same point. -/
theorem signedLevel_minimalPrimes_unique_of_gram (I U : ℝ) (M : GramChartRecoveryModel (4 * I) U)
    (x₀ : Fin 4 → ℂ) (hH : MvPolynomial.aeval x₀ chartDenominator ≠ 0)
    (hN : ∀ i, MvPolynomial.aeval x₀ (chartNumerators (4 * I) i) ≠ 0)
    (hNorm : MvPolynomial.aeval x₀ M.norm.polynomial = 0)
    (hDeriv : MvPolynomial.aeval x₀ M.derivative.polynomial ≠ 0)
    (hUnique : ∀ P Q : Ideal ChartPolynomials, P ∈ (Ideal.span {M.norm.polynomial}).minimalPrimes →
      Q ∈ (Ideal.span {M.norm.polynomial}).minimalPrimes →
      P ≤ RingHom.ker (MvPolynomial.aeval x₀).toRingHom →
      Q ≤ RingHom.ker (MvPolynomial.aeval x₀).toRingHom → P = Q)
    (P Q : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime] [Q.IsPrime]
    (hP : P ∈ (signedLengthLevelIdeal I U).minimalPrimes) (hQ : Q ∈ (signedLengthLevelIdeal I U).minimalPrimes)
    (cP : LevelPrimeGramProfile M x₀ P) (cQ : LevelPrimeGramProfile M x₀ Q) : P = Q := by
  let J := Ideal.span ({M.norm.polynomial} : Set ChartPolynomials)
  let e₀ : ChartPolynomials →ₐ[ℂ] ℂ := MvPolynomial.aeval x₀
  have hJ₀ : J ≤ RingHom.ker e₀.toRingHom := Ideal.span_le.mpr <|
    Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hNorm)
  letI : (RingHom.ker e₀.toRingHom).IsPrime := RingHom.ker_isPrime e₀.toRingHom
  obtain ⟨G, hG, hG₀⟩ := Ideal.exists_minimalPrimes_le hJ₀
  letI : G.IsPrime := hG.1.1
  let R := ChartPolynomials ⧸ G
  let K := FractionRing R
  let f : ChartPolynomials →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ R K).comp (Ideal.Quotient.mkₐ ℂ G)
  let z (i : Fin 4) := f (MvPolynomial.X i)
  have hf : MvPolynomial.aeval z = f := by ext i; exact MvPolynomial.aeval_X z i
  have hfG : RingHom.ker f.toRingHom = G := by
    ext p
    change f p = 0 ↔ p ∈ G
    change (algebraMap R K) (Ideal.Quotient.mk G p) = 0 ↔ p ∈ G
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K), Ideal.Quotient.eq_zero_iff_mem]
  have hNe (p : ChartPolynomials) (hp : e₀ p ≠ 0) : f p ≠ 0 := by
    intro he
    apply hp
    apply RingHom.mem_ker.mp (hG₀ _)
    rw [← hfG]
    exact RingHom.mem_ker.mpr he
  have hNormG : f M.norm.polynomial = 0 := by
    apply RingHom.mem_ker.mp
    change M.norm.polynomial ∈ RingHom.ker f.toRingHom
    rw [hfG]
    exact hG.1.2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨w, hwSum, hwEq, hLengths⟩ := M.recover_lengths z (hf.symm ▸ hNe _ hH)
    (fun i => hf.symm ▸ hNe _ (hN i)) (hf.symm ▸ hNormG) (hf.symm ▸ hNe _ hDeriv)
  let J' : Ideal (DistancePolynomial (Fin 4)) :=
    RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths (fun i => (w i)⁻¹))).toRingHom
  have hJ' : signedLengthLevelIdeal I U ≤ J' := by
    apply gramChart_reciprocalProfile_le_level I U (z 0) (z 1) (z 2) (z 3) w
    · rw [← aeval_chartDenominator (x := z), hf]
      exact hNe _ hH
    · simpa only [aeval_chartNumerators, aeval_chartDenominator] using hwEq
    · exact hwSum
  have hJ'_prime : J'.IsPrime := RingHom.ker_isPrime _
  have hLeast (L : Ideal (DistancePolynomial (Fin 4))) [L.IsPrime]
      (hL : L ∈ (signedLengthLevelIdeal I U).minimalPrimes) (c : LevelPrimeGramProfile M x₀ L) : L = J' := by
    let e : ChartPolynomials →ₐ[ℂ] SignedLevelFractionField L := MvPolynomial.aeval c.coordinates
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    have hJe : J ≤ RingHom.ker e.toRingHom := Ideal.span_le.mpr <|
      Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr c.norm_zero)
    obtain ⟨G', hG', hG'e⟩ := Ideal.exists_minimalPrimes_le hJe
    have hGG' : G = G' := hUnique G G' hG hG' hG₀ (hG'e.trans c.specializes)
    have hfe : RingHom.ker (MvPolynomial.aeval z).toRingHom ≤ RingHom.ker e.toRingHom := by
      rw [hf, hfG, hGG']
      exact hG'e
    have hSubset := M.recoveredProfile_kernel_le z c.coordinates hfe (fun i => (hLengths i).1) c.lengthDen_nonzero
    have hLeft : J' = RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths (fun i =>
        MvPolynomial.aeval z (M.lengthNumerator i) / MvPolynomial.aeval z (M.lengthDenominator i)))).toRingHom := by
      dsimp only [J']
      rw [show (fun i => (w i)⁻¹) = (fun i =>
        MvPolynomial.aeval z (M.lengthNumerator i) / MvPolynomial.aeval z (M.lengthDenominator i)) from
          funext (fun i => (hLengths i).2)]
    have hJL : J' ≤ L := hLeft.symm ▸ (hSubset.trans_eq (c.recovered_kernel hL.1.2))
    exact le_antisymm (hL.2 ⟨hJ'_prime, hJ'⟩ hJL) hJL
  exact (hLeast P hP cP).trans (hLeast Q hQ cQ).symm

end

end SaariVerification.NewtonianTrajectory
