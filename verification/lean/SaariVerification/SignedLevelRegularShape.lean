import SaariVerification.SignedLevelRegularPoint
import SaariVerification.PositiveDistanceGramRealization
import SaariVerification.RectangleShapeComponent
import SaariVerification.FixedInertiaShapeVariation

namespace SaariVerification.NewtonianTrajectory

open Filter Topology
open scoped BigOperators

private theorem gramChartMinor_differentiableAt {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (d : ℝ → Fin 6 → K) (hd : ∀ i, DifferentiableAt ℝ (fun t => d t i) 0) :
    DifferentiableAt ℝ (fun t => squaredProfileGramMinor (d t)) 0 := by
  unfold squaredProfileGramMinor
  fun_prop

private theorem chartCoordinates_differentiableAt {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (d : ℝ → Fin 6 → K) (hd : ∀ i, DifferentiableAt ℝ (fun t => d t i) 0)
    (hΔ : squaredProfileGramMinor (d 0) ≠ 0) (i : Fin 4) :
    DifferentiableAt ℝ (fun t => squaredProfileChartCoordinates (d t) i) 0 := by
  have hm := gramChartMinor_differentiableAt d hd
  fin_cases i <;> simp [squaredProfileChartCoordinates] <;> fun_prop (disch := exact hΔ)

private theorem map_squaredProfileGramMinor {K E : Type*} [Field K] [Field E] (f : K →+* E) (d : Fin 6 → K) :
    f (squaredProfileGramMinor d) = squaredProfileGramMinor (f ∘ d) := by
  simp only [squaredProfileGramMinor, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_div₀, map_ofNat]

private theorem map_squaredProfileChartCoordinates {K E : Type*} [Field K] [Field E] (f : K →+* E) (d : Fin 6 → K)
    (i : Fin 4) : f (squaredProfileChartCoordinates d i) = squaredProfileChartCoordinates (f ∘ d) i := by
  fin_cases i <;> simp [squaredProfileChartCoordinates, map_squaredProfileGramMinor, map_div₀, map_ofNat]

private theorem map_doubledGram {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c d e g : R) :
    f (doubledGram a b c d e g) = doubledGram (f a) (f b) (f c) (f d) (f e) (f g) := by
  simp only [doubledGram, map_add, map_sub, map_mul, map_pow, map_ofNat]

private theorem fourShapeDistance_gram (x y : Fin 4 → ℝ) :
    doubledGram (fourShapeDistance x y 0 ^ 2) (fourShapeDistance x y 1 ^ 2) (fourShapeDistance x y 2 ^ 2)
      (fourShapeDistance x y 3 ^ 2) (fourShapeDistance x y 4 ^ 2) (fourShapeDistance x y 5 ^ 2) = 0 := by
  simpa [fourShapeDistance, fourPairs, newtonDistance_sq] using
    planarGram_zero (x 0, y 0) (x 1, y 1) (x 2, y 2) (x 3, y 3)

theorem shapeSignedLengths_eq_profile (x y : Fin 4 → ℝ) :
    shapeSignedLengths (x, y) = profileOfSignedLengths (fun i => (fourShapeDistance x y i : ℂ)) := by
  funext ij
  obtain ⟨i, j⟩ := ij
  rcases fourPairs_exhaustive i j with rfl | ⟨k, hk | hk⟩
  · simp [shapeSignedLengths, newtonDistance_self, profileOfSignedLengths_diag]
  · rw [← hk, profileOfSignedLengths_edge]
    rfl
  · rw [profileOfSignedLengths_symm, ← hk, profileOfSignedLengths_edge]
    change (newtonDistance x y i j : ℂ) = (newtonDistance x y (fourPairs k).1 (fourPairs k).2 : ℂ)
    rw [hk]
    exact congrArg Complex.ofReal (newtonDistance_comm x y i j)

/-- The positive distance profile of a centered collision-free shape lies
on the signed-distance level of its inertia and potential. -/
theorem shapeSignedLengths_mem_signedLengthLevel (x y : Fin 4 → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) :
    shapeSignedLengths (x, y) ∈ signedDistanceZeroSet (signedLengthLevelIdeal (inertia x y) (newtonPotential x y)) := by
  let r (i : Fin 6) := (fourShapeDistance x y i : ℂ)
  have hr (i : Fin 6) : r i ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hPair : (fourPairs i).1 ≠ (fourPairs i).2 := by fin_cases i <;> decide
    exact (newtonDistance_pos _ _ _ _ (hDistinct _ _ hPair)).ne'
  rw [shapeSignedLengths_eq_profile]
  apply signedLengthLevel_le_profileKernel _ _ r hr
  · have hg := congrArg Complex.ofRealHom (fourShapeDistance_gram x y)
    simpa only [map_doubledGram, map_zero, map_pow] using hg
  · change (∑ i, (fourShapeDistance x y i : ℂ) ^ 2) = ((4 * inertia x y : ℝ) : ℂ)
    exact_mod_cast centered_fourShapeDistance_sq x y hx hy
  · change (∑ i, (fourShapeDistance x y i : ℂ)⁻¹) = (newtonPotential x y : ℂ)
    exact_mod_cast fourShapeDistance_inv x y

set_option maxHeartbeats 1400000 in
/-- At a nondegenerate real shape, a centered fixed-inertia variation
with nonzero potential derivative gives unique membership in the signed
length level's minimal components. -/
theorem signedLevel_minimalPrimes_unique_of_shape_curve (I : ℝ) (X Y : ℝ → Fin 4 → ℝ)
    (hShape : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i, X t i) = 0 ∧ (∑ i, Y t i) = 0 ∧ inertia (X t) (Y t) = I ∧
      ∀ i j, i ≠ j → (X t i, Y t i) ≠ (X t j, Y t j))
    (hX : ∀ i, DifferentiableAt ℝ (fun t => X t i) 0) (hY : ∀ i, DifferentiableAt ℝ (fun t => Y t i) 0)
    (dU : ℝ) (hU : HasDerivAt (fun t => newtonPotential (X t) (Y t)) dU 0) (hdU : dU ≠ 0)
    (hMinor : squaredProfileGramMinor (fun i => fourShapeDistance (X 0) (Y 0) i ^ 2) ≠ 0) :
    let U := newtonPotential (X 0) (Y 0)
    ∀ P Q : Ideal (DistancePolynomial (Fin 4)), P ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      Q ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      shapeSignedLengths (X 0, Y 0) ∈ signedDistanceZeroSet P →
      shapeSignedLengths (X 0, Y 0) ∈ signedDistanceZeroSet Q → P = Q := by
  intro U P Q hP hQ hP₀ hQ₀
  let r (t : ℝ) (i : Fin 6) := fourShapeDistance (X t) (Y t) i
  let w (t : ℝ) (i : Fin 6) := (r t i)⁻¹
  let d (t : ℝ) (i : Fin 6) := (r t i : ℂ) ^ 2
  let x (t : ℝ) := squaredProfileChartCoordinates (d t)
  let a (i : Fin 4) := deriv (fun t => X t i) 0
  let b (i : Fin 4) := deriv (fun t => Y t i) 0
  let v (i : Fin 6) := -(pairDot (X 0) (Y 0) a b (fourPairs i).1 (fourPairs i).2 / r 0 i ^ 3)
  have hs₀ := hShape.self_of_nhds
  have hPair (i : Fin 6) : (fourPairs i).1 ≠ (fourPairs i).2 := by fin_cases i <;> decide
  have hrPos (i : Fin 6) : 0 < r 0 i :=
    newtonDistance_pos _ _ _ _ (hs₀.2.2.2 _ _ (hPair i))
  have hw (i : Fin 6) : HasDerivAt (fun t => w t i) (v i) 0 :=
    hasDerivAt_invDistance_along X Y a b 0 hs₀.2.2.2 (fun j => (hX j).hasDerivAt)
      (fun j => (hY j).hasDerivAt) (fourPairs i).1 (fourPairs i).2
  have hwPos (i : Fin 6) : 0 < w 0 i := inv_pos.mpr (hrPos i)
  have hv : (∑ i, v i) ≠ 0 := by
    have hs := HasDerivAt.sum (u := Finset.univ) (fun i _ => hw i)
    have he : (fun t => ∑ i, w t i) = fun t => newtonPotential (X t) (Y t) :=
      funext fun t => fourShapeDistance_inv (X t) (Y t)
    rw [he] at hs
    exact hs.unique hU ▸ hdU
  have hd (i : Fin 6) : DifferentiableAt ℝ (fun t => d t i) 0 := by
    have hr : DifferentiableAt ℝ (fun t => r t i) 0 := by
      simpa only [w, inv_inv] using (hw i).differentiableAt.inv (hwPos i).ne'
    exact (hr.hasDerivAt.ofReal_comp.differentiableAt).pow 2
  have hdCast (t : ℝ) : (Complex.ofRealHom ∘ fun i => r t i ^ 2) = d t := by
    funext i
    exact Complex.ofReal_pow (r t i) 2
  have hΔ₀ : squaredProfileGramMinor (d 0) ≠ 0 := by
    rw [← hdCast, ← map_squaredProfileGramMinor]
    exact Complex.ofReal_ne_zero.mpr hMinor
  have hx : ∀ i, DifferentiableAt ℝ (fun t => x t i) 0 := chartCoordinates_differentiableAt d hd hΔ₀
  have hΔ : ∀ᶠ t in 𝓝 0, squaredProfileGramMinor (d t) ≠ 0 :=
    (ContinuousAt.ne_iff_eventually_ne (gramChartMinor_differentiableAt d hd).continuousAt continuousAt_const).mp hΔ₀
  have hH (t : ℝ) : MvPolynomial.aeval (x t) chartDenominator ≠ 0 := by
    rw [aeval_chartDenominator]
    change inertiaDiagonalCoefficient (squaredProfileChartCoordinates (d t) 0) ≠ 0
    rw [← hdCast, ← map_squaredProfileChartCoordinates]
    change inertiaDiagonalCoefficient (↑(squaredProfileChartCoordinates (fun i => r t i ^ 2) 0) : ℂ) ≠ 0
    have hPos := (inertiaDiagonalCoefficient_positive (squaredProfileChartCoordinates (fun i => r t i ^ 2) 0)).ne'
    unfold inertiaDiagonalCoefficient at hPos ⊢
    exact_mod_cast hPos
  have hChart : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (w t i : ℂ) ^ 2 * MvPolynomial.aeval (x t) (chartNumerators (4 * I) i) =
      MvPolynomial.aeval (x t) chartDenominator := by
    filter_upwards [hShape, hΔ] with t ht hdt
    have hr (i : Fin 6) : (r t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (newtonDistance_pos _ _ _ _ (ht.2.2.2 _ _ (hPair i))).ne'
    have hI : (∑ i, (r t i : ℂ) ^ 2) = ((4 * I : ℝ) : ℂ) := by
      exact_mod_cast (centered_fourShapeDistance_sq (X t) (Y t) ht.1 ht.2.1).trans (congrArg (4 * ·) ht.2.2.1)
    have hGram := congrArg Complex.ofRealHom (fourShapeDistance_gram (X t) (Y t))
    rw [map_zero, map_doubledGram] at hGram
    simp only [map_pow] at hGram
    intro i
    have he := signedProfile_chart_reciprocal_equations ((4 * I : ℝ) : ℂ) (fun j => (r t j : ℂ)) hr hI hGram hdt i
    rw [aeval_chartNumerators, aeval_chartDenominator]
    change (w t i : ℂ) ^ 2 * gramChartNumerators ((4 * I : ℝ) : ℂ) (x t 0) (x t 1) (x t 2) (x t 3) i =
      inertiaDiagonalCoefficient (x t 0)
    simpa only [w, Complex.ofReal_inv] using he
  have hN : ∀ᶠ t in 𝓝 0, ∀ i, MvPolynomial.aeval (x t) (chartNumerators (4 * I) i) ≠ 0 := by
    filter_upwards [hChart] with t ht i hi
    have h := ht i
    rw [hi, mul_zero] at h
    exact hH t h.symm
  have hPr : shapeSignedLengths (X 0, Y 0) = profileOfSignedLengths (fun i => (r 0 i : ℂ)) :=
    shapeSignedLengths_eq_profile (X 0) (Y 0)
  have hSum : (∑ i, w 0 i) = U := fourShapeDistance_inv (X 0) (Y 0)
  have hP' : P ∈ (signedLengthLevelIdeal I (∑ i, w 0 i)).minimalPrimes := hSum.symm ▸ hP
  have hQ' : Q ∈ (signedLengthLevelIdeal I (∑ i, w 0 i)).minimalPrimes := hSum.symm ▸ hQ
  rw [hPr] at hP₀ hQ₀
  exact signedLevel_minimalPrimes_unique_of_positive_curve I (fun i => (r 0 i : ℂ)) x w v
    (fun i => Complex.ofReal_ne_zero.mpr (hrPos i).ne') hΔ₀ rfl (hH 0) hx hw hwPos hv hN hChart P Q hP' hQ' hP₀ hQ₀

/-- A noncentral shape with a nonzero reference Gram minor lies in at most
one minimal component of its signed-distance level. -/
theorem signedLevel_minimalPrimes_unique_of_noncentral_shape (I : ℝ) (x y : Fin 4 → ℝ)
    (hI : 0 < I) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hMoment : inertia x y = I)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hNoncentral : ¬((∀ i, newtonAcceleration x y x i = -(newtonPotential x y / I) * x i) ∧
      (∀ i, newtonAcceleration x y y i = -(newtonPotential x y / I) * y i)))
    (hMinor : squaredProfileGramMinor (fun i => fourShapeDistance x y i ^ 2) ≠ 0) :
    let U := newtonPotential x y
    ∀ P Q : Ideal (DistancePolynomial (Fin 4)), P ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      Q ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      shapeSignedLengths (x, y) ∈ signedDistanceZeroSet P →
      shapeSignedLengths (x, y) ∈ signedDistanceZeroSet Q → P = Q := by
  obtain ⟨X, Y, hX, hY, hShape, hDX, hDY, d, hd, hU⟩ :=
    centered_noncentral_fixedInertia_variation I x y hI hx hy hMoment hDistinct hNoncentral
  have hMinor' : squaredProfileGramMinor (fun i => fourShapeDistance (X 0) (Y 0) i ^ 2) ≠ 0 := by
    rwa [hX, hY]
  simpa only [hX, hY] using
    signedLevel_minimalPrimes_unique_of_shape_curve I X Y hShape hDX hDY d hU hd.ne' hMinor'

end SaariVerification.NewtonianTrajectory
