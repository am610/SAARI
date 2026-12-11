import SaariVerification.OrbitDimension
import SaariVerification.SignedDistanceLevelRelabel
import SaariVerification.SignedLevelRegularShape

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

private theorem shapeGramMinor_eq_area_sq (x y : Fin 4 → ℝ) :
    squaredProfileGramMinor (fun i => fourShapeDistance x y i ^ 2) =
      ((x 0 - x 3) * (y 1 - y 3) - (y 0 - y 3) * (x 1 - x 3)) ^ 2 := by
  simp [squaredProfileGramMinor, fourShapeDistance, fourPairs, newtonDistance_sq, squaredDistance]
  ring

/-- The positive profile of a noncentral noncollinear shape belongs to
at most one minimal component of the signed-distance level. -/
theorem signedLevel_minimalPrimes_unique_of_noncollinear_shape (I : ℝ) (x y : Fin 4 → ℝ)
    (hI : 0 < I) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hMoment : inertia x y = I)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hNoncentral : ¬((∀ i, newtonAcceleration x y x i = -(newtonPotential x y / I) * x i) ∧
      (∀ i, newtonAcceleration x y y i = -(newtonPotential x y / I) * y i)))
    {i j k : Fin 4} (hTriangle : (x i - x k) * (y j - y k) - (y i - y k) * (x j - x k) ≠ 0) :
    let U := newtonPotential x y
    ∀ P Q : Ideal (DistancePolynomial (Fin 4)), P ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      Q ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      shapeSignedLengths (x, y) ∈ signedDistanceZeroSet P →
      shapeSignedLengths (x, y) ∈ signedDistanceZeroSet Q → P = Q := by
  intro U P Q hP hQ hP₀ hQ₀
  have hij : i ≠ j := by intro h; apply hTriangle; subst j; ring
  have hik : i ≠ k := by intro h; apply hTriangle; subst k; ring
  have hjk : j ≠ k := by intro h; apply hTriangle; subst k; ring
  obtain ⟨e, he₀, he₁, he₃⟩ := permutation_reference_triangle i j k hij hik hjk
  have hx' : ∑ a, (x ∘ e) a = 0 := (Equiv.sum_comp e x).trans hx
  have hy' : ∑ a, (y ∘ e) a = 0 := (Equiv.sum_comp e y).trans hy
  have hMoment' : inertia (x ∘ e) (y ∘ e) = I :=
    (Equiv.sum_comp e (fun a => (x a) ^ 2 + (y a) ^ 2)).trans hMoment
  have hDistinct' (a b : Fin 4) (h : a ≠ b) : ((x ∘ e) a, (y ∘ e) a) ≠ ((x ∘ e) b, (y ∘ e) b) :=
    hDistinct _ _ (e.injective.ne h)
  have hU : newtonPotential (x ∘ e) (y ∘ e) = U := newtonPotential_relabel x y e
  have hNoncentral' : ¬((∀ a, newtonAcceleration (x ∘ e) (y ∘ e) (x ∘ e) a =
      -(newtonPotential (x ∘ e) (y ∘ e) / I) * (x ∘ e) a) ∧
      (∀ a, newtonAcceleration (x ∘ e) (y ∘ e) (y ∘ e) a =
        -(newtonPotential (x ∘ e) (y ∘ e) / I) * (y ∘ e) a)) := by
    intro h
    apply hNoncentral
    constructor <;> intro a <;> obtain ⟨b, rfl⟩ := e.surjective a
    · simpa only [acceleration_relabel, hU, Function.comp_apply] using h.1 b
    · simpa only [acceleration_relabel, hU, Function.comp_apply] using h.2 b
  have hMinor : squaredProfileGramMinor (fun a => fourShapeDistance (x ∘ e) (y ∘ e) a ^ 2) ≠ 0 := by
    rw [shapeGramMinor_eq_area_sq]
    simpa only [Function.comp_apply, he₀, he₁, he₃] using pow_ne_zero 2 hTriangle
  let f := (signedLevelRename e).toRingEquiv.toRingHom
  have hP' : P.comap f ∈ (signedLengthLevelIdeal I (newtonPotential (x ∘ e) (y ∘ e))).minimalPrimes := by
    rw [hU]
    exact signedLengthLevelMinimalPrime_relabel I U e hP
  have hQ' : Q.comap f ∈ (signedLengthLevelIdeal I (newtonPotential (x ∘ e) (y ∘ e))).minimalPrimes := by
    rw [hU]
    exact signedLengthLevelMinimalPrime_relabel I U e hQ
  apply Ideal.comap_injective_of_surjective f (signedLevelRename e).surjective
  exact signedLevel_minimalPrimes_unique_of_noncentral_shape I (x ∘ e) (y ∘ e) hI hx' hy' hMoment'
    hDistinct' hNoncentral' hMinor (P.comap f) (Q.comap f) hP' hQ'
    (shapeSignedLengths_zeroSet_relabel x y e hP₀) (shapeSignedLengths_zeroSet_relabel x y e hQ₀)

end SaariVerification.NewtonianTrajectory
