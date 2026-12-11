import SaariVerification.ReducedSignedRectangle
import SaariVerification.SignedDistanceComponentTransfer

namespace SaariVerification.NewtonianTrajectory

noncomputable section

/-- Embed the positive distance profile of a real shape in the complex signed-distance chart. -/
def shapeSignedLengths {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) (e : ι × ι) : ℂ :=
  newtonDistance p.1 p.2 e.1 e.2

private theorem continuous_shapeSignedLengths {ι : Type*} : Continuous (@shapeSignedLengths ι) := by
  apply continuous_pi
  intro e
  have hx (i : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => p.1 i) := (continuous_apply i).comp continuous_fst
  have hy (i : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => p.2 i) := (continuous_apply i).comp continuous_snd
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((((hx e.1).sub (hx e.2)).pow 2).add (((hy e.1).sub (hy e.2)).pow 2)))

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- If an orbit point and a nonsquare rectangle lie in a preconnected set
of real shapes meeting a unique complex component at every point, the
rectangle supports a complex zero of the orbit's inertia tests. -/
theorem rectangle_tests_of_shape_component_from_profile {κ : Type*} [Finite κ]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (S : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (hS : IsPreconnected S)
    (J : κ → Ideal (DistancePolynomial (Fin 4))) (k : κ) (hJ : J k = q.signedDistanceIdeal)
    (hCover : ∀ p ∈ S, ∃! i, shapeSignedLengths p ∈ signedDistanceZeroSet (J i))
    (hAnchor : shapeSignedLengths (q.x t₀, q.y t₀) ∈ shapeSignedLengths '' S) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hRect : (rectangleX a, rectangleY b) ∈ S)
    (hMoment : inertia (rectangleX a) (rectangleY b) = q.moment t₀) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 := by
  letI : q.phaseIdeal.IsPrime := q.phaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  let R := shapeSignedLengths '' S
  have hR : IsPreconnected R := hS.image _ continuous_shapeSignedLengths.continuousOn
  have hCover' (r : (Fin 4 × Fin 4) → ℂ) (hr : r ∈ R) : ∃! i, r ∈ signedDistanceZeroSet (J i) := by
    obtain ⟨p, hp, rfl⟩ := hr
    exact hCover p hp
  obtain ⟨ev, he⟩ := q.signedDistance_point_of_component_family R J k hJ hR hCover' ht₀
    hAnchor (shapeSignedLengths (rectangleX a, rectangleY b)) ⟨_, hRect, rfl⟩
  exact q.signedDistance_rectangle_polynomial_tests ho hc hcenter ht₀ hI a b ha hb hab hMoment ev he

/-- A component containing the actual orbit shape also contains its
signed profile. -/
theorem rectangle_tests_of_shape_component {κ : Type*} [Finite κ]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (S : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (hS : IsPreconnected S)
    (J : κ → Ideal (DistancePolynomial (Fin 4))) (k : κ) (hJ : J k = q.signedDistanceIdeal)
    (hCover : ∀ p ∈ S, ∃! i, shapeSignedLengths p ∈ signedDistanceZeroSet (J i))
    (hAnchor : (q.x t₀, q.y t₀) ∈ S) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hRect : (rectangleX a, rectangleY b) ∈ S)
    (hMoment : inertia (rectangleX a) (rectangleY b) = q.moment t₀) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 :=
  q.rectangle_tests_of_shape_component_from_profile ho hc hcenter ht₀ hI S hS J k hJ hCover
    ⟨(q.x t₀, q.y t₀), hAnchor, rfl⟩ a b ha hb hab hRect hMoment

end

end SaariVerification.NewtonianTrajectory
