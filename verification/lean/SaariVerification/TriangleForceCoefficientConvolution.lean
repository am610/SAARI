import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.PowerSeriesInverseSquareRecurrence

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- The finite convolution commutes with specialization of coefficients. -/
theorem map_powerSeriesConvolutionCoeff {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p q : ℕ → R) (j : ℕ) : f (powerSeriesConvolutionCoeff p q j) =
      powerSeriesConvolutionCoeff (f ∘ p) (f ∘ q) j := by
  simp only [powerSeriesConvolutionCoeff, map_sum, map_mul, Function.comp_apply]

/-- The reciprocal cube coefficient is computed by two finite convolutions. -/
theorem powerSeries_coeff_cube_eq_convolution {K : Type*} [Field K] (u : K⟦X⟧) (j : ℕ) :
    let r (i : ℕ) := coeff K i u
    coeff K j (u ^ 3) = powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff r r) r j := by
  intro r
  rw [show u ^ 3 = (u * u) * u by ring, powerSeries_coeff_eq_convolution]
  have h : (fun i => coeff K i (u * u)) = powerSeriesConvolutionCoeff r r :=
    funext (powerSeries_coeff_eq_convolution u u)
  rw [h]

set_option maxHeartbeats 5000000 in
/-- The coefficient of the triangular Newtonian force is the
convolution of position and edge-weight coefficients. -/
theorem triangle_weighted_force_coeff_convolution {K : Type*} [Field K]
    (w p : Fin 3 → K⟦X⟧) (i : Fin 3) (j : ℕ) :
    coeff K j (triangleWeightedForce w p i) =
      ∑ k ∈ Finset.range (j + 1), triangleWeightedForce (fun l => coeff K (j - k) (w l))
        (fun l => coeff K k (p l)) i := by
  have h (a b c d e : Fin 3) :
      coeff K j ((p a - p c) * w d + (p b - p c) * w e) =
        ∑ k ∈ Finset.range (j + 1), ((coeff K k (p a) - coeff K k (p c)) * coeff K (j - k) (w d) +
          (coeff K k (p b) - coeff K k (p c)) * coeff K (j - k) (w e)) := by
    rw [map_add, powerSeries_coeff_eq_convolution, powerSeries_coeff_eq_convolution]
    simp only [powerSeriesConvolutionCoeff, map_sub, Finset.sum_add_distrib]
  fin_cases i
  · exact h 1 2 0 0 2
  · exact h 0 2 1 0 1
  · exact h 1 0 2 1 2

end

end SaariVerification
