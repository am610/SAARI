import SaariVerification.RectangleReflectionModes
import SaariVerification.RectangleTwoSquareRecurrence

namespace SaariVerification.NewtonianTrajectory

open MvPolynomial

/-- In the `P = 0` chart the reflections give independent sign changes
in the remaining checkerboard mode and the pair of linear modes. -/
theorem rectangle_zeroP_test_signs {K : Type*} [Field K] (a b d B C₀ Q : K) (n : ℕ)
    (h : eval (![B, C₀, 0, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) = 0) :
    let F := rectangleInertiaPolynomial a b d n
    eval (![-B, -C₀, 0, Q] : Fin 4 → K) F = 0 ∧
      eval (![B, C₀, 0, -Q] : Fin 4 → K) F = 0 ∧
      eval (![-B, -C₀, 0, -Q] : Fin 4 → K) F = 0 := by
  intro F
  obtain ⟨hx, hy⟩ := eval_rectangleInertiaPolynomial_reflections a b d B C₀ 0 Q n
  have h₁ : eval (![-B, -C₀, 0, Q] : Fin 4 → K) F = 0 := by simpa only [neg_zero, h] using hy
  have h₂ := (eval_rectangleInertiaPolynomial_reflections a b d (-B) (-C₀) 0 Q n).1
  simp only [neg_neg] at h₂
  exact ⟨h₁, h₂.trans h₁, hx.trans h⟩

namespace RectangleCertificate

/-- In a two-square algebra the constant coefficient is the average
of the four evaluations obtained from the independent root signs. -/
theorem twoSquare_constant_zero_of_four_evaluations {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (f : R →+* K) {p q : R} (v w : K) (hv : v ^ 2 = f p) (hw : w ^ 2 = f q)
    (z : TwoSquareRing p q)
    (hEval : ∀ v' w' : K, (v' = v ∨ v' = -v) → (w' = w ∨ w' = -w) →
      ∀ (hv' : v' ^ 2 = f p) (hw' : w' ^ 2 = f q),
        let e₁ := SquareExtension.lift f v' hv'
        SquareExtension.lift e₁ w' (show w' ^ 2 = e₁ (SquareExtension.C q) by simpa [e₁] using hw') z = 0) :
    f z.constant.constant = 0 := by
  have hNegV : (-v) ^ 2 = f p := by rw [neg_sq, hv]
  have hNegW : (-w) ^ 2 = f q := by rw [neg_sq, hw]
  have h₁ := hEval v w (Or.inl rfl) (Or.inl rfl) hv hw
  have h₂ := hEval (-v) w (Or.inr rfl) (Or.inl rfl) hNegV hw
  have h₃ := hEval v (-w) (Or.inl rfl) (Or.inr rfl) hv hNegW
  have h₄ := hEval (-v) (-w) (Or.inr rfl) (Or.inr rfl) hNegV hNegW
  simp only [SquareExtension.lift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h₁ h₂ h₃ h₄
  linear_combination (1 / 4 : K) * (h₁ + h₂ + h₃ + h₄)

end RectangleCertificate
end SaariVerification.NewtonianTrajectory
