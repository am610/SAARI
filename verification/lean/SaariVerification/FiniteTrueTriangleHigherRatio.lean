import SaariVerification.DifferentialPolynomials
import Mathlib.FieldTheory.RatFunc.Basic

namespace SaariVerification

open Polynomial

/-- Once the third derivative of the potential coefficient vanishes,
the ratio of the two leading products has a square root in the
rational parameter field, with the sign of the smaller square. -/
theorem finite_true_triangle_higher_ratio_square {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (x : F) (hx : D x = 1)
    (f : RatFunc (derivationConstantSubfield D) →ₐ[derivationConstantSubfield D] F)
    (hf : ∀ p : (derivationConstantSubfield D)[X],
      f (algebraMap _ (RatFunc (derivationConstantSubfield D)) p) = aeval x p)
    (E T : RatFunc (derivationConstantSubfield D)) (hE : E ≠ 0) (hT : T ≠ 0)
    (β γ : F) (hβ : β ^ 2 = f E) (hγ : γ ^ 2 = f (-T))
    (hThird : D (D (D (2 * β ^ 3 / γ))) = 0) : IsSquare (E / (-T)) := by
  let K := derivationConstantSubfield D
  let c := 2 * β ^ 3 / γ
  obtain ⟨p, hp⟩ := exists_polynomial_of_iterate_derivation_eq_zero D x hx 3 (a := c) hThird
  let a := algebraMap K[X] (RatFunc K) p
  have ha : f a = c := (hf p).trans hp
  have hE₀ : f E ≠ 0 := (map_ne_zero_iff f f.injective).mpr hE
  have hT₀ : f (-T) ≠ 0 := (map_ne_zero_iff f f.injective).mpr (neg_ne_zero.mpr hT)
  have hC : c ^ 2 = 4 * (f E) ^ 3 / f (-T) := by
    dsimp only [c]
    rw [div_pow, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, hβ, hγ]
    norm_num
  have hSquare : f E / f (-T) = (f a / (2 * f E)) ^ 2 := by
    rw [ha, div_pow, hC]
    let u := f E
    let v := f (-T)
    change u / v = (4 * u ^ 3 / v) / (2 * u) ^ 2
    have hu : u ≠ 0 := hE₀
    have hv : v ≠ 0 := hT₀
    apply (eq_div_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hu))).mpr
    rw [div_mul_eq_mul_div, div_left_inj' hv]
    ring
  refine ⟨a / (2 * E), f.injective ?_⟩
  simpa only [map_div₀, map_mul, map_ofNat, pow_two] using hSquare

end SaariVerification
