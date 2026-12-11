import SaariVerification.DifferentialPolynomials

/-!
The normalized exterior reciprocals are expressible in their
individual square-root classes even when constant coefficients
have no square roots in the constant field.
-/
namespace SaariVerification

private theorem derivation_eq_zero_of_square {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (s : F) (hs : s ≠ 0) (h : D (s ^ 2) = 0) : D s = 0 := by
  have hMul : 2 * s * D s = 0 := by
    simpa only [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
      using h
  exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero (by norm_num) hs)

/-- Two square roots of proportional radicands have a constant ratio
    when the proportionality coefficients are constant. -/
theorem derivation_zero_of_proportional_square_quotient {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (r s a b p : F) (hr : r ≠ 0) (hs : s ≠ 0) (hp : p ≠ 0)
    (hDr : D a = 0) (hDs : D b = 0)
    (hR : r ^ 2 = a * p) (hS : s ^ 2 = b * p) :
    D (r / s) = 0 := by
  apply derivation_eq_zero_of_square D _ (div_ne_zero hr hs)
  rw [div_pow, hR, hS, mul_div_mul_right _ _ hp, D.leibniz_div_const _ _ hDs, hDr, smul_zero]

set_option maxHeartbeats 2600000 in
/-- The two single-factor reciprocal terms contribute to the opposite
    square-root classes after normalization by the cube of the leading
    length. Their common coefficient is a nonzero derivation constant. -/
theorem adjacent_weighted_single_reciprocal_terms {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (x a b c β s t : F)
    (hx : x ≠ 0) (hx₁ : x - 1 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hDa : D a = 0) (hDb : D b = 0) (hDc : D c = 0)
    (hβ : β ^ 2 = c * (x * (x - 1))) (hs : s ^ 2 = a * x) (ht : t ^ 2 = b * (x - 1)) :
    ∃ γ : F, D γ = 0 ∧ γ ≠ 0 ∧ β = γ * (s * t) ∧
      β ^ 3 / t = (γ ^ 3 * a * b) * ((x - 1) * x * s) ∧
      β ^ 3 / s = (γ ^ 3 * a * b) * (x * (x - 1) * t) := by
  have hp : x * (x - 1) ≠ 0 := mul_ne_zero hx hx₁
  have hβ₀ : β ≠ 0 := by
    intro h
    exact (mul_ne_zero hc hp) (by simpa [h] using hβ.symm)
  have hs₀ : s ≠ 0 := by
    intro h
    exact (mul_ne_zero ha hx) (by simpa [h] using hs.symm)
  have ht₀ : t ≠ 0 := by
    intro h
    exact (mul_ne_zero hb hx₁) (by simpa [h] using ht.symm)
  let γ := β / (s * t)
  have hγ : γ ≠ 0 := div_ne_zero hβ₀ (mul_ne_zero hs₀ ht₀)
  have hP : (s * t) ^ 2 = (a * b) * (x * (x - 1)) := by
    rw [mul_pow, hs, ht]
    ring
  have hDprod : D (a * b) = 0 := by rw [D.leibniz, hDa, hDb, smul_zero, smul_zero, add_zero]
  have hDγ : D γ = 0 :=
    derivation_zero_of_proportional_square_quotient D β (s * t) c (a * b) _
      hβ₀ (mul_ne_zero hs₀ ht₀) hp hDc hDprod hβ hP
  have hForm : β = γ * (s * t) := (div_mul_cancel₀ β (mul_ne_zero hs₀ ht₀)).symm
  refine ⟨γ, hDγ, hγ, hForm, ?_, ?_⟩
  · rw [hForm, mul_pow, mul_pow]
    have hs₃ : s ^ 3 = (a * x) * s := by rw [← hs, pow_succ]
    rw [hs₃, pow_succ t 2, ht]
    field_simp [ht₀]
    ring
  · rw [hForm, mul_pow, mul_pow]
    have ht₃ : t ^ 3 = (b * (x - 1)) * t := by rw [← ht, pow_succ]
    rw [ht₃, pow_succ s 2, hs]
    field_simp [hs₀]
    ring

/-- A reciprocal with a constant square contributes only to the
    product square-root class after weighting. A reciprocal with a square
    proportional to the product radicand contributes a rational term. -/
theorem adjacent_weighted_other_reciprocal_terms {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (p a b γ β v r : F)
    (hp : p ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0)
    (hDa : D a = 0) (hDb : D b = 0) (hDγ : D γ = 0)
    (hβ : β = γ * v) (hV : v ^ 2 = a * p) :
    (r ^ 2 = b → ∃ q, D q = 0 ∧ β ^ 3 / r = q * p * v) ∧
    (r ^ 2 = b * p → ∃ q, D q = 0 ∧ β ^ 3 / r = q * p) := by
  have hCube : D (γ ^ 3 * a) = 0 := by
    simp only [D.leibniz, D.leibniz_pow, hDa, hDγ, smul_zero, nsmul_zero, add_zero]
  constructor
  · intro hR
    have hDr : D r = 0 := derivation_eq_zero_of_square D r hr (hR.symm ▸ hDb)
    refine ⟨γ ^ 3 * a / r, ?_, ?_⟩
    · rw [D.leibniz_div_const _ _ hDr, hCube, smul_zero]
    · rw [hβ, mul_pow, pow_succ v 2, hV]
      ring
  · intro hR
    let w := r / v
    have hw : w ≠ 0 := div_ne_zero hr hv
    have hDw : D w = 0 :=
      derivation_zero_of_proportional_square_quotient D r v b a p hr hv hp hDb hDa hR hV
    have hForm : r = w * v := (div_mul_cancel₀ _ hv).symm
    refine ⟨γ ^ 3 * a / w, ?_, ?_⟩
    · rw [D.leibniz_div_const _ _ hDw, hCube, smul_zero]
    · rw [hβ, mul_pow, hForm, pow_succ v 2, hV]
      field_simp [hw, hv]
      ring

end SaariVerification
