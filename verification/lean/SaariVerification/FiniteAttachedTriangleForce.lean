import SaariVerification.DifferentialPolynomials

/-!
If the internal large-column force vanishes on the attached body,
the signed leading length equations make the triangle shape constant.
-/

namespace SaariVerification

open Polynomial

private theorem attached_triangle_ratio_derivative_zero {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F) {r : F}
    (hRoot : (1 + r) ^ 3 * (1 + r ^ 3) = r ^ 3) : D r = 0 := by
  by_contra hMove
  let δ : Derivation k F F := (D r)⁻¹ • D
  have hRate : δ r = 1 := inv_mul_cancel₀ hMove
  let C := derivationConstantSubfield δ
  let f : C[X] →ₐ[C] F := aeval r
  let P : C[X] := (1 + X) ^ 3 * (1 + X ^ 3) - X ^ 3
  have hX : f X = r := aeval_X r
  have hP : f P = f 0 := by
    simp only [P, map_mul, map_sub, map_add, map_pow, map_one, map_zero, hX,
      hRoot, sub_self]
  have hZero := aeval_injective_over_derivation_constants δ r hRate hP
  have he := congrArg (Polynomial.eval (0 : C)) hZero
  simp [P] at he

set_option maxHeartbeats 4000000 in
/-- A zero internal force at the incident vertex fixes the large
coordinate ratio in terms of an algebraic reciprocal-length ratio. -/
theorem attached_triangle_zero_internal_plus_force_ratio {F : Type*} [Field F]
    (p q A B b₁ b₂ b₃ : F)
    (hQ : q ≠ 0) (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0) (h₃ : b₃ ≠ 0)
    (hSq₁ : b₁ ^ 2 = p * A) (hSq₂ : b₂ ^ 2 = q * B)
    (hSq₃ : b₃ ^ 2 = (q - p) * (B - A))
    (hPot : b₁⁻¹ + b₂⁻¹ + b₃⁻¹ = 0) (hForce : p * b₁⁻¹ ^ 3 + q * b₂⁻¹ ^ 3 = 0) :
    let r := b₂⁻¹ / b₁⁻¹
    p / q = -(r ^ 3) ∧ (1 + r) ^ 3 * (1 + r ^ 3) = r ^ 3 := by
  intro r
  let u := b₁⁻¹
  let v := b₂⁻¹
  have hu : u ≠ 0 := inv_ne_zero h₁
  have hv : v = u * r := by
    dsimp only [r]
    rw [← mul_div_assoc, mul_comm u v, mul_div_cancel_right₀ _ hu]
  change p * u ^ 3 + q * v ^ 3 = 0 at hForce
  rw [hv, mul_pow] at hForce
  have hPR : p = -(q * r ^ 3) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hu)
    linear_combination hForce
  have hThirdInv : b₃⁻¹ = -(u * (1 + r)) := by
    change u + v + b₃⁻¹ = 0 at hPot
    rw [hv] at hPot
    linear_combination hPot
  let A' := u ^ 2 * A
  let B' := u ^ 2 * B
  have hProd (x : F) (hx : x ≠ 0) : x⁻¹ ^ 2 * x ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  have hA : p * A' = 1 := by
    calc
      p * A' = u ^ 2 * (p * A) := by dsimp only [A']; ring
      _ = 1 := by rw [← hSq₁]; exact hProd b₁ h₁
  have hB : q * r ^ 2 * B' = 1 := by
    calc
      q * r ^ 2 * B' = (u * r) ^ 2 * (q * B) := by dsimp only [B']; ring
      _ = 1 := by rw [← hv, ← hSq₂]; exact hProd b₂ h₂
  have hC : (1 + r) ^ 2 * (q - p) * (B' - A') = 1 := by
    calc
      _ = (-(u * (1 + r))) ^ 2 * ((q - p) * (B - A)) := by dsimp only [A', B']; ring
      _ = 1 := by rw [← hThirdInv, ← hSq₃]; exact hProd b₃ h₃
  rw [hPR] at hA hC
  have hAB : q * r ^ 3 * (B' - A') = 1 + r := by linear_combination r * hB + hA
  have hRoot : (1 + r) ^ 3 * (1 + r ^ 3) = r ^ 3 := by
    calc
      _ = (1 + r) ^ 2 * (1 + r ^ 3) * (q * r ^ 3 * (B' - A')) := by rw [hAB]; ring
      _ = _ := by linear_combination r ^ 3 * hC
  have hRatio : p / q = -(r ^ 3) := by
    apply (div_eq_iff hQ).mpr
    rw [hPR]
    ring
  exact ⟨hRatio, hRoot⟩

/-- At equal orders in the attached triangle, a varying large-coordinate
ratio makes the internal force at the incident vertex nonzero. -/
theorem attached_triangle_internal_plus_force_ne_zero {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q A B b₁ b₂ b₃ : F)
    (hQ : q ≠ 0) (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0) (h₃ : b₃ ≠ 0)
    (hSq₁ : b₁ ^ 2 = p * A) (hSq₂ : b₂ ^ 2 = q * B)
    (hSq₃ : b₃ ^ 2 = (q - p) * (B - A))
    (hPot : b₁⁻¹ + b₂⁻¹ + b₃⁻¹ = 0)
    (hVariation : D (p / q) ≠ 0) :
    p * b₁⁻¹ ^ 3 + q * b₂⁻¹ ^ 3 ≠ 0 := by
  intro hForce
  obtain ⟨hRatio, hRoot⟩ := attached_triangle_zero_internal_plus_force_ratio
    p q A B b₁ b₂ b₃ hQ h₁ h₂ h₃ hSq₁ hSq₂ hSq₃ hPot hForce
  exact hVariation (by
    rw [hRatio, map_neg, D.leibniz_pow, attached_triangle_ratio_derivative_zero D hRoot,
      smul_zero, nsmul_zero, neg_zero])

end SaariVerification
