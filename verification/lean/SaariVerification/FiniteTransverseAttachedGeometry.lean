import SaariVerification.FiniteAttachedTriangleForce
import SaariVerification.FiniteBoundaryGraph

namespace SaariVerification

open Polynomial

/-- Varying exterior lengths on a finite attached triangle require a
varying ratio of the two large triangle differences. -/
theorem attached_triangle_ratio_not_ground_of_exterior_variation {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (p q w e₀ e₁ : F) (hQ : q ≠ 0) (I : k) (hI : I ≠ 0) (hFour : (4 : k) ≠ 0)
    (hMoment : w * (p + q) = algebraMap k F (-4 * I))
    (hE₀ : e₀ ^ 2 = -p * w) (hE₁ : e₁ ^ 2 = -q * w)
    (hMove : e₀ ∉ (algebraMap k F).range ∨ e₁ ∉ (algebraMap k F).range) :
    p / q ∉ (algebraMap k F).range := by
  rintro ⟨c, hc⟩
  let f := algebraMap k F
  have hp : p = f c * q := (div_eq_iff hQ).mp hc.symm
  have hProduct : f (c + 1) * (q * w) = f (-4 * I) := by
    rw [← hMoment, hp, map_add, map_one]
    ring
  have hDen : f (c + 1) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hProduct
    exact (map_ne_zero f).mpr (mul_ne_zero (neg_ne_zero.mpr hFour) hI) hProduct.symm
  have hConst : q * w = f ((-4 * I) / (c + 1)) := by
    rw [map_div₀]
    exact (eq_div_iff hDen).mpr ((mul_comm _ _).trans hProduct)
  have hE₀' : e₀ ^ 2 = f (-c * ((-4 * I) / (c + 1))) := by
    rw [hE₀, hp, neg_mul, mul_assoc, hConst, map_mul f (-c), map_neg, neg_mul]
    ring
  have hE₁' : e₁ ^ 2 = f (-((-4 * I) / (c + 1))) := by
    rw [hE₁, neg_mul, hConst, map_neg]
  exact hMove.elim
    (fun h => h (in_groundField_of_square_in_groundField ⟨_, hE₀'.symm⟩))
    (fun h => h (in_groundField_of_square_in_groundField ⟨_, hE₁'.symm⟩))

set_option maxHeartbeats 4500000 in
/-- At common triangle order, variation of the large-coordinate ratio
rules out cancellation of the leading internal force on the attached vertex. -/
theorem attached_triangle_internal_plus_force_ne_zero_of_nonconstant_ratio {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (p q A B b₁ b₂ b₃ : F)
    (hQ : q ≠ 0) (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0) (h₃ : b₃ ≠ 0)
    (hSq₁ : b₁ ^ 2 = p * A) (hSq₂ : b₂ ^ 2 = q * B)
    (hSq₃ : b₃ ^ 2 = (q - p) * (B - A))
    (hPot : b₁⁻¹ + b₂⁻¹ + b₃⁻¹ = 0)
    (hVar : p / q ∉ (algebraMap k F).range) :
    p * b₁⁻¹ ^ 3 + q * b₂⁻¹ ^ 3 ≠ 0 := by
  intro hForce
  let r := b₂⁻¹ / b₁⁻¹
  obtain ⟨hRatio, hRoot⟩ := attached_triangle_zero_internal_plus_force_ratio
    p q A B b₁ b₂ b₃ hQ h₁ h₂ h₃ hSq₁ hSq₂ hSq₃ hPot hForce
  let P : k[X] := (1 + X) ^ 3 * (1 + X ^ 3) - X ^ 3
  have hP : P ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0 : k)) h
    simp [P] at he
  have hEval : aeval r P = 0 := by
    have h : (1 + r) ^ 3 * (1 + r ^ 3) = r ^ 3 := hRoot
    simp only [P, map_mul, map_sub, map_add, map_pow, map_one, aeval_X, h, sub_self]
  have hAlg : IsAlgebraic k r := ⟨P, hP, hEval⟩
  let E := IntermediateField.adjoin k ({r} : Set F)
  letI : Algebra.IsAlgebraic k E := IntermediateField.isAlgebraic_adjoin_simple hAlg.isIntegral
  have he : E = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E
  have hr : r ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton r)
  rw [he] at hr
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hr
  exact hVar ⟨-(c ^ 3), by rw [map_neg, map_pow, hc]; exact hRatio.symm⟩

end SaariVerification
