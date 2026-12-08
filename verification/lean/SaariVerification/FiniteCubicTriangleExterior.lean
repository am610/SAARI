import SaariVerification.FiniteTriangleCriticalShape
import SaariVerification.FiniteBoundaryGraph
import SaariVerification.SignedReciprocalPole

namespace SaariVerification

noncomputable section

open Polynomial
open scoped BigOperators

private theorem value_in_ground_field_of_isIntegral {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] {x : F} (hx : IsIntegral k x) : x ∈ (algebraMap k F).range := by
  have hDegree := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx)
  have hLeading : (minpoly k x).leadingCoeff = 1 := minpoly.monic hx
  have hEval : aeval x (minpoly k x) = 0 := minpoly.aeval k x
  rw [eq_X_add_C_of_degree_eq_one hDegree, hLeading, C_1, one_mul, map_add, aeval_X, aeval_C] at hEval
  exact ⟨-(minpoly k x).coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hEval).symm⟩

set_option maxHeartbeats 7800000 in
/-- For the cubic-root collision profile, a constant regular exterior
potential and nonzero inertia force all three exterior signed lengths to
be constant on the residue field. -/
theorem finite_cubic_triangle_exterior_lengths_constant {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [CharZero F] [Algebra k F]
    (x r : Fin 3 → F) (hx : ∀ i, x i ≠ 0) (hDistinct : Function.Injective x)
    (hCenter : (∑ i, x i) = 0) (hNull : (∑ i, x i ^ 2) = 0) (hr : ∀ i, r i ≠ 0)
    (a b : F) (I U : k) (hI : I ≠ 0) (hInertia : a * b = algebraMap k F I)
    (hSquare : ∀ i, r i ^ 2 = (a - x i) * b) (hPotential : (∑ i, (r i)⁻¹) = algebraMap k F U) :
    ∀ i, r i ∈ (algebraMap k F).range := by
  classical
  have hSum : x 0 + x 1 + x 2 = 0 := by simpa only [Fin.sum_univ_three] using hCenter
  have hNull' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by simpa only [Fin.sum_univ_three] using hNull
  have hSym : x 0 * x 1 + x 1 * x 2 + x 2 * x 0 = 0 := by
    have he : 2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) = 0 := by
      linear_combination (x 0 + x 1 + x 2) * hSum - hNull'
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hRecip : (∑ i, (x i)⁻¹) = 0 := by
    rw [Fin.sum_univ_three]
    field_simp [hx 0, hx 1, hx 2]
    linear_combination hSym
  have hCube := triangle_signed_lengths_cubes_eq x hx hRecip hNull
  have hRatio (i : Fin 3) : x i / x 0 ∈ (algebraMap k F).range := by
    have h : (x i / x 0) ^ 3 = 1 := by
      rw [div_pow, hCube i, hCube 0, div_self (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2))]
    have hInt : IsIntegral k ((x i / x 0) ^ 3) := by rw [h]; exact isIntegral_one
    exact value_in_ground_field_of_isIntegral (IsIntegral.of_pow (n := 3) (by decide) hInt)
  choose c hc using hRatio
  have hX (i : Fin 3) : x i = algebraMap k F (c i) * x 0 := by rw [hc i, div_mul_cancel₀ _ (hx 0)]
  have hC : Function.Injective c := by
    intro i j he
    apply hDistinct
    rw [hX i, hX j, he]
  have hc₀ : c 0 = 1 := (algebraMap k F).injective (by rw [hc 0, div_self (hx 0), map_one])
  let τ := x 0 * b
  let p (i : Fin 3) : k[X] := C I - C (c i) * X
  have hP (i : Fin 3) : r i ^ 2 = aeval τ (p i) := by
    simp only [p, map_sub, map_mul, aeval_C, aeval_X]
    rw [hSquare i, sub_mul, hInertia, hX i, mul_assoc]
  have hτ : τ ∈ (algebraMap k F).range := by
    by_contra hNonconst
    have hTrans : Transcendental k τ := fun he => hNonconst (value_in_ground_field_of_isIntegral he.isIntegral)
    have hInject : Function.Injective (aeval τ : k[X] →ₐ[k] F) := transcendental_iff_injective.mp hTrans
    have hZero : (p 0).eval I = 0 := by simp [p, hc₀]
    have hOther (e : Fin 3) (he : e ≠ 0) : (p e).eval I ≠ 0 := by
      have hne : c e ≠ 1 := fun h => he (hC (h.trans hc₀.symm))
      simp only [p, eval_sub, eval_C, eval_mul, eval_X]
      rw [show I - c e * I = (1 - c e) * I by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hne.symm) hI
    apply signed_reciprocal_sum_not_polynomial τ hInject r hr p hP I 0 hZero hOther (C U)
    rw [hPotential, aeval_C]
  obtain ⟨d, hd⟩ := hτ
  intro i
  apply in_groundField_of_square_in_groundField
  refine ⟨I - c i * d, ?_⟩
  simp only [map_sub, map_mul, hd, hP, p, aeval_C, aeval_X]

end

end SaariVerification
