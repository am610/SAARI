import SaariVerification.FiniteAlternatingPathInfinityTerms

/-!
The critical attached-triangle equations on a Laurent chart at a
pole of the affine triangle coordinate.
-/

namespace SaariVerification

open LaurentTermAt
open scoped LaurentSeries

noncomputable section
set_option maxHeartbeats 2000000

/-- The critical attached-triangle system in a single Laurent field. -/
structure CriticalAttachedTriangleLaurentData (K : Type*) [Field K] where
  factor : K⸨X⸩
  p : K⸨X⸩
  q : K⸨X⸩
  a : K⸨X⸩
  b : K⸨X⸩
  z : K⸨X⸩
  u : K⸨X⸩
  v : K⸨X⸩
  σ : K⸨X⸩
  τ : K⸨X⸩
  N : ℤ
  P : K
  W : K
  positive : 0 < N
  factor_ne : factor.leadingCoeff ≠ 0
  parameter_ne : P ≠ 0
  attachment_ne : W ≠ 0
  factor_term : LaurentTermAt factor N factor.leadingCoeff
  p_term : LaurentTermAt p (-N) P
  q_term : LaurentTermAt q (-N) (-P)
  gap_term : LaurentTermAt (q - p) (-N) (-2 * P)
  gap_affine : pathLaurentDerivative factor (pathLaurentDerivative factor (q - p)) = 0
  u_ne : u ≠ 0
  v_ne : v ≠ 0
  diagonal_ne : σ ≠ 0
  attach_ne : τ ≠ 0
  u_square : u ^ 2 = p * a
  v_square : v ^ 2 = q * b
  diagonal_square : σ ^ 2 = (q - p) * (b - a)
  attach_square : τ ^ 2 = algebraMap K K⸨X⸩ W * z
  potential : u⁻¹ + v⁻¹ + σ⁻¹ + τ⁻¹ = 0
  force_a : pathLaurentDerivative factor (pathLaurentDerivative factor a) =
    -algebraMap K K⸨X⸩ W * τ⁻¹ ^ 3
  force_b : pathLaurentDerivative factor (pathLaurentDerivative factor b) =
    -algebraMap K K⸨X⸩ W * τ⁻¹ ^ 3
  force_z : pathLaurentDerivative factor (pathLaurentDerivative factor z) =
    -p * u⁻¹ ^ 3 - q * v⁻¹ ^ 3

namespace CriticalAttachedTriangleLaurentData

variable {K : Type*} [Field K] [CharZero K] (S : CriticalAttachedTriangleLaurentData K)

/-- Exchanging the two free triangle vertices leaves the equations unchanged. -/
def swapped : CriticalAttachedTriangleLaurentData K where
  factor := S.factor
  p := S.q
  q := S.p
  a := S.b
  b := S.a
  z := S.z
  u := S.v
  v := S.u
  σ := S.σ
  τ := S.τ
  N := S.N
  P := -S.P
  W := S.W
  positive := S.positive
  factor_ne := S.factor_ne
  parameter_ne := neg_ne_zero.mpr S.parameter_ne
  attachment_ne := S.attachment_ne
  factor_term := S.factor_term
  p_term := S.q_term
  q_term := by simpa only [neg_neg] using S.p_term
  gap_term := by
    have he := S.gap_term.neg
    rw [neg_sub, show -(-2 * S.P) = -2 * -S.P by ring] at he
    exact he
  gap_affine := by
    rw [← neg_sub, map_neg, map_neg, S.gap_affine, neg_zero]
  u_ne := S.v_ne
  v_ne := S.u_ne
  diagonal_ne := S.diagonal_ne
  attach_ne := S.attach_ne
  u_square := S.v_square
  v_square := S.u_square
  diagonal_square := by rw [S.diagonal_square]; ring
  attach_square := S.attach_square
  potential := by linear_combination S.potential
  force_a := S.force_b
  force_b := S.force_a
  force_z := by rw [S.force_z]; ring

omit [CharZero K] in
theorem a_ne : S.a ≠ 0 := by
  intro he
  exact pow_ne_zero 2 S.u_ne (S.u_square.trans (by rw [he, mul_zero]))

omit [CharZero K] in
theorem b_ne : S.b ≠ 0 := by
  intro he
  exact pow_ne_zero 2 S.v_ne (S.v_square.trans (by rw [he, mul_zero]))

omit [CharZero K] in
theorem difference_ne : S.b - S.a ≠ 0 := by
  intro he
  exact pow_ne_zero 2 S.diagonal_ne (S.diagonal_square.trans (by rw [he, mul_zero]))

omit [CharZero K] in
theorem z_ne : S.z ≠ 0 := by
  intro he
  exact pow_ne_zero 2 S.attach_ne (S.attach_square.trans (by rw [he, mul_zero]))

theorem difference_order : (S.b - S.a).order = 0 ∨ (S.b - S.a).order = -S.N := by
  let j := (S.b - S.a).order
  by_cases hz : j = 0
  · exact Or.inl hz
  by_cases ha : j = -S.N
  · exact Or.inr ha
  exfalso
  have hForce : pathLaurentDerivative S.factor (pathLaurentDerivative S.factor (S.b - S.a)) = 0 := by
    rw [map_sub, map_sub, S.force_a, S.force_b, sub_self]
  have ht := (of_series (S.b - S.a)).derivative_twice S.factor_term
  rw [hForce] at ht
  have hind : j + S.N ≠ 0 := by omega
  have hLead : (S.b - S.a).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.difference_ne
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
    (Int.cast_ne_zero.mpr hz)) (Int.cast_ne_zero.mpr hind)) hLead
  simpa only [HahnSeries.coeff_zero] using ht.coeff.symm

theorem u_order : 2 * S.u.order = -S.N + S.a.order := by
  have h := S.p_term.mul (of_series S.a)
  rw [← S.u_square] at h
  exact ((of_series S.u).sq.compare h (pow_ne_zero 2 (HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne))
    (mul_ne_zero S.parameter_ne (HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne))).1

theorem v_order : 2 * S.v.order = -S.N + S.b.order := by
  have h := S.q_term.mul (of_series S.b)
  rw [← S.v_square] at h
  exact ((of_series S.v).sq.compare h (pow_ne_zero 2 (HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne))
    (mul_ne_zero (neg_ne_zero.mpr S.parameter_ne) (HahnSeries.leadingCoeff_ne_iff.mpr S.b_ne))).1

theorem diagonal_order : 2 * S.σ.order = -S.N + (S.b - S.a).order := by
  have h := S.gap_term.mul (of_series (S.b - S.a))
  rw [← S.diagonal_square] at h
  exact ((of_series S.σ).sq.compare h (pow_ne_zero 2 (HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne))
    (mul_ne_zero (mul_ne_zero (by norm_num) S.parameter_ne)
      (HahnSeries.leadingCoeff_ne_iff.mpr S.difference_ne))).1

theorem attachment_order : 2 * S.τ.order = S.z.order := by
  have h := (const S.W).mul (of_series S.z)
  rw [← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, ← S.attach_square, zero_add] at h
  exact ((of_series S.τ).sq.compare h (pow_ne_zero 2 (HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne))
    (mul_ne_zero S.attachment_ne (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne))).1

/-- The three triangle small terms cannot all grow linearly. The
potential would give the attachment a nondecaying acceleration while
the triangle force on it vanishes at infinity. -/
theorem three_linear_growth_false (ha : S.a.order = -S.N) (hb : S.b.order = -S.N)
    (hDifference : (S.b - S.a).order = -S.N) : False := by
  have hN := S.positive
  have hu : S.u.order = -S.N := by have he := S.u_order; omega
  have hv : S.v.order = -S.N := by have he := S.v_order; omega
  have hσ : S.σ.order = -S.N := by have he := S.diagonal_order; omega
  have hlU := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hlV := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hlσ := HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne
  have hU := (of_series S.u).inv hlU
  have hV := (of_series S.v).inv hlV
  have hSig := (of_series S.σ).inv hlσ
  rw [hu, neg_neg] at hU
  rw [hv, neg_neg] at hV
  rw [hσ, neg_neg] at hSig
  have hPotential : LaurentTermAt S.τ⁻¹ S.N
      (-(S.u.leadingCoeff⁻¹ + S.v.leadingCoeff⁻¹ + S.σ.leadingCoeff⁻¹)) := by
    have h := ((hU.add hV).add hSig).neg
    have he : S.τ⁻¹ = -(S.u⁻¹ + S.v⁻¹ + S.σ⁻¹) := by linear_combination S.potential
    rwa [← he] at h
  have hTau : S.τ.order ≤ -S.N := by
    have h := hPotential.index_le (inv_ne_zero S.attach_ne)
    have hLead := HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne
    rw [((of_series S.τ).inv hLead).order_eq (inv_ne_zero hLead)] at h
    omega
  have hz : S.z.order ≤ -2 * S.N := by have he := S.attachment_order; omega
  have hForce := (S.p_term.neg.mul hU.cube).sub (S.q_term.mul hV.cube)
  rw [← S.force_z] at hForce
  have hDeriv := (of_series S.z).derivative_twice S.factor_term
  have hLead : S.factor.leadingCoeff ^ 2 * (S.z.order : K) *
      ((S.z.order + S.N : ℤ) : K) * S.z.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
      (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
      (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne)
  have hBound := hForce.index_le_of hDeriv hLead
  omega

end CriticalAttachedTriangleLaurentData

end

end SaariVerification
