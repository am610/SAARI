import SaariVerification.FiniteAttachedTriangleDynamics
import SaariVerification.FiniteClosedPathOrders
import SaariVerification.MonomialTimeResonantTerm

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 3900 in
set_option maxHeartbeats 11400000 in
/-- In a subcritical attached triangle with common inner orders
and cancellation of the first attachment force, the attachment
order lies strictly between one half and two thirds of the inner order. -/
theorem closed_attached_small_uniform_order_bounds
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (s d : ℤ) (hd : 0 < d) (hds : d < s)
    (a : K) (ha : a ≠ 0) (X Y E H : Fin 3 → K⸨X⸩) (W : Fin 4 → K⸨X⸩)
    (x y : Fin 3 → K) (w : Fin 4 → K)
    (hx₂ : x 2 ≠ 0) (hy₂ : y 2 ≠ 0) (hw₃ : w 3 ≠ 0)
    (hX₀ : LaurentTermAt (X 0) 0 (x 0)) (hX₁ : LaurentTermAt (X 1) 0 (x 1))
    (hX₂ : LaurentTermAt (X 2) (2 * d) (x 2))
    (hY₀ : LaurentTermAt (Y 0) (2 * s) (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * s) (y 1))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2))
    (hW₀ : LaurentTermAt (W 0) (-3 * s) (w 0)) (hW₁ : LaurentTermAt (W 1) (-3 * s) (w 1))
    (hW₂ : LaurentTermAt (W 2) (-3 * s) (w 2)) (hW₃ : LaurentTermAt (W 3) (-3 * d) (w 3))
    (hE : LaurentTermAt (E 2) 0 ((E 2).coeff 0)) (hH : LaurentTermAt (H 0) 0 ((H 0).coeff 0))
    (hCancel : x 0 * w 0 + x 1 * w 1 = 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * s)) * HahnSeries.C a) (0 : Derivation k K K)
    D (D (X 2)) = attachedTriangleRelativeForce X W 2 + E 2 →
    D (D (Y 0)) = attachedTriangleRelativeForce Y W 0 + H 0 →
    s < 2 * d ∧ 3 * d < 2 * s := by
  intro t D hFX hFY
  have hs : 0 < s := hd.trans hds
  have hXW₀ : LaurentTermAt (X 0 * W 0) (-3 * s) (x 0 * w 0) := by
    simpa only [zero_add] using hX₀.mul hW₀
  have hXW₁ : LaurentTermAt (X 1 * W 1) (-3 * s) (x 1 * w 1) := by
    simpa only [zero_add] using hX₁.mul hW₁
  have hXW₂ : LaurentTermAt (X 2 * W 3) (-d) (x 2 * w 3) := by
    convert hX₂.mul hW₃ using 1
    omega
  have hBound : LaurentTermAt (D (D (X 2))) (-3 * s) 0 := by
    rw [hFX]
    change LaurentTermAt (-X 0 * W 0 - X 1 * W 1 - 2 * X 2 * W 3 + E 2) _ _
    have hEq : -X 0 * W 0 - X 1 * W 1 - 2 * X 2 * W 3 + E 2 =
        -(X 0 * W 0 + X 1 * W 1) + (-2 * (X 2 * W 3)) + E 2 := by ring
    rw [hEq]
    have h := (((hXW₀.add hXW₁).neg.add (hXW₂.neg_two_mul.earlier (by omega))).add (hE.earlier (by omega)))
    simpa only [hCancel, neg_zero, add_zero] using h
  have hDX := hX₂.monomial_time_acceleration (k := k) (2 * s) a
  change LaurentTermAt (D (D (X 2))) (2 * d - 2 * (2 * s))
    (a ^ 2 * ((2 * d : ℤ) : K) * (((2 * d : ℤ) : K) - ((2 * s : ℤ) : K)) * x 2) at hDX
  have hDXNZ : a ^ 2 * ((2 * d : ℤ) : K) * (((2 * d : ℤ) : K) - ((2 * s : ℤ) : K)) * x 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr (by omega)))
      (sub_ne_zero.mpr (Int.cast_injective.ne (by omega)))) hx₂
  have hLess := hBound.strict_of_zero (hDX.ne_zero hDXNZ)
  rw [hDX.order_eq hDXNZ] at hLess
  refine ⟨by omega, ?_⟩
  apply lt_of_not_ge
  intro hGe
  have hY00 : LaurentTermAt (Y 0 * W 0) (-s) (y 0 * w 0) := by convert hY₀.mul hW₀ using 1; omega
  have hY11 : LaurentTermAt (Y 1 * W 1) (-s) (y 1 * w 1) := by convert hY₁.mul hW₁ using 1; omega
  have hY01 : LaurentTermAt ((Y 1 - Y 0) * W 2) (-s) ((y 1 - y 0) * w 2) := by
    convert (hY₁.sub hY₀).mul hW₂ using 1
    omega
  have hYAtt : LaurentTermAt (Y 2 * W 3) (-3 * d) (y 2 * w 3) := by
    simpa only [zero_add] using hY₂.mul hW₃
  have hFY' : LaurentTermAt (D (D (Y 0))) (-3 * d) (-(y 2 * w 3)) := by
    rw [hFY]
    change LaurentTermAt (-2 * Y 0 * W 0 - Y 1 * W 1 + (Y 1 - Y 0) * W 2 - Y 2 * W 3 + H 0) _ _
    rw [mul_assoc (-2 : K⸨X⸩)]
    have he : -3 * d < -s := by omega
    have h := ((((hY00.neg_two_mul.earlier he).sub (hY11.earlier he)).add (hY01.earlier he)).sub hYAtt).add
      (hH.earlier (by omega))
    simpa only [sub_zero, add_zero, zero_sub] using h
  have hDY : LaurentTermAt (D (D (Y 0))) (-2 * s) 0 := by
    have h := hY₀.monomial_time_acceleration (k := k) (2 * s) a
    simpa only [show 2 * s - 2 * (2 * s) = -2 * s by omega, sub_self, mul_zero, zero_mul] using h
  have hD := hDY.strict_of_zero (hFY'.ne_zero (neg_ne_zero.mpr (mul_ne_zero hy₂ hw₃)))
  rw [hFY'.order_eq (neg_ne_zero.mpr (mul_ne_zero hy₂ hw₃))] at hD
  omega

end

end SaariVerification
