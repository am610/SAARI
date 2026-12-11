import SaariVerification.Newtonian

namespace SaariVerification

open scoped Topology
open Filter

private noncomputable def edgeRadius (a b u v s : ℝ) : ℝ :=
  Real.sqrt ((a + s * u) ^ 2 + (b + s * v) ^ 2)

private noncomputable def unitShapeNormalization (k s : ℝ) : ℝ := Real.sqrt (1 + k * s ^ 2)

/-- The inverse distance along the unit-inertia normalization of a tangent line. -/
noncomputable def unitShapeInverseEdge (a b u v k s : ℝ) : ℝ :=
  unitShapeNormalization k s / edgeRadius a b u v s

/-- The second variation of the Newtonian potential contribution from one edge. -/
noncomputable def inverseEdgeSecondVariation (a b u v k : ℝ) : ℝ :=
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  k / r - (u ^ 2 + v ^ 2) / r ^ 3 + 3 * (a * u + b * v) ^ 2 / r ^ 5

private theorem edgeRadius_derivative (a b u v t : ℝ)
    (h : 0 < (a + t * u) ^ 2 + (b + t * v) ^ 2) :
    HasDerivAt (edgeRadius a b u v)
      (((a + t * u) * u + (b + t * v) * v) / edgeRadius a b u v t) t := by
  have hu := ((hasDerivAt_id t).mul_const u).const_add a
  have hv := ((hasDerivAt_id t).mul_const v).const_add b
  convert (((hu.pow 2).add (hv.pow 2)).sqrt h.ne') using 1
  norm_num only [edgeRadius, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, one_mul]
  field_simp [(Real.sqrt_pos.mpr h).ne']
  ring

private theorem unitShapeNormalization_derivative (k t : ℝ) (hk : 0 ≤ k) :
    HasDerivAt (unitShapeNormalization k) (k * t / unitShapeNormalization k t) t := by
  have hp : 0 < 1 + k * t ^ 2 := by positivity
  convert ((((hasDerivAt_id t).pow 2).const_mul k).const_add 1).sqrt hp.ne' using 1
  norm_num only [unitShapeNormalization, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  ring

theorem unitShapeInverseEdge_eventually_differentiableAt (a b u v k : ℝ) (hk : 0 ≤ k)
    (h : 0 < a ^ 2 + b ^ 2) : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (unitShapeInverseEdge a b u v k) t := by
  have hC : Continuous (fun t : ℝ => (a + t * u) ^ 2 + (b + t * v) ^ 2) := by fun_prop
  have h₀ : 0 < (a + (0 : ℝ) * u) ^ 2 + (b + (0 : ℝ) * v) ^ 2 := by simpa using h
  have hNear := (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).eventually_lt hC.continuousAt h₀
  filter_upwards [hNear] with t ht
  exact ((unitShapeNormalization_derivative k t hk).div (edgeRadius_derivative a b u v t ht)
    (Real.sqrt_pos.mpr ht).ne').differentiableAt

theorem unitShapeInverseEdge_secondDerivative (a b u v k : ℝ) (hk : 0 ≤ k) (h : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (deriv (unitShapeInverseEdge a b u v k)) (inverseEdgeSecondVariation a b u v k) 0 := by
  let R := edgeRadius a b u v
  let N := unitShapeNormalization k
  let M (s : ℝ) := (a + s * u) * u + (b + s * v) * v
  have hR (s : ℝ) (hs : 0 < (a + s * u) ^ 2 + (b + s * v) ^ 2) : 0 < R s :=
    Real.sqrt_pos.mpr hs
  have hN (s : ℝ) : 0 < N s := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 < (a + (0 : ℝ) * u) ^ 2 + (b + (0 : ℝ) * v) ^ 2 := by simpa using h
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, 0 < (a + s * u) ^ 2 + (b + s * v) ^ 2 := by
    have hC : Continuous (fun s : ℝ => (a + s * u) ^ 2 + (b + s * v) ^ 2) := by fun_prop
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).eventually_lt hC.continuousAt h0
  have hFormula : deriv (unitShapeInverseEdge a b u v k) =ᶠ[𝓝 (0 : ℝ)]
      fun s => k * s / (N s * R s) - N s * M s / R s ^ 3 := by
    filter_upwards [hNear] with s hs
    have hd := (unitShapeNormalization_derivative k s hk).div
      (edgeRadius_derivative a b u v s hs) (hR s hs).ne'
    apply HasDerivAt.deriv
    apply hd.congr_deriv
    change ((k * s / N s) * R s - N s * (M s / R s)) / R s ^ 2 =
      k * s / (N s * R s) - N s * M s / R s ^ 3
    field_simp [(hN s).ne', (hR s hs).ne']
    ring
  have hM : HasDerivAt M (u ^ 2 + v ^ 2) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const u).const_add a).mul_const u).add
      ((((hasDerivAt_id (0 : ℝ)).mul_const v).const_add b).mul_const v) using 1
  have hR₀ := edgeRadius_derivative a b u v 0 h0
  have hN₀ := unitShapeNormalization_derivative k 0 hk
  have hFirst := ((hasDerivAt_id (0 : ℝ)).const_mul k).div (hN₀.mul hR₀)
    (mul_ne_zero (hN 0).ne' (hR 0 h0).ne')
  have hSecond := (hN₀.mul hM).div (hR₀.pow 3) (pow_ne_zero 3 (hR 0 h0).ne')
  apply ((hFirst.sub hSecond).congr_of_eventuallyEq hFormula).congr_deriv
  simp only [id_eq, inverseEdgeSecondVariation, unitShapeNormalization, edgeRadius, M,
    mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one,
    one_mul, mul_one, zero_div, sub_zero, one_pow, zero_add]
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  change k * r / r ^ 2 - ((u ^ 2 + v ^ 2) * r ^ 3 -
    (a * u + b * v) * (3 * r ^ 2 * ((a * u + b * v) / r))) / (r ^ 3) ^ 2 =
    k / r - (u ^ 2 + v ^ 2) / r ^ 3 + 3 * (a * u + b * v) ^ 2 / r ^ 5
  have hr : 0 < r := Real.sqrt_pos.mpr h
  field_simp [hr.ne']
  ring

theorem inverseEdgeSecondVariation_add_quarterTurn (a b u v k : ℝ) (h : 0 < a ^ 2 + b ^ 2) :
    inverseEdgeSecondVariation a b u v k + inverseEdgeSecondVariation a b (-v) u k =
      let r := Real.sqrt (a ^ 2 + b ^ 2)
      2 * k / r + (u ^ 2 + v ^ 2) / r ^ 3 := by
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hr₂ : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt h.le
  change k / r - (u ^ 2 + v ^ 2) / r ^ 3 + 3 * (a * u + b * v) ^ 2 / r ^ 5 +
    (k / r - ((-v) ^ 2 + u ^ 2) / r ^ 3 + 3 * (a * -v + b * u) ^ 2 / r ^ 5) =
    2 * k / r + (u ^ 2 + v ^ 2) / r ^ 3
  calc
    _ = 2 * k / r - 2 * (u ^ 2 + v ^ 2) / r ^ 3 + 3 * (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) / r ^ 5 := by ring
    _ = _ := by
      rw [← hr₂]
      field_simp [hr.ne']
      ring

end SaariVerification
