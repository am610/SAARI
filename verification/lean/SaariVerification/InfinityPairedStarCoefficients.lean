import SaariVerification.InfinityPairedEulerComparison
import SaariVerification.InfinityStarPositiveTriangle

namespace SaariVerification

open scoped LaurentSeries BigOperators

/-- The coefficient of the bounded squared length at the first
possible correction is determined by the polar reciprocal in its
complementary pair. -/
theorem complementary_square_first_correction
    {K : Type*} [Field K] {s v : K⸨X⸩} (m : ℤ) (hm : 0 < m)
    (a C : K) (hC : C ≠ 0) (hs : LaurentTermAt s m a)
    (hPair : s + v = HahnSeries.C C) :
    LaurentTermAt (v⁻¹ ^ 2 - HahnSeries.C (C⁻¹ ^ 2)) m (2 * a / C ^ 3) := by
  let U : K⸨X⸩ := HahnSeries.C C
  have hU : LaurentTermAt U 0 C := LaurentTermAt.const C
  have hV : LaurentTermAt v 0 C := by
    have hEq : v = U - s := by change s + v = U at hPair; rw [← hPair]; ring
    rw [hEq]
    simpa only [sub_zero] using hU.sub (hs.earlier hm)
  have hv0 : v ≠ 0 := hV.ne_zero hC
  have hU0 : U ≠ 0 := hU.ne_zero hC
  have hInv : U⁻¹ = HahnSeries.C C⁻¹ := map_inv₀ HahnSeries.C C |>.symm
  have hVinv := hV.inv hC
  rw [neg_zero] at hVinv
  have hUinv := hU.inv hC
  rw [neg_zero] at hUinv
  have hLinear : v⁻¹ - U⁻¹ = U⁻¹ * v⁻¹ * s := by
    field_simp
    change s + v = U at hPair
    rw [← hPair]
    ring
  have hSq : v⁻¹ ^ 2 - HahnSeries.C (C⁻¹ ^ 2) =
      (U⁻¹ * v⁻¹ * s) * (v⁻¹ + U⁻¹) := by
    rw [map_pow, ← hInv, ← hLinear]
    ring
  rw [hSq]
  have hLead := ((hUinv.mul hVinv).mul hs).mul (hVinv.add hUinv)
  simp only [zero_add, add_zero] at hLead
  convert hLead using 1
  field_simp
  ring

/-- A vanishing angular rate changes the acceleration only at the
sum of its order and the order of the circular coordinate. -/
theorem covariant_acceleration_correction_order
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (c u θ : K⸨X⸩) (a b g : K) (p m : ℤ) (hm : 0 ≤ m)
    (hc : LaurentTermAt c 0 a) (hu : LaurentTermAt u p b) (hθ : LaurentTermAt θ m g) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (v : K⸨X⸩) := D v + θ * v
    LaurentTermAt (P (P u) - D (D u)) (p + m) ((P (P u) - D (D u)).coeff (p + m)) := by
  intro D P
  have hEq : P (P u) - D (D u) = D (θ * u) + θ * D u + θ * (θ * u) := by
    simp only [P, map_add, mul_add]
    ring
  have h1 := (hθ.mul hu).derivative_over (k := k) hc
  have h2 := hθ.mul (hu.derivative_over (k := k) hc)
  rw [add_zero, add_comm m p] at h1
  rw [add_zero, add_comm m p] at h2
  have h3 := (hθ.mul (hθ.mul hu)).weaken (show p + m ≤ m + (m + p) by omega)
  rw [hEq]
  exact ⟨((h1.add h2).add h3).lower, rfl⟩

/-- A unique smaller pole forces a positive triangle eigenvalue
through the order-m exterior and interior inertia coefficients. -/
theorem mixed_pole_orders_false_of_inertia_coefficients
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (C : Fin 3 → ℝ) (hC : ∀ i, 0 < C i) (j : Fin 3)
    (p m : ℤ) (hm : 0 < m) (a s : K) (hs : s ≠ 0)
    (x : Fin 3 → K) (hX : x ≠ 0) (hCenter : ∑ i, x i = 0)
    (hForce : ∀ i, triangleWeightedForce
      (fun j => algebraMap ℂ K ((C j ^ 3 : ℝ) : ℂ)) x i = (((2 * p : ℤ) : K) * a) ^ 2 * x i)
    (hComparison : ((m : K) * a) ^ 2 *
      ((2 : K) * s / (3 * algebraMap ℂ K ((C j ^ 3 : ℝ) : ℂ))) = s) : False := by
  let f : ℝ →+* K := (algebraMap ℂ K).comp Complex.ofRealHom
  let b : ℝ := (3 * C j ^ 3) / (2 * (m : ℝ) ^ 2)
  have hM : (m : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hm)
  have hC₀ : f (C j) ≠ 0 :=
    (map_ne_zero_iff f f.injective).mpr (ne_of_gt (hC j))
  have hMap : f b = (3 * f (C j) ^ 3) / (2 * (m : K) ^ 2) := by
    simp only [b, map_div₀, map_mul, map_pow, map_ofNat, map_intCast]
  have hA : a ^ 2 = f b := by
    rw [hMap]
    have h := hComparison
    change ((m : K) * a) ^ 2 * ((2 : K) * s / (3 * f (C j ^ 3))) = s at h
    rw [map_pow] at h
    field_simp [hC₀, hM] at h ⊢
    apply mul_left_cancel₀ hs
    linear_combination h
  let e : ℝ := ((2 * p : ℤ) : ℝ) ^ 2 * b
  have hB : 0 ≤ b := by
    have hc := hC j
    positivity
  have he : 0 ≤ e := mul_nonneg (sq_nonneg _) hB
  have hE : (((2 * p : ℤ) : K) * a) ^ 2 = f e := by
    rw [mul_pow, hA]
    simp only [e, map_mul, map_pow, map_intCast]
  apply hX (triangle_force_nonnegative_eigenvalue_eq_zero (fun i => C i ^ 3)
    (fun i => pow_pos (hC i) 3) e he x hCenter _)
  intro i
  rw [hForce i, hE]
  rfl

/-- The leading signed polar lengths sum to zero when their squares
and their reciprocals both sum to zero. -/
theorem signed_star_residue_sum_zero {K : Type*} [Field K]
    (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0)
    (hSq : ∑ i, a i ^ 2 = 0) (hInv : ∑ i, (a i)⁻¹ = 0) :
    ∑ i, a i = 0 := by
  simp only [Fin.sum_univ_three] at hSq hInv ⊢
  have hCross : a 0 * a 1 + a 0 * a 2 + a 1 * a 2 = 0 := by
    field_simp [ha 0, ha 1, ha 2] at hInv
    linear_combination hInv
  have h : (a 0 + a 1 + a 2) ^ 2 = 0 := by linear_combination hSq + 2 * hCross
  exact pow_eq_zero h

end SaariVerification
