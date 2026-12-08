import SaariVerification.InfinityLaurentNewtonForce
import SaariVerification.TransverseAngularLaurent

namespace SaariVerification

open scoped LaurentSeries BigOperators

private def matchingColumn {R : Type*} [AddCommGroup R] (x : Fin 4 → R) : Fin 4 → R :=
  ![x 0 + x 1 + x 2 + x 3, x 0 - x 1 + x 2 - x 3,
    (x 0 - x 2) - (x 1 - x 3), (x 0 - x 2) + (x 1 - x 3)]

private theorem four_mul_sum_mul_eq_sum_matching_mul {R : Type*} [CommRing R]
    (x y : Fin 4 → R) :
    4 * (∑ i, x i * y i) = ∑ i, matchingColumn x i * matchingColumn y i := by
  simp only [Fin.sum_univ_four]
  change 4 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) =
    (x 0 + x 1 + x 2 + x 3) * (y 0 + y 1 + y 2 + y 3) +
    (x 0 - x 1 + x 2 - x 3) * (y 0 - y 1 + y 2 - y 3) +
    ((x 0 - x 2) - (x 1 - x 3)) * ((y 0 - y 2) - (y 1 - y 3)) +
    ((x 0 - x 2) + (x 1 - x 3)) * ((y 0 - y 2) + (y 1 - y 3))
  ring

private theorem matchingColumn_derivation {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (x : Fin 4 → R) (i : Fin 4) :
    matchingColumn (fun a => D (x a)) i = D (matchingColumn x i) := by
  fin_cases i <;> simp [matchingColumn, map_add, map_sub]

set_option maxHeartbeats 5000000 in
/-- At complementary maximal poles, if the other four lengths vanish
at the common positive order, the frame contribution to angular
momentum has no term at the negative time order. -/
theorem infinity_complementary_two_poles_angular_coeff_zero {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hj : j < 0) (hs : 0 < s)
    (hc : ∀ n < j, c.coeff n = 0) (X Y : Fin 4 → K⸨X⸩)
    (hX : ∀ i n, n < p → (X i).coeff n = 0)
    (hY : ∀ i n, n < p → (Y i).coeff n = 0)
    (hX02 : ∀ n < 2 * s - p, (X 0 - X 2).coeff n = 0)
    (hX13 : ∀ n < 2 * s - p, (X 1 - X 3).coeff n = 0)
    (hY03 : ∀ n < 2 * s - p, (Y 0 - Y 3).coeff n = 0)
    (hY12 : ∀ n < 2 * s - p, (Y 1 - Y 2).coeff n = 0)
    (hCenterX : ∑ i, X i = 0) (hCenterY : ∑ i, Y i = 0)
    (hI A : K) (hI₀ : hI ≠ 0)
    (hMoment : ∑ i, X i * Y i = HahnSeries.single 0 hI) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    (∑ i, (X i * (D (Y i) - ω * Y i) - (D (X i) + ω * X i) * Y i)) =
      HahnSeries.single 0 A → ω.coeff j = 0 := by
  intro D hAngular
  let B (f : K⸨X⸩) (n : ℤ) := ∀ l < n, f.coeff l = 0
  have hAdd {f g : K⸨X⸩} {n : ℤ} (hf : B f n) (hg : B g n) : B (f + g) n := by
    intro l hl
    rw [HahnSeries.coeff_add, hf l hl, hg l hl, add_zero]
  have hSub {f g : K⸨X⸩} {n : ℤ} (hf : B f n) (hg : B g n) : B (f - g) n := by
    intro l hl
    rw [HahnSeries.coeff_sub, hf l hl, hg l hl, sub_zero]
  have hD {f : K⸨X⸩} {n : ℤ} (hf : B f n) : B (D f) (n + j) := by
    have h := (transverse_laurent_velocity_coeff (k := k) (c := c) (s := -j)
      (by simpa only [neg_neg] using hc) hf).1
    simpa only [D, sub_neg_eq_add] using h
  have hX₁ : B (matchingColumn X 1) p := hSub (hAdd (hSub (hX 0) (hX 1)) (hX 2)) (hX 3)
  have hY₂ : B (matchingColumn Y 2) p := hSub (hSub (hY 0) (hY 2)) (hSub (hY 1) (hY 3))
  have hY₁ : B (matchingColumn Y 1) (2 * s - p) := by
    have he : matchingColumn Y 1 = (Y 0 - Y 3) - (Y 1 - Y 2) := by
      change Y 0 - Y 1 + Y 2 - Y 3 = _
      ring
    rw [he]
    exact hSub hY03 hY12
  have hX₂ : B (matchingColumn X 2) (2 * s - p) := hSub hX02 hX13
  have hX₃ : B (matchingColumn X 3) (2 * s - p) := hAdd hX02 hX13
  have hY₃ : B (matchingColumn Y 3) (2 * s - p) := by
    have he : matchingColumn Y 3 = (Y 0 - Y 3) + (Y 1 - Y 2) := by
      change (Y 0 - Y 2) + (Y 1 - Y 3) = _
      ring
    rw [he]
    exact hAdd hY03 hY12
  have hTerm (x y : K⸨X⸩) {a b : ℤ} (hx : B x a) (hy : B y b) (h : 0 < a + b) :
      (x * D y - D x * y).coeff j = 0 := by
    rw [HahnSeries.coeff_sub, (laurent_mul_coeffs_at_lower_bounds hx (hD hy)).1 j (by omega),
      (laurent_mul_coeffs_at_lower_bounds (hD hx) hy).1 j (by omega), sub_zero]
  have hCentered (x : Fin 4 → K⸨X⸩) (h : ∑ i, x i = 0) : matchingColumn x 0 = 0 := by
    rw [Fin.sum_univ_four] at h
    exact h
  let Q := ∑ i, (X i * D (Y i) - D (X i) * Y i)
  have hTransform : 4 * Q = ∑ i,
      (matchingColumn X i * D (matchingColumn Y i) - D (matchingColumn X i) * matchingColumn Y i) := by
    simp only [Q, Finset.sum_sub_distrib, mul_sub, four_mul_sum_mul_eq_sum_matching_mul,
      matchingColumn_derivation]
  have h4 : (4 : K⸨X⸩) = HahnSeries.single 0 4 := by
    simpa only [HahnSeries.C_apply] using (map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 4).symm
  have hCoeff := congrArg (fun f : K⸨X⸩ => f.coeff j) hTransform
  change (4 * Q).coeff j = _ at hCoeff
  rw [h4, HahnSeries.coeff_single_zero_mul, Fin.sum_univ_four] at hCoeff
  simp only [HahnSeries.coeff_add] at hCoeff
  rw [hCentered X hCenterX, hCentered Y hCenterY] at hCoeff
  simp only [zero_mul, mul_zero, sub_zero, HahnSeries.coeff_zero] at hCoeff
  rw [hTerm _ _ hX₁ hY₁ (by omega), hTerm _ _ hX₂ hY₂ (by omega),
    hTerm _ _ hX₃ hY₃ (by omega)] at hCoeff
  have hQ : Q.coeff j = 0 := (mul_eq_zero.mp (by simpa only [add_zero] using hCoeff)).resolve_left
    (by norm_num : (4 : K) ≠ 0)
  have hExpand : (∑ i, (X i * (D (Y i) - ω * Y i) - (D (X i) + ω * X i) * Y i)) =
      Q - (ω + ω) * HahnSeries.single 0 hI := by
    dsimp only [Q]
    rw [← hMoment, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hExpand] at hAngular
  have hAt := congrArg (fun f : K⸨X⸩ => f.coeff j) hAngular
  change (Q - (ω + ω) * HahnSeries.single 0 hI).coeff j = (HahnSeries.single 0 A).coeff j at hAt
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_add,
    HahnSeries.coeff_single_of_ne (ne_of_lt hj), hQ, zero_sub, neg_eq_zero] at hAt
  have hDouble := (mul_eq_zero.mp hAt).resolve_right hI₀
  exact (mul_eq_zero.mp (show (2 : K) * ω.coeff j = 0 by linear_combination hDouble)).resolve_left (by norm_num)

end SaariVerification
