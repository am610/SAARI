import SaariVerification.PositiveDistanceGramRealization
import SaariVerification.FixedInertiaShapeVariation

namespace SaariVerification

open scoped BigOperators

private def planarNormSquare (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
private def planarDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

private theorem planarNormSquare_nonneg (u : ℝ × ℝ) : 0 ≤ planarNormSquare u := by
  unfold planarNormSquare
  positivity

private theorem planar_covariance_bound (u v w : ℝ × ℝ) :
    (planarNormSquare u + planarNormSquare v + planarNormSquare w) ^ 2 ≤
      2 * (planarNormSquare u ^ 2 + planarNormSquare v ^ 2 + planarNormSquare w ^ 2 +
        2 * (planarDot u v ^ 2 + planarDot u w ^ 2 + planarDot v w ^ 2)) := by
  let A := u.1 ^ 2 + v.1 ^ 2 + w.1 ^ 2
  let B := u.2 ^ 2 + v.2 ^ 2 + w.2 ^ 2
  let C := u.1 * u.2 + v.1 * v.2 + w.1 * w.2
  have h : 2 * (planarNormSquare u ^ 2 + planarNormSquare v ^ 2 + planarNormSquare w ^ 2 +
      2 * (planarDot u v ^ 2 + planarDot u w ^ 2 + planarDot v w ^ 2)) -
      (planarNormSquare u + planarNormSquare v + planarNormSquare w) ^ 2 = (A - B) ^ 2 + 4 * C ^ 2 := by
    unfold planarNormSquare planarDot A B C
    ring
  linarith only [h, sq_nonneg (A - B), sq_nonneg C]

private def scalePlanar (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (c * u.1, c * u.2)

private theorem normSquare_scalePlanar (c : ℝ) (u : ℝ × ℝ) :
    planarNormSquare (scalePlanar c u) = c ^ 2 * planarNormSquare u := by
  unfold planarNormSquare scalePlanar
  ring

private theorem dot_scalePlanar (c d : ℝ) (u v : ℝ × ℝ) :
    planarDot (scalePlanar c u) (scalePlanar d v) = c * d * planarDot u v := by
  unfold planarDot scalePlanar
  ring

private theorem planar_weighted_dot_bound (u v w : ℝ × ℝ) :
    let a := planarNormSquare u
    let b := planarNormSquare v
    let c := planarNormSquare w
    3 * (a * b * c) ≤ 4 * (c * planarDot u v ^ 2 + b * planarDot u w ^ 2 + a * planarDot v w ^ 2) := by
  intro a b c
  have ha : 0 ≤ a := planarNormSquare_nonneg u
  have hb : 0 ≤ b := planarNormSquare_nonneg v
  have hc : 0 ≤ c := planarNormSquare_nonneg w
  let m := a * b * c
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg ha hb) hc
  by_cases hm0 : m = 0
  · change 3 * m ≤ _
    rw [hm0, mul_zero]
    positivity
  let r := Real.sqrt (b * c)
  let s := Real.sqrt (a * c)
  let t := Real.sqrt (a * b)
  have hr : r ^ 2 = b * c := Real.sq_sqrt (mul_nonneg hb hc)
  have hs : s ^ 2 = a * c := Real.sq_sqrt (mul_nonneg ha hc)
  have ht : t ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hU : planarNormSquare (scalePlanar r u) = m := by rw [normSquare_scalePlanar, hr]; change b * c * a = _; unfold m; ring
  have hV : planarNormSquare (scalePlanar s v) = m := by rw [normSquare_scalePlanar, hs]; change a * c * b = _; unfold m; ring
  have hW : planarNormSquare (scalePlanar t w) = m := by rw [normSquare_scalePlanar, ht]
  have hUV : planarDot (scalePlanar r u) (scalePlanar s v) ^ 2 = m * (c * planarDot u v ^ 2) := by
    rw [dot_scalePlanar, mul_pow, mul_pow, hr, hs]
    unfold m
    ring
  have hUW : planarDot (scalePlanar r u) (scalePlanar t w) ^ 2 = m * (b * planarDot u w ^ 2) := by
    rw [dot_scalePlanar, mul_pow, mul_pow, hr, ht]
    unfold m
    ring
  have hVW : planarDot (scalePlanar s v) (scalePlanar t w) ^ 2 = m * (a * planarDot v w ^ 2) := by
    rw [dot_scalePlanar, mul_pow, mul_pow, hs, ht]
    unfold m
    ring
  have h := planar_covariance_bound (scalePlanar r u) (scalePlanar s v) (scalePlanar t w)
  rw [hU, hV, hW, hUV, hUW, hVW] at h
  change 3 * m ≤ _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hm (Ne.symm hm0))
  nlinarith only [h]

private theorem schur_cube_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3 + c ^ 3) + 15 * (a * b * c) := by
  have hMin (p q r : ℝ) (hr : 0 ≤ r) (hp : r ≤ p) (hq : r ≤ q) :
      (p + q + r) ^ 3 ≤ 4 * (p ^ 3 + q ^ 3 + r ^ 3) + 15 * (p * q * r) := by
    have h₁ := mul_nonneg (sq_nonneg (p - q)) (show 0 ≤ p + q - r by linarith only [hr, hp, hq])
    have h₂ := mul_nonneg hr (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))
    nlinarith only [h₁, h₂]
  rcases le_total a b with hab | hab
  · rcases le_total a c with hac | hca
    · nlinarith only [hMin b c a ha hab hac]
    · exact hMin a b c hc hca (hca.trans hab)
  · rcases le_total b c with hbc | hcb
    · nlinarith only [hMin a c b hb hab hbc]
    · exact hMin a b c hc (hcb.trans hab) hcb

private theorem planar_distance_moments (u v w : ℝ × ℝ)
    (hI : planarNormSquare u + planarNormSquare v + planarNormSquare w = 1)
    (d : Fin 6 → ℝ)
    (hd : d = ![planarNormSquare v + planarNormSquare w + 2 * planarDot v w,
      planarNormSquare u + planarNormSquare w + 2 * planarDot u w,
      planarNormSquare u + planarNormSquare v + 2 * planarDot u v,
      planarNormSquare u + planarNormSquare v - 2 * planarDot u v,
      planarNormSquare u + planarNormSquare w - 2 * planarDot u w,
      planarNormSquare v + planarNormSquare w - 2 * planarDot v w]) :
    3 ≤ ∑ i, d i ^ 2 ∧ (∑ i, d i ^ 3) - 3 * (∑ i, d i ^ 2) ≤ -(13 / 2 : ℝ) := by
  let a := planarNormSquare u
  let b := planarNormSquare v
  let c := planarNormSquare w
  let p := planarDot u v
  let q := planarDot u w
  let r := planarDot v w
  change a + b + c = 1 at hI
  have hM₂ : (∑ i, d i ^ 2) = 2 + 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 8 * (p ^ 2 + q ^ 2 + r ^ 2) := by
    rw [hd]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    change (b + c + 2 * r) ^ 2 + ((a + c + 2 * q) ^ 2 + ((a + b + 2 * p) ^ 2 +
      ((a + b - 2 * p) ^ 2 + ((a + c - 2 * q) ^ 2 + (b + c - 2 * r) ^ 2)))) = _
    linear_combination (2 * (a + b + c + 1)) * hI
  constructor
  · have h := planar_covariance_bound u v w
    change (a + b + c) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (p ^ 2 + q ^ 2 + r ^ 2)) at h
    rw [hI, one_pow] at h
    nlinarith only [hM₂, h, sq_nonneg p, sq_nonneg q, sq_nonneg r]
  · have hs := schur_cube_bound a b c (planarNormSquare_nonneg u) (planarNormSquare_nonneg v) (planarNormSquare_nonneg w)
    rw [hI, one_pow] at hs
    have h := planar_weighted_dot_bound u v w
    change 3 * (a * b * c) ≤ 4 * (c * p ^ 2 + b * q ^ 2 + a * r ^ 2) at h
    rw [hd]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    change (b + c + 2 * r) ^ 3 + ((a + c + 2 * q) ^ 3 + ((a + b + 2 * p) ^ 3 +
      ((a + b - 2 * p) ^ 3 + ((a + c - 2 * q) ^ 3 + (b + c - 2 * r) ^ 3)))) -
      3 * ((b + c + 2 * r) ^ 2 + ((a + c + 2 * q) ^ 2 + ((a + b + 2 * p) ^ 2 +
        ((a + b - 2 * p) ^ 2 + ((a + c - 2 * q) ^ 2 + (b + c - 2 * r) ^ 2))))) ≤ _
    have hE : (b + c + 2 * r) ^ 3 + ((a + c + 2 * q) ^ 3 + ((a + b + 2 * p) ^ 3 +
      ((a + b - 2 * p) ^ 3 + ((a + c - 2 * q) ^ 3 + (b + c - 2 * r) ^ 3)))) -
      3 * ((b + c + 2 * r) ^ 2 + ((a + c + 2 * q) ^ 2 + ((a + b + 2 * p) ^ 2 +
        ((a + b - 2 * p) ^ 2 + ((a + c - 2 * q) ^ 2 + (b + c - 2 * r) ^ 2))))) =
      -6 - 2 * (a ^ 3 + b ^ 3 + c ^ 3) - 24 * (c * p ^ 2 + b * q ^ 2 + a * r ^ 2) := by
      linear_combination (6 * (a ^ 2 + b ^ 2 + c ^ 2) - 6 * (a + b + c + 1) +
        24 * (p ^ 2 + q ^ 2 + r ^ 2)) * hI
    have habc : 0 ≤ a * b * c := mul_nonneg (mul_nonneg (planarNormSquare_nonneg u) (planarNormSquare_nonneg v))
      (planarNormSquare_nonneg w)
    linarith only [hE, hs, h, habc]

private noncomputable def squarePotentialCubic (x : ℝ) : ℝ :=
  let s := Real.sqrt 2
  (11 / 2 - 2 * s) + (-53 / 2 + 16 * s) * x + (40 - 26 * s) * x ^ 2 + (-18 + 12 * s) * x ^ 3

private theorem squarePotentialCubic_le_inverse (z : ℝ) (hz : 0 < z) :
    squarePotentialCubic (z ^ 2) ≤ z⁻¹ := by
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : 1 < s := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by norm_num)
  have hs₁ : s < 3 / 2 := (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 (by norm_num)
  let g := 1 + (-7 / 2 + 4 * s) * z + (6 - 3 * s) * z ^ 2 + (9 - 6 * s) * z ^ 3
  have hg : 0 ≤ g := by
    have h₁ : 0 ≤ -7 / 2 + 4 * s := by linarith only [hs₀]
    have h₂ : 0 ≤ 6 - 3 * s := by linarith only [hs₁]
    have h₃ : 0 ≤ 9 - 6 * s := by linarith only [hs₁]
    positivity
  have h : 1 - z * squarePotentialCubic (z ^ 2) = (z - 1) ^ 2 * (s * z - 1) ^ 2 * g := by
    change 1 - z * ((11 / 2 - 2 * s) + (-53 / 2 + 16 * s) * z ^ 2 +
      (40 - 26 * s) * (z ^ 2) ^ 2 + (-18 + 12 * s) * (z ^ 2) ^ 3) = _
    dsimp only [g]
    linear_combination (z ^ 2 * (z - 1) ^ 2 * (12 * s * z ^ 3 + 6 * s * z ^ 2 - 8 * s * z -
      18 * z ^ 3 - 36 * z ^ 2 - 5 * z + 14) / 2) * hs
  have hp : 0 ≤ (z - 1) ^ 2 * (s * z - 1) ^ 2 * g := by positivity
  apply le_of_mul_le_mul_left _ hz
  rw [mul_inv_cancel₀ hz.ne']
  linarith only [h, hp]

private theorem fourShapeDistance_unit_moments (x y : Fin 4 → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hI : inertia x y = 1) :
    let d (i : Fin 6) := fourShapeDistance x y i ^ 2
    3 ≤ ∑ i, d i ^ 2 ∧ (∑ i, d i ^ 3) - 3 * (∑ i, d i ^ 2) ≤ -(13 / 2 : ℝ) := by
  intro d
  let u := (x 0 + x 1, y 0 + y 1)
  let v := (x 0 + x 2, y 0 + y 2)
  let w := (x 0 + x 3, y 0 + y 3)
  have hx₀ : x 0 + x 1 + x 2 + x 3 = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hx
  have hy₀ : y 0 + y 1 + y 2 + y 3 = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hy
  have hx₃ : x 3 = -(x 0 + x 1 + x 2) := by linarith only [hx₀]
  have hy₃ : y 3 = -(y 0 + y 1 + y 2) := by linarith only [hy₀]
  have he : planarNormSquare u + planarNormSquare v + planarNormSquare w = inertia x y := by
    simp only [u, v, w, planarNormSquare, inertia, Fin.sum_univ_four, hx₃, hy₃]
    ring
  apply planar_distance_moments u v w (he.trans hI) d
  funext i
  fin_cases i <;> simp only [d, fourShapeDistance, newtonDistance_sq]
  all_goals
    first
    | change squaredDistance (x 0, y 0) (x 1, y 1) =
        planarNormSquare v + planarNormSquare w + 2 * planarDot v w
    | change squaredDistance (x 0, y 0) (x 2, y 2) =
        planarNormSquare u + planarNormSquare w + 2 * planarDot u w
    | change squaredDistance (x 0, y 0) (x 3, y 3) =
        planarNormSquare u + planarNormSquare v + 2 * planarDot u v
    | change squaredDistance (x 1, y 1) (x 2, y 2) =
        planarNormSquare u + planarNormSquare v - 2 * planarDot u v
    | change squaredDistance (x 1, y 1) (x 3, y 3) =
        planarNormSquare u + planarNormSquare w - 2 * planarDot u w
    | change squaredDistance (x 2, y 2) (x 3, y 3) =
        planarNormSquare v + planarNormSquare w - 2 * planarDot v w
    simp only [squaredDistance, u, v, w, planarNormSquare, planarDot, hx₃, hy₃]
    ring

/-- Among centered collision-free planar four-body shapes of unit inertia,
the square gives a lower bound on the Newtonian potential. -/
theorem squarePotential_le_unitPotential (x y : Fin 4 → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hI : inertia x y = 1) (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) :
    rectanglePotential 1 ≤ newtonPotential x y := by
  let d (i : Fin 6) := fourShapeDistance x y i ^ 2
  let s := Real.sqrt 2
  have h₁ : (∑ i, d i) = 4 := by simpa only [d, hI, mul_one] using centered_fourShapeDistance_sq x y hx hy
  obtain ⟨h₂, h₃⟩ := fourShapeDistance_unit_moments x y hx hy hI
  change 3 ≤ ∑ i, d i ^ 2 at h₂
  change (∑ i, d i ^ 3) - 3 * ∑ i, d i ^ 2 ≤ -(13 / 2 : ℝ) at h₃
  have hi (i : Fin 6) : squarePotentialCubic (d i) ≤ (fourShapeDistance x y i)⁻¹ := by
    have hPair : (fourPairs i).1 ≠ (fourPairs i).2 := by fin_cases i <;> decide
    exact squarePotentialCubic_le_inverse _ (newtonDistance_pos _ _ _ _ (hDistinct _ _ hPair))
  have hBound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [fourShapeDistance_inv] at hBound
  have hSum : (∑ i, squarePotentialCubic (d i)) = 6 * (11 / 2 - 2 * s) + (-53 / 2 + 16 * s) * 4 +
      (40 - 26 * s) * (∑ i, d i ^ 2) + (-18 + 12 * s) * (∑ i, d i ^ 3) := by
    simp only [squarePotentialCubic, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, h₁, s]
  have hS₁ : s < 3 / 2 := (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 (by norm_num)
  have hS₂ : (7 / 5 : ℝ) < s := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 5)).2 (by norm_num)
  have hC₃ : 0 ≤ 18 - 12 * s := by linarith only [hS₁]
  have hC₂ : 0 ≤ 10 * s - 14 := by linarith only [hS₂]
  have hq : rectanglePotential 1 = 4 * s + 2 := by norm_num [rectanglePotential, s]; ring
  rw [hSum] at hBound
  rw [hq]
  have hm₃ := mul_nonneg hC₃ (sub_nonneg.mpr h₃)
  have hm₂ := mul_nonneg hC₂ (sub_nonneg.mpr h₂)
  nlinarith only [hBound, hm₂, hm₃]

/-- Scaling gives the square lower bound at any positive moment of inertia. -/
theorem squarePotential_le_normalizedPotential (I : ℝ) (x y : Fin 4 → ℝ) (hI : 0 < I)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hMoment : inertia x y = I)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) :
    rectanglePotential 1 ≤ Real.sqrt I * newtonPotential x y := by
  let s := (Real.sqrt I)⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hI)
  have hsSq : s ^ 2 = I⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hI.le]
  have hCenteredX : ∑ i, s * x i = 0 := by rw [← Finset.mul_sum, hx, mul_zero]
  have hCenteredY : ∑ i, s * y i = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  have hUnit : inertia (fun i => s * x i) (fun i => s * y i) = 1 := by
    rw [inertia_coordinate_scale, hsSq, hMoment, inv_mul_cancel₀ hI.ne']
  have hD (i j : Fin 4) (hij : i ≠ j) : (s * x i, s * y i) ≠ (s * x j, s * y j) := by
    intro hEq
    exact hDistinct i j hij (Prod.ext (mul_left_cancel₀ hs.ne' (congrArg Prod.fst hEq))
      (mul_left_cancel₀ hs.ne' (congrArg Prod.snd hEq)))
  have h := squarePotential_le_unitPotential _ _ hCenteredX hCenteredY hUnit hD
  simpa only [newtonPotential_coordinate_scale x y s hs.le, s, inv_inv] using h

/-- A noncentral shape has normalized potential strictly above the
square's value, since the force variation rules out a local minimum. -/
theorem squarePotential_lt_normalizedPotential_of_noncentral (I : ℝ) (x y : Fin 4 → ℝ) (hI : 0 < I)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hMoment : inertia x y = I)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hForce : ¬((∀ i, newtonAcceleration x y x i = -(newtonPotential x y / I) * x i) ∧
      (∀ i, newtonAcceleration x y y i = -(newtonPotential x y / I) * y i))) :
    rectanglePotential 1 < Real.sqrt I * newtonPotential x y := by
  refine lt_of_le_of_ne (squarePotential_le_normalizedPotential I x y hI hx hy hMoment hDistinct) ?_
  intro hEq
  obtain ⟨X, Y, hX, hY, hShape, _, _, d, hd, hD⟩ :=
    centered_noncentral_fixedInertia_variation I x y hI hx hy hMoment hDistinct hForce
  have hMin : IsLocalMin (fun t => newtonPotential (X t) (Y t)) (0 : ℝ) := by
    filter_upwards [hShape] with t ht
    obtain ⟨hx', hy', hI', hD'⟩ := ht
    have hBound := squarePotential_le_normalizedPotential I (X t) (Y t) hI hx' hy' hI' hD'
    rw [hEq] at hBound
    change newtonPotential (X 0) (Y 0) ≤ newtonPotential (X t) (Y t)
    rw [hX, hY]
    exact le_of_mul_le_mul_left hBound (Real.sqrt_pos.mpr hI)
  exact hd.ne' (hMin.hasDerivAt_eq_zero hD)

end SaariVerification
