import SaariVerification.CentralKiteFinite
import SaariVerification.FourBodyDziobek
import SaariVerification.PlanarRotation

namespace SaariVerification

open scoped BigOperators

private theorem centralKiteEquation_of_inverse_cube {z t b γ κ : ℝ} (hz : 0 < z) (hb : 0 < b)
    (hA : 1 - γ = κ * (1 - t ^ 2)) (hF : (z ^ 3)⁻¹ - γ = κ)
    (hB : (b ^ 3)⁻¹ - γ = κ * (-(t + 1))) (hDist : z ^ 2 + (1 - t) ^ 2 = 4 * b ^ 2) :
    centralKiteEquation z t = 0 := by
  have hκ : t ^ 2 * κ = (z ^ 3)⁻¹ - 1 := by linear_combination hA - hF
  have hB' : (b ^ 3)⁻¹ = (z ^ 3)⁻¹ - (2 + t) * κ := by linear_combination hB - hF
  have hP : z ^ 3 * t ^ 2 * (b ^ 3)⁻¹ = (t - 2) * (t + 1) + (2 + t) * z ^ 3 := by
    calc
      _ = z ^ 3 * (t ^ 2 * (z ^ 3)⁻¹ - (2 + t) * (t ^ 2 * κ)) := by rw [hB']; ring
      _ = _ := by rw [hκ]; field_simp [hz.ne']; ring
  rw [centralKiteEquation, ← hP, hDist]
  field_simp [hb.ne']
  ring

/-- Cartesian coordinates of a centered kite with axial separation one,
transverse separation `z`, and signed horizontal offset `t/2`. -/
noncomputable def centeredKiteCoordinates (z t : ℝ) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (![ (t - 2) / 4, (t + 2) / 4, -t / 4, -t / 4], ![0, 0, z / 2, -z / 2])

section Coordinates

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

/-- The normalized affine coefficients of a collision-free central kite. -/
theorem centeredKite_dziobek_coefficients (z t : ℝ) (hz : 0 < z) (lam : ℝ)
    (hAx : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.1 i = -lam * p.1 i)
    (hAy : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.2 i = -lam * p.2 i) :
    ∃ κ, (0 < lam → κ < 0) ∧
      let p := centeredKiteCoordinates z t
      let A : Fin 4 → ℝ := ![-t - 1, t - 1, 1, 1]
      ∀ i j, i ≠ j → (newtonDistance p.1 p.2 i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j := by
  let x := (centeredKiteCoordinates z t).1
  let y := (centeredKiteCoordinates z t).2
  have hx : ∑ i, x i = 0 := by norm_num [Fin.sum_univ_four, x, centeredKiteCoordinates]; ring
  have hy : ∑ i, y i = 0 := by
    norm_num [Fin.sum_univ_four, y, centeredKiteCoordinates]
    ring
  have hTri : (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) ≠ 0 := by
    have h : (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) = z / 2 := by
      norm_num [x, y, centeredKiteCoordinates]; ring
    rw [h]
    exact (div_pos hz (by norm_num)).ne'
  obtain ⟨A, κ, hA3, hSum, hX, hY, hD⟩ := fourBody_dziobek x y lam hx hy hTri hAx hAy
  have hA2 : A 2 = 1 := by
    norm_num [Fin.sum_univ_four, y, centeredKiteCoordinates, hA3] at hY
    have hm : z * (A 2 - 1) = 0 := by linear_combination 2 * hY
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hz.ne')
  have hSum' := hSum
  have hX' := hX
  simp only [Fin.sum_univ_four, hA2, hA3] at hSum' hX'
  have hAX : A 1 - A 0 = 2 * t := by
    norm_num [x, centeredKiteCoordinates] at hX'
    linear_combination 2 * hX' - (t / 2) * hSum'
  have hA0 : A 0 = -t - 1 := by linarith only [hAX, hSum']
  have hA1 : A 1 = t - 1 := by linarith only [hAX, hSum']
  have hDistinct : ∀ i j : Fin 4, i ≠ j → (x i, y i) ≠ (x j, y j) := by
    intro i j hij he
    have hxe := congrArg Prod.fst he
    have hye := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    all_goals norm_num [x, y, centeredKiteCoordinates] at hxe hye <;> linarith only [hxe, hye, hz]
  refine ⟨κ, fun hLam => fourBody_dziobek_coefficient_neg x y A hLam hA3 hSum hX hY hDistinct hD, ?_⟩
  have hA : A = ![-t - 1, t - 1, 1, 1] := by
    funext i
    fin_cases i <;> first | exact hA0 | exact hA1 | exact hA2 | exact hA3
  exact hA ▸ hD

private theorem centeredKite_axial_distance (z t : ℝ) :
    let p := centeredKiteCoordinates z t; newtonDistance p.1 p.2 0 1 = 1 := by
  let x := (centeredKiteCoordinates z t).1
  let y := (centeredKiteCoordinates z t).2
  have hΔ : x 0 - x 1 = -1 := by norm_num [x, centeredKiteCoordinates]; ring
  have hδ : y 0 - y 1 = 0 := by simp [y, centeredKiteCoordinates]
  change newtonDistance x y 0 1 = 1
  unfold newtonDistance
  simp only [squaredDistance, hΔ, hδ]
  norm_num

private theorem centeredKite_transverse_distance (z t : ℝ) (hz : 0 < z) :
    let p := centeredKiteCoordinates z t; newtonDistance p.1 p.2 2 3 = z := by
  let x := (centeredKiteCoordinates z t).1
  let y := (centeredKiteCoordinates z t).2
  change newtonDistance x y 2 3 = z
  unfold newtonDistance
  rw [show squaredDistance (x 2, y 2) (x 3, y 3) = z ^ 2 by norm_num [squaredDistance, x, y, centeredKiteCoordinates]; ring,
    Real.sqrt_sq hz.le]

/-- The base separation is one at zero axial offset and exceeds one otherwise. -/
theorem centeredKite_separation_relation (z t : ℝ) (hz : 0 < z) {lam : ℝ} (hLam : 0 < lam)
    (hAx : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.1 i = -lam * p.1 i)
    (hAy : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.2 i = -lam * p.2 i) :
    (t = 0 ∧ z = 1) ∨ (t ≠ 0 ∧ 1 < z) := by
  obtain ⟨κ, hκ, hD⟩ := centeredKite_dziobek_coefficients z t hz lam hAx hAy
  have ha := hD 0 1 (by decide)
  have hf := hD 2 3 (by decide)
  rw [centeredKite_axial_distance] at ha
  rw [centeredKite_transverse_distance z t hz] at hf
  norm_num at ha hf
  have h : (z ^ 3)⁻¹ - 1 = κ * t ^ 2 := by linear_combination hf - ha
  by_cases ht : t = 0
  · left
    refine ⟨ht, ?_⟩
    rw [ht, zero_pow (by decide), mul_zero, sub_eq_zero] at h
    have hc : z ^ 3 = 1 := inv_injective (by simpa only [inv_one] using h)
    have he : z ^ 3 = (1 : ℝ) ^ 3 := by simpa using hc
    exact (pow_left_inj₀ hz.le (by norm_num : (0 : ℝ) ≤ 1) (by decide : (3 : ℕ) ≠ 0)).mp he
  · right
    refine ⟨ht, ?_⟩
    have hInv : (z ^ 3)⁻¹ < 1 := sub_neg.mp (h ▸ mul_neg_of_neg_of_pos (hκ hLam) (sq_pos_of_ne_zero ht))
    have hc : (1 : ℝ) ^ 3 < z ^ 3 :=
      (inv_lt_inv₀ (pow_pos hz 3) (by norm_num)).mp (by simpa using hInv)
    exact (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) hz.le (by decide : (3 : ℕ) ≠ 0)).mp hc

/-- Both normalized squared equations follow from the central force
equations at the centered kite. -/
theorem centralKite_equations_of_centeredKite (z t : ℝ) (hz : 0 < z) (lam : ℝ)
    (hAx : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.1 i = -lam * p.1 i)
    (hAy : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.2 i = -lam * p.2 i) :
    centralKiteEquation z t = 0 ∧ centralKiteEquation z (-t) = 0 := by
  let x := (centeredKiteCoordinates z t).1
  let y := (centeredKiteCoordinates z t).2
  obtain ⟨κ, _, hD⟩ := centeredKite_dziobek_coefficients z t hz lam hAx hAy
  have ha := hD 0 1 (by decide)
  have hf := hD 2 3 (by decide)
  rw [centeredKite_axial_distance] at ha
  rw [centeredKite_transverse_distance z t hz] at hf
  norm_num at ha hf
  have ha' : 1 - lam / 4 = κ * (1 - t ^ 2) := by linear_combination ha
  have hDist (i : Fin 4) (hy0 : y i = 0) : 0 < newtonDistance x y i 2 := by
    apply newtonDistance_pos
    intro he
    have h := congrArg Prod.snd he
    change y i = y 2 at h
    rw [hy0] at h
    norm_num [y, centeredKiteCoordinates] at h
    linarith only [h, hz]
  have hb := hD 0 2 (by decide)
  norm_num at hb
  have hd := hD 1 2 (by decide)
  norm_num at hd
  constructor
  · apply centralKiteEquation_of_inverse_cube hz (hDist 0 rfl) ha' hf (by linear_combination hb)
    rw [newtonDistance_sq]
    norm_num [squaredDistance, x, y, centeredKiteCoordinates]
    ring
  · have hNegA : 1 - lam / 4 = κ * (1 - (-t) ^ 2) := by simpa only [neg_sq] using ha'
    apply centralKiteEquation_of_inverse_cube hz (hDist 1 rfl) hNegA hf (by linear_combination hd)
    rw [newtonDistance_sq]
    norm_num [squaredDistance, x, y, centeredKiteCoordinates]
    ring

/-- Equal distances from the two axial points put a centered reflected
pair into the kite coordinates by a rotation and a positive scaling. -/
theorem centeredKite_coordinates_of_reflected_pair (x y : Fin 4 → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (h01 : (x 0, y 0) ≠ (x 1, y 1)) (h23 : (x 2, y 2) ≠ (x 3, y 3))
    (h02 : newtonDistance x y 0 2 = newtonDistance x y 0 3)
    (h12 : newtonDistance x y 1 2 = newtonDistance x y 1 3) :
    ∃ c s r z t : ℝ, c ^ 2 + s ^ 2 = 1 ∧ 0 < r ∧ z ≠ 0 ∧
      (fun i => c * x i + s * y i) = (fun i => r * (centeredKiteCoordinates z t).1 i) ∧
      (fun i => c * y i - s * x i) = (fun i => r * (centeredKiteCoordinates z t).2 i) := by
  let a := x 1 - x 0
  let b := y 1 - y 0
  let r := newtonDistance x y 0 1
  have hr : 0 < r := newtonDistance_pos x y 0 1 h01
  have hrSq : r ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp only [r, a, b]
    rw [newtonDistance_sq]
    unfold squaredDistance
    ring
  let c := a / r
  let s := b / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, div_pow, ← add_div, ← hrSq, div_self (pow_ne_zero 2 hr.ne')]
  let X (i : Fin 4) := c * x i + s * y i
  let Y (i : Fin 4) := c * y i - s * x i
  have hX : (∑ i, X i) = 0 := by simp only [X, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
  have hY : (∑ i, Y i) = 0 := by simp only [Y, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy, mul_zero, sub_zero]
  have hBaseX : X 1 - X 0 = r := by
    calc
      _ = (a ^ 2 + b ^ 2) / r := by dsimp only [X, a, b, c, s]; ring
      _ = _ := by rw [← hrSq]; field_simp [hr.ne']; ring
  have hBaseY : Y 1 = Y 0 := by dsimp only [Y, a, b, c, s]; ring
  have hRotate (i j : Fin 4) : newtonDistance X Y i j = newtonDistance x y i j :=
    NewtonianTrajectory.rotate_distance c s hcs x y i j
  have hPairSquare (i : Fin 4) (h : newtonDistance x y i 2 = newtonDistance x y i 3) :
      (X i - X 2) ^ 2 + (Y i - Y 2) ^ 2 = (X i - X 3) ^ 2 + (Y i - Y 3) ^ 2 := by
    have he : newtonDistance X Y i 2 ^ 2 = newtonDistance X Y i 3 ^ 2 := by rw [hRotate, hRotate, h]
    simpa only [newtonDistance_sq, squaredDistance] using he
  have he0 := hPairSquare 0 h02
  have he1 := hPairSquare 1 h12
  rw [hBaseY] at he1
  have hProd : (X 1 - X 0) * (X 2 - X 3) = 0 := by linear_combination (1 / 2 : ℝ) * (he0 - he1)
  rw [hBaseX] at hProd
  have hEx : X 2 = X 3 := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hr.ne')
  have hEy : Y 2 ≠ Y 3 := by
    intro he
    have hZero : newtonDistance X Y 2 3 = 0 := by simp [newtonDistance, squaredDistance, hEx, he]
    exact (newtonDistance_pos x y 2 3 h23).ne' ((hRotate 2 3).symm.trans hZero)
  have hSumY : Y 2 + Y 3 = 2 * Y 0 := by
    rw [hEx] at he0
    have hSq : (Y 0 - Y 2) ^ 2 = (Y 0 - Y 3) ^ 2 := by linarith only [he0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with h | h
    · exact (hEy (by linarith only [h])).elim
    · linarith only [h]
  have hY0 : Y 0 = 0 := by
    simp only [Fin.sum_univ_four, hBaseY] at hY
    linarith only [hY, hSumY]
  have hY2 : Y 2 ≠ 0 := by
    intro he
    apply hEy
    linarith only [hSumY, hY0, he]
  let z := 2 * Y 2 / r
  let t := -4 * X 2 / r
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hY2) hr.ne'
  have hScaleZ : r * z = 2 * Y 2 := by dsimp only [z]; field_simp [hr.ne']
  have hScaleT : r * t = -4 * X 2 := by dsimp only [t]; field_simp [hr.ne']; ring
  simp only [Fin.sum_univ_four, ← hEx] at hX
  refine ⟨c, s, r, z, t, hcs, hr, hz, ?_, ?_⟩
  · change X = _
    funext i
    fin_cases i
    · change X 0 = r * ((t - 2) / 4)
      linear_combination (1 / 2 : ℝ) * (hX - hBaseX) - (1 / 4 : ℝ) * hScaleT
    · change X 1 = r * ((t + 2) / 4)
      linear_combination (1 / 2 : ℝ) * (hX + hBaseX) - (1 / 4 : ℝ) * hScaleT
    · change X 2 = r * (-t / 4)
      linear_combination (1 / 4 : ℝ) * hScaleT
    · change X 3 = r * (-t / 4)
      linear_combination (1 / 4 : ℝ) * hScaleT - hEx
  · change Y = _
    funext i
    fin_cases i
    · change Y 0 = r * 0
      rw [hY0, mul_zero]
    · change Y 1 = r * 0
      rw [hBaseY, hY0, mul_zero]
    · change Y 2 = r * (z / 2)
      linear_combination -(1 / 2 : ℝ) * hScaleZ
    · change Y 3 = r * (-z / 2)
      linear_combination hSumY + 2 * hY0 + (1 / 2 : ℝ) * hScaleZ

end Coordinates

end SaariVerification
