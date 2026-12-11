import SaariVerification.RectangleAtFixedInertia
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import SaariVerification.Collinear
import SaariVerification.Relabel
import SaariVerification.PotentialMinimum

namespace SaariVerification

open scoped BigOperators

private noncomputable def inverseSquareForce (t : ℝ) : ℝ := t / |t| ^ 3

private theorem inverseSquareForce_neg (t : ℝ) : inverseSquareForce (-t) = -(inverseSquareForce t) := by
  simp only [inverseSquareForce, abs_neg, neg_div]

private theorem inverseSquareForce_of_pos {t : ℝ} (ht : 0 < t) : inverseSquareForce t = (t ^ 2)⁻¹ := by
  rw [inverseSquareForce, abs_of_pos ht]
  field_simp [ht.ne']
  ring

private theorem positive_inverseSquareForce_variation {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (y - x) * (inverseSquareForce x - inverseSquareForce y) := by
  rw [inverseSquareForce_of_pos hx, inverseSquareForce_of_pos hy]
  rcases le_total x y with h | h
  · have hA : 0 ≤ y - x := sub_nonneg.mpr h
    have hB : (y ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ := (inv_le_inv₀ (pow_pos hy 2) (pow_pos hx 2)).mpr
      (pow_le_pow_left₀ hx.le h 2)
    exact mul_nonneg hA (sub_nonneg.mpr hB)
  · have hA : y - x ≤ 0 := sub_nonpos.mpr h
    have hB : (x ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ := (inv_le_inv₀ (pow_pos hx 2) (pow_pos hy 2)).mpr
      (pow_le_pow_left₀ hy.le h 2)
    exact mul_nonneg_of_nonpos_of_nonpos hA (sub_nonpos.mpr hB)

private theorem horizontal_acceleration (x : Fin 4 → ℝ) (i : Fin 4) :
    newtonAcceleration x 0 x i = ∑ j, inverseSquareForce (x j - x i) := by
  unfold newtonAcceleration
  apply Finset.sum_congr rfl
  intro j _
  have hDist : newtonDistance x 0 i j = |x j - x i| := by
    simp only [newtonDistance, squaredDistance, Pi.zero_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_sq_eq_abs, abs_sub_comm]
  rw [hDist]
  rfl

/-- In a fixed strictly ordered horizontal chamber, the central
configuration at a fixed positive multiplier is unique. -/
theorem collinear_central_unique_of_multiplier (x y : Fin 4 → ℝ) {lam : ℝ} (hLam : 0 < lam)
    (hx : StrictMono x) (hy : StrictMono y)
    (hAx : ∀ i, newtonAcceleration x 0 x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration y 0 y i = -lam * y i) : x = y := by
  let δ (i : Fin 4) := x i - y i
  let F (i j : Fin 4) := inverseSquareForce (x j - x i) - inverseSquareForce (y j - y i)
  have hOpp (i j : Fin 4) : F j i = -F i j := by
    dsimp only [F]
    rw [show x i - x j = -(x j - x i) by ring, show y i - y j = -(y j - y i) by ring,
      inverseSquareForce_neg, inverseSquareForce_neg]
    ring
  have hPairLt {i j : Fin 4} (hij : i < j) : 0 ≤ (δ i - δ j) * F i j := by
    have h := positive_inverseSquareForce_variation (sub_pos.mpr (hx hij)) (sub_pos.mpr (hy hij))
    have he : (y j - y i) - (x j - x i) = δ i - δ j := by dsimp only [δ]; ring
    rwa [he] at h
  have hPair (i j : Fin 4) : 0 ≤ (δ i - δ j) * F i j := by
    rcases lt_trichotomy i j with h | h | h
    · exact hPairLt h
    · subst j; simp
    · have he : (δ i - δ j) * F i j = (δ j - δ i) * F j i := by rw [hOpp]; ring
      rw [he]
      exact hPairLt h
  have hRow (i : Fin 4) : (∑ j, F i j) = -lam * δ i := by
    simp only [F, Finset.sum_sub_distrib, ← horizontal_acceleration, hAx, hAy, δ]
    ring
  have hSymSum : (∑ i, ∑ j, (δ i - δ j) * F i j) = 2 * ∑ i, δ i * ∑ j, F i j := by
    have hFlip : (∑ i, ∑ j, δ j * F i j) = -(∑ i, ∑ j, δ i * F i j) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hOpp i j, mul_neg]
    simp only [sub_mul, Finset.sum_sub_distrib, hFlip, sub_neg_eq_add, ← Finset.mul_sum, two_mul]
  have hEnergy : (∑ i, ∑ j, (δ i - δ j) * F i j) = - (2 * lam) * ∑ i, δ i ^ 2 := by
    rw [hSymSum]
    simp only [hRow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hGE : 0 ≤ ∑ i, ∑ j, (δ i - δ j) * F i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hPair i j
  rw [hEnergy] at hGE
  have hZero : (∑ i, δ i ^ 2) = 0 := by
    have hNonneg : 0 ≤ ∑ i, δ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hScale : 0 < 2 * lam := mul_pos (by norm_num) hLam
    have hNonpos : (∑ i, δ i ^ 2) ≤ 0 := by
      apply le_of_not_gt
      intro h
      exact (not_le_of_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hScale) h)) hGE
    exact le_antisymm hNonpos hNonneg
  funext i
  have hSq := Finset.single_le_sum (s := Finset.univ) (f := fun j => δ j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [hZero] at hSq
  exact sub_eq_zero.mp (pow_eq_zero (le_antisymm hSq (sq_nonneg _)))

private theorem horizontal_acceleration_scale (x : Fin 4 → ℝ) {s : ℝ} (hs : 0 < s) (i : Fin 4) :
    newtonAcceleration (fun j => s * x j) 0 (fun j => s * x j) i = newtonAcceleration x 0 x i / s ^ 2 := by
  rw [newtonAcceleration, newtonAcceleration, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hDist : newtonDistance (fun k => s * x k) 0 i j = s * newtonDistance x 0 i j := by
    simpa only [Pi.zero_apply, mul_zero, ← Pi.zero_def] using newtonDistance_coordinate_scale x 0 s hs.le i j
  rw [hDist, mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  have h : s * (s ^ 3)⁻¹ = (s ^ 2)⁻¹ := by field_simp [hs.ne']; ring
  rw [← h]
  ring

/-- At unit inertia there is at most one horizontal collinear central
configuration whose labels are in increasing order. -/
theorem collinear_unit_central_unique (x y : Fin 4 → ℝ) {lam μ : ℝ} (hLam : 0 < lam) (hμ : 0 < μ)
    (hx : StrictMono x) (hy : StrictMono y) (hxI : inertia x 0 = 1) (hyI : inertia y 0 = 1)
    (hAx : ∀ i, newtonAcceleration x 0 x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration y 0 y i = -μ * y i) : x = y := by
  let s : ℝ := (μ / lam) ^ (1 / 3 : ℝ)
  have hr : 0 < μ / lam := div_pos hμ hLam
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hs3 : s ^ 3 = μ / lam := calc
    _ = s ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast s 3).symm
    _ = (μ / lam) ^ (1 : ℝ) := by dsimp only [s]; rw [← Real.rpow_mul hr.le]; congr 1; norm_num
    _ = _ := Real.rpow_one _
  have hμs : μ = lam * s ^ 3 := by rw [hs3]; field_simp [hLam.ne']
  let z (i : Fin 4) := s * y i
  have hz : StrictMono z := fun i j hij => mul_lt_mul_of_pos_left (hy hij) hs
  have hAz (i : Fin 4) : newtonAcceleration z 0 z i = -lam * z i := by
    rw [show z = (fun j => s * y j) from rfl, horizontal_acceleration_scale y hs i, hAy i, hμs]
    field_simp [hs.ne']
    ring
  have hxz : x = z := collinear_central_unique_of_multiplier x z hLam hx hz hAx hAz
  have hzI : inertia z 0 = s ^ 2 := by
    have h := inertia_coordinate_scale y 0 s
    simpa only [Pi.zero_apply, mul_zero, ← Pi.zero_def, z, hyI, mul_one] using h
  have hs2 : s ^ 2 = 1 := hzI.symm.trans (hxz ▸ hxI)
  have hs1 : s = 1 := (sq_eq_sq₀ hs.le (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hs2)
  simpa only [z, hs1, one_mul] using hxz

/-- Every centered collinear unit-inertia central shape can be rotated
and relabelled into the strictly increasing horizontal chamber. -/
theorem collinear_unit_central_ordered_profile (x y : Fin 4 → ℝ) (lam : ℝ)
    (hShape : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hCol : ∀ i j k : Fin 4, (x i - x k) * (y j - y k) - (y i - y k) * (x j - x k) = 0)
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i) :
    ∃ (e : Equiv.Perm (Fin 4)) (a : Fin 4 → ℝ), StrictMono a ∧ inertia a 0 = 1 ∧
      (∀ i, newtonAcceleration a 0 a i = -lam * a i) ∧
      ∀ i j, newtonDistance x y (e i) (e j) = newtonDistance a 0 i j := by
  obtain ⟨hx, hy, hI, hDistinct⟩ := hShape
  have hNZ : ∃ j : Fin 4, 0 < x j ^ 2 + y j ^ 2 := by
    by_contra! h
    have hZ (j : Fin 4) : x j ^ 2 + y j ^ 2 = 0 := le_antisymm (h j) (by positivity)
    change (∑ i, (x i ^ 2 + y i ^ 2)) = 1 at hI
    simp only [hZ, Finset.sum_const_zero] at hI
    norm_num at hI
  obtain ⟨j, hj⟩ := hNZ
  let r := Real.sqrt (x j ^ 2 + y j ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hj
  let c := x j / r
  let s := y j / r
  have hrSq : r ^ 2 = x j ^ 2 + y j ^ 2 := Real.sq_sqrt hj.le
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, div_pow, ← add_div, ← hrSq, div_self (pow_ne_zero 2 hr.ne')]
  let X (i : Fin 4) := c * x i + s * y i
  let Y (i : Fin 4) := c * y i - s * x i
  have hY : Y = 0 := by
    funext i
    change c * y i - s * x i = 0
    have hCross := NewtonianTrajectory.centered_shape_collinear_cross_zero x y hx hy hCol j i
    simp only [c, s, div_mul_eq_mul_div, ← sub_div, hCross, zero_div]
  have hRotDist (i j : Fin 4) : newtonDistance X 0 i j = newtonDistance x y i j := by
    rw [← hY]
    exact NewtonianTrajectory.rotate_distance c s hcs x y i j
  have hXInj : Function.Injective X := by
    intro i k h
    by_cases hik : i = k
    · exact hik
    · exfalso
      have hPair : (x i, y i) ≠ (x k, y k) := hDistinct i k hik
      have hp := newtonDistance_pos x y i k hPair
      rw [← hRotDist i k, newtonDistance, squaredDistance, h] at hp
      simp at hp
  let e := Tuple.sort X
  let a := X ∘ e
  have hOrder : StrictMono a := by
    intro i k hik
    exact lt_of_le_of_ne (Tuple.monotone_sort X hik.le) ((hXInj.comp e.injective).ne hik.ne)
  have hXI : inertia X Y = 1 := by
    have hEqual : inertia X Y = inertia x y := by
      unfold inertia
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [X, Y]
      linear_combination (x i ^ 2 + y i ^ 2) * hcs
    exact hEqual.trans hI
  have hAI : inertia a 0 = 1 := by
    have hS := Equiv.sum_comp e (fun i => X i ^ 2 + (0 : ℝ) ^ 2)
    rw [hY] at hXI
    exact hS.trans hXI
  have hCentralX (i : Fin 4) : newtonAcceleration X 0 X i = -lam * X i := by
    rw [← hY]
    have h := NewtonianTrajectory.rotate_acceleration c s hcs c s x y x y i
    rw [hAx, hAy] at h
    exact h.trans (by dsimp only [X]; ring)
  refine ⟨e, a, hOrder, hAI, ?_, ?_⟩
  · intro i
    change newtonAcceleration (X ∘ e) ((0 : Fin 4 → ℝ) ∘ e) (X ∘ e) i = _
    rw [NewtonianTrajectory.acceleration_relabel]
    exact hCentralX (e i)
  · exact fun i k => (hRotDist (e i) (e k)).symm

end SaariVerification
