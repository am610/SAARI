import SaariVerification.Newtonian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SaariVerification

open scoped BigOperators

private theorem affineDependence_fin4 (x y : Fin 4 → ℝ)
    (hTriangle : (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) ≠ 0) :
    ∃ A : Fin 4 → ℝ, A 3 = 1 ∧ (∑ i, A i) = 0 ∧ (∑ i, A i * x i) = 0 ∧ (∑ i, A i * y i) = 0 ∧
      ∀ v : Fin 4 → ℝ, (∑ i, v i) = 0 → (∑ i, v i * x i) = 0 → (∑ i, v i * y i) = 0 →
        ∀ j, v j = v 3 * A j := by
  let X (i : Fin 4) := x i - x 2
  let Y (i : Fin 4) := y i - y 2
  let d := X 0 * Y 1 - X 1 * Y 0
  have hd : d ≠ 0 := hTriangle
  let a := (X 1 * Y 3 - X 3 * Y 1) / d
  let b := (X 3 * Y 0 - X 0 * Y 3) / d
  let A : Fin 4 → ℝ := ![a, b, -(a + b + 1), 1]
  have hSum : (∑ i, A i) = 0 := by
    rw [Fin.sum_univ_four]
    change a + b + -(a + b + 1) + 1 = 0
    ring
  have hX : (∑ i, A i * x i) = 0 := by
    simp only [Fin.sum_univ_four, A, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    dsimp only [a, b]
    field_simp [hd]
    dsimp only [d, X, Y]
    ring
  have hY : (∑ i, A i * y i) = 0 := by
    simp only [Fin.sum_univ_four, A, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    dsimp only [a, b]
    field_simp [hd]
    dsimp only [d, X, Y]
    ring
  refine ⟨A, rfl, hSum, hX, hY, ?_⟩
  intro v hv hvx hvy j
  simp only [Fin.sum_univ_four] at hv hvx hvy
  have hvx' : v 0 * X 0 + v 1 * X 1 + v 3 * X 3 = 0 := by
    dsimp only [X]
    linear_combination hvx - x 2 * hv
  have hvy' : v 0 * Y 0 + v 1 * Y 1 + v 3 * Y 3 = 0 := by
    dsimp only [Y]
    linear_combination hvy - y 2 * hv
  have ha : v 0 = v 3 * a := by
    dsimp only [a]
    rw [← mul_div_assoc]
    apply (eq_div_iff hd).mpr
    dsimp only [d]
    linear_combination Y 1 * hvx' - X 1 * hvy'
  have hb : v 1 = v 3 * b := by
    dsimp only [b]
    rw [← mul_div_assoc]
    apply (eq_div_iff hd).mpr
    dsimp only [d]
    linear_combination X 0 * hvy' - Y 0 * hvx'
  fin_cases j
  · exact ha
  · exact hb
  · change v 2 = v 3 * -(a + b + 1)
    linear_combination hv - ha - hb
  · change v 3 = v 3 * 1
    rw [mul_one]

/-- For a centered planar equal-mass central configuration, the shifted
inverse cubes are proportional to the pair products of the coefficients
of the affine dependence. Here bodies 0, 1 and 2 span the plane. -/
theorem fourBody_dziobek (x y : Fin 4 → ℝ) (lam : ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hTriangle : (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) ≠ 0)
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i) :
    ∃ (A : Fin 4 → ℝ) (κ : ℝ), A 3 = 1 ∧ (∑ i, A i) = 0 ∧ (∑ i, A i * x i) = 0 ∧
      (∑ i, A i * y i) = 0 ∧ ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j := by
  classical
  obtain ⟨A, hA₃, hA, hAx', hAy', hDep⟩ := affineDependence_fin4 x y hTriangle
  let W (i j : Fin 4) := (newtonDistance x y i j ^ 3)⁻¹ - lam / 4
  let M (i j : Fin 4) := W i j - if i = j then ∑ k, W i k else 0
  have hSym (i j : Fin 4) : M i j = M j i := by
    by_cases h : i = j
    · subst j; rfl
    · have hj : j ≠ i := fun he => h he.symm
      simp only [M, h, hj, if_false, sub_zero, W, newtonDistance_comm x y i j]
  have hAction (f : Fin 4 → ℝ) (i : Fin 4) :
      (∑ j, M i j * f j) = newtonAcceleration x y f i - (lam / 4) * ((∑ j, f j) - 4 * f i) := by
    calc
      _ = ∑ j, W i j * (f j - f i) := by
        simp only [M, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, mul_sub, ← Finset.sum_mul]
      _ = _ := by
        simp only [W, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, newtonAcceleration]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [div_eq_mul_inv, mul_comm]
  have hRows (i : Fin 4) : (∑ j, M i j) = 0 := by
    simp only [M, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  have hKernel (i j : Fin 4) : M i j = M i 3 * A j := by
    apply hDep (M i) (hRows i)
    · rw [hAction, hAx, hx]; ring
    · rw [hAction, hAy, hy]; ring
  refine ⟨A, M 3 3, hA₃, hA, hAx', hAy', ?_⟩
  intro i j hij
  change W i j = M 3 3 * A i * A j
  have h := hKernel i j
  rw [hSym i 3, hKernel 3 i] at h
  simpa only [M, if_neg hij, sub_zero] using h

/-- The squared distances pair to zero against the products of the
coefficients of an affine dependence. -/
theorem fourBody_affineDependence_distance_sum (x y A : Fin 4 → ℝ)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0) :
    (∑ i, ∑ j, A i * A j * squaredDistance (x i, y i) (x j, y j)) = 0 := by
  have hExpansion : (∑ i, ∑ j, A i * A j * squaredDistance (x i, y i) (x j, y j)) =
      2 * (∑ i, A i) * (∑ i, A i * (x i ^ 2 + y i ^ 2)) -
        2 * (∑ i, A i * x i) ^ 2 - 2 * (∑ i, A i * y i) ^ 2 := by
    simp only [Fin.sum_univ_four, squaredDistance]
    ring
  rw [hExpansion, hA, hX, hY]
  ring

/-- Equal coefficients of the affine dependence imply equal distances
from the two corresponding bodies to every other body. -/
theorem fourBody_distances_equal_of_dziobek_equal (x y A : Fin 4 → ℝ) (lam κ : ℝ)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    {i j k : Fin 4} (hik : i ≠ k) (hjk : j ≠ k) (hA : A i = A j) :
    newtonDistance x y i k = newtonDistance x y j k := by
  let a := newtonDistance x y i k
  let b := newtonDistance x y j k
  have ha : 0 < a := newtonDistance_pos x y i k (hDistinct i k hik)
  have hb : 0 < b := newtonDistance_pos x y j k (hDistinct j k hjk)
  have ha' : (a ^ 3)⁻¹ - lam / 4 = κ * A i * A k := hD i k hik
  have hb' : (b ^ 3)⁻¹ - lam / 4 = κ * A j * A k := hD j k hjk
  have hInv : (a ^ 3)⁻¹ = (b ^ 3)⁻¹ := by rw [hA] at ha'; linarith only [ha', hb']
  have hCube : a ^ 3 = b ^ 3 := inv_injective hInv
  have hProd : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination hCube
  have hPos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hPos.ne')

/-- The affine-dependence coefficient in the inverse-cube form of
the Dziobek equations is strictly negative. -/
theorem fourBody_dziobek_coefficient_neg (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hLam : 0 < lam)
    (hA₃ : A 3 = 1) (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j) : κ < 0 := by
  let c := lam / 4
  have hc : 0 < c := div_pos hLam (by norm_num)
  let r : ℝ := c ^ (-(1 / 3) : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hrInv : (r ^ 3)⁻¹ = c := by
    have hR : r ^ 3 = c⁻¹ := calc
      _ = r ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast r 3).symm
      _ = c ^ (-1 : ℝ) := by dsimp only [r]; rw [← Real.rpow_mul hc.le]; congr 1; norm_num
      _ = _ := Real.rpow_neg_one c
    rw [hR, inv_inv]
  let F (i j : Fin 4) := A i * A j * (newtonDistance x y i j ^ 2 - r ^ 2)
  have hSum : (∑ i, ∑ j, F i j) = 0 := by
    simp only [F, newtonDistance_sq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hA, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    exact fourBody_affineDependence_distance_sum x y A hA hX hY
  by_contra! hκ
  have hEntry (i j : Fin 4) : F i j ≤ 0 := by
    by_cases hij : i = j
    · subst j
      simp only [F, newtonDistance_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (neg_nonpos.mpr (sq_nonneg r))
    let d := newtonDistance x y i j
    have hd : 0 < d := newtonDistance_pos x y i j (hDistinct i j hij)
    have hEq : (d ^ 3)⁻¹ - c = κ * (A i * A j) := by simpa only [mul_assoc] using hD i j hij
    have hInv := inv_le_inv₀ (pow_pos hr 3) (pow_pos hd 3)
    have hPow := pow_le_pow_iff_left₀ hd.le hr.le (by decide : (3 : ℕ) ≠ 0)
    by_cases hProduct : 0 ≤ A i * A j
    · have hInverse : (r ^ 3)⁻¹ ≤ (d ^ 3)⁻¹ := by
        rw [hrInv]
        linarith only [hEq, mul_nonneg hκ hProduct]
      have hLe : d ≤ r := hPow.mp (hInv.mp hInverse)
      have hSquared : d ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hd.le hLe 2
      exact mul_nonpos_of_nonneg_of_nonpos hProduct (sub_nonpos.mpr hSquared)
    · have hInverse : (d ^ 3)⁻¹ ≤ (r ^ 3)⁻¹ := by
        rw [hrInv]
        linarith only [hEq, mul_nonpos_of_nonneg_of_nonpos hκ (le_of_not_ge hProduct)]
      have hLe : r ≤ d := (pow_le_pow_iff_left₀ hr.le hd.le (by decide : (3 : ℕ) ≠ 0)).mp
        ((inv_le_inv₀ (pow_pos hd 3) (pow_pos hr 3)).mp hInverse)
      have hSquared : r ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hr.le hLe 2
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hProduct) (sub_nonneg.mpr hSquared)
  have hStrict : F 3 3 < 0 := by
    simp only [F, hA₃, one_mul, newtonDistance_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
    exact neg_lt_zero.mpr (pow_pos hr 2)
  have hRow (i : Fin 4) : (∑ j, F i j) ≤ 0 := Finset.sum_nonpos fun j _ => hEntry i j
  have hRowStrict : (∑ j, F 3 j) < 0 := by
    simpa using (Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hEntry 3 j)
      ⟨3, Finset.mem_univ 3, hStrict⟩)
  have hTotal : (∑ i, ∑ j, F i j) < 0 := by
    simpa using (Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hRow i)
      ⟨3, Finset.mem_univ 3, hRowStrict⟩)
  exact hTotal.ne hSum

end SaariVerification
