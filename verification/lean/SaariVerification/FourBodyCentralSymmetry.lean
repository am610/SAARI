import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import SaariVerification.FourBodyDziobek
import SaariVerification.PositiveDistanceGramRealization

namespace SaariVerification

open Set Filter Topology
open scoped BigOperators

private noncomputable def negativeInverseCube (x : ℝ) : ℝ := -(x ^ (-(3 / 2) : ℝ))

private theorem negativeInverseCube_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt negativeInverseCube ((3 / 2 : ℝ) * x ^ (-(5 / 2) : ℝ)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx.ne')).neg
  convert h using 1 <;> norm_num [negativeInverseCube]

private theorem negativeInverseCube_strictConcave : StrictConcaveOn ℝ (Ioi 0) negativeInverseCube := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi _) (fun x hx =>
    (negativeInverseCube_deriv hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hFirst : deriv negativeInverseCube =ᶠ[𝓝 x] fun y => (3 / 2 : ℝ) * y ^ (-(5 / 2) : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (negativeInverseCube_deriv hy).deriv
  have hSecond := ((Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ)) (Or.inl (show 0 < x from hx).ne')).const_mul
    (3 / 2 : ℝ)).congr_of_eventuallyEq hFirst
  change deriv (deriv negativeInverseCube) x < 0
  rw [hSecond.deriv]
  exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by norm_num)
    (Real.rpow_pos_of_pos hx _))

private theorem negativeInverseCube_sq {x : ℝ} (hx : 0 ≤ x) :
    negativeInverseCube (x ^ 2) = -((x ^ 3)⁻¹) := by
  unfold negativeInverseCube
  rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * -(3 / 2) = -(3 : ℝ) by norm_num,
    Real.rpow_neg hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem negativeInverseCube_strictMono : StrictMonoOn negativeInverseCube (Ioi 0) := by
  intro a ha b _ hab
  exact neg_lt_neg (Real.rpow_lt_rpow_of_exponent_neg ha hab (by norm_num))

private def rowDet (a b c A B C : ℝ) : ℝ := (b - a) * (C - A) - (c - a) * (B - A)

private theorem rowDet_inverseCube_of_lt {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    rowDet a b c (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) < 0 := by
  have h := negativeInverseCube_strictConcave.slope_anti_adjacent ha (ha.trans (hab.trans hbc)) hab hbc
  have hMul := (div_lt_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr hab)).mp h
  unfold rowDet
  nlinarith only [hMul]

private theorem rowDet_inverseCube_descending {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    0 < rowDet a b c (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) := by
  have h := rowDet_inverseCube_of_lt hc hcb hba
  unfold rowDet at h ⊢
  nlinarith only [h]

private theorem albouy_rowDet_identity (a b c d e f p q r s μ ξ : ℝ)
    (hs : p + q + r + s = 0)
    (h1 : q * a + r * b + s * c = p * a + r * d + s * e)
    (h2 : q * a + r * b + s * c = p * b + q * d + s * f)
    (h3 : q * a + r * b + s * c = p * c + q * e + r * f) :
    rowDet a b c (μ * (p * q) + ξ) (μ * (p * r) + ξ) (μ * (p * s) + ξ) +
      rowDet f e d (μ * (p * q) + ξ) (μ * (p * r) + ξ) (μ * (p * s) + ξ) =
      2 * rowDet f e d (μ * (r * s) + ξ) (μ * (q * s) + ξ) (μ * (q * r) + ξ) := by
  have hs' : s = -p - q - r := by linarith only [hs]
  subst s
  unfold rowDet
  linear_combination μ * ((-p - q - 2 * r) * h1 + (p + 2 * q + r) * h2 + (-q + r) * h3)

private theorem affineDependence_rows (x y A : Fin 4 → ℝ) (hA : ∑ i, A i = 0)
    (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0) (i : Fin 4) :
    (∑ j, A j * squaredDistance (x i, y i) (x j, y j)) = ∑ j, A j * (x j ^ 2 + y j ^ 2) := by
  simp only [Fin.sum_univ_four, squaredDistance] at hA hX hY ⊢
  linear_combination (x i ^ 2 + y i ^ 2) * hA - 2 * x i * hX - 2 * y i * hY

private noncomputable def squaredEdge (x y : Fin 4 → ℝ) (i j : Fin 4) : ℝ := newtonDistance x y i j ^ 2

private theorem negativeInverseCube_dziobek (x y A : Fin 4 → ℝ) {lam κ : ℝ}
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    (i j : Fin 4) (hij : i ≠ j) :
    negativeInverseCube (squaredEdge x y i j) = (-κ) * (A i * A j) - lam / 4 := by
  have hd₀ : 0 ≤ newtonDistance x y i j := Real.sqrt_nonneg _
  unfold squaredEdge
  rw [negativeInverseCube_sq hd₀]
  linear_combination -(hD i j hij)

private theorem albouy_row_identity_of_dziobek (x y A : Fin 4 → ℝ) {lam κ : ℝ}
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j) :
    let d := squaredEdge x y
    let w (i j : Fin 4) := negativeInverseCube (d i j)
    rowDet (d 0 1) (d 0 2) (d 0 3) (w 0 1) (w 0 2) (w 0 3) +
      rowDet (d 2 3) (d 1 3) (d 1 2) (w 0 1) (w 0 2) (w 0 3) =
      2 * rowDet (d 2 3) (d 1 3) (d 1 2) (w 2 3) (w 1 3) (w 1 2) := by
  intro d w
  have hRow (i j : Fin 4) : (∑ k, A k * d i k) = ∑ k, A k * d j k := by
    simpa only [d, squaredEdge, newtonDistance_sq] using
      (affineDependence_rows x y A hA hX hY i).trans (affineDependence_rows x y A hA hX hY j).symm
  have hSelf (i : Fin 4) : d i i = 0 := by simp [d, squaredEdge]
  have hSwap (i j : Fin 4) : d i j = d j i := by dsimp only [d, squaredEdge]; rw [newtonDistance_comm x y i j]
  have h1 : A 1 * d 0 1 + A 2 * d 0 2 + A 3 * d 0 3 = A 0 * d 0 1 + A 2 * d 1 2 + A 3 * d 1 3 := by
    simpa only [Fin.sum_univ_four, hSwap 1 0, hSelf, mul_zero, zero_add, add_zero] using hRow 0 1
  have h2 : A 1 * d 0 1 + A 2 * d 0 2 + A 3 * d 0 3 = A 0 * d 0 2 + A 1 * d 1 2 + A 3 * d 2 3 := by
    simpa only [Fin.sum_univ_four, hSwap 2 0, hSwap 2 1, hSelf, mul_zero, zero_add, add_zero] using hRow 0 2
  have h3 : A 1 * d 0 1 + A 2 * d 0 2 + A 3 * d 0 3 = A 0 * d 0 3 + A 1 * d 1 3 + A 2 * d 2 3 := by
    simpa only [Fin.sum_univ_four, hSwap 3 0, hSwap 3 1, hSwap 3 2, hSelf, mul_zero, zero_add, add_zero] using hRow 0 3
  have hSum : A 0 + A 1 + A 2 + A 3 = 0 := by simpa only [Fin.sum_univ_four] using hA
  dsimp only [w, d]
  rw [negativeInverseCube_dziobek x y A hD 0 1 (by decide), negativeInverseCube_dziobek x y A hD 0 2 (by decide),
    negativeInverseCube_dziobek x y A hD 0 3 (by decide), negativeInverseCube_dziobek x y A hD 1 2 (by decide),
    negativeInverseCube_dziobek x y A hD 1 3 (by decide), negativeInverseCube_dziobek x y A hD 2 3 (by decide)]
  simpa only [sub_eq_add_neg] using albouy_rowDet_identity _ _ _ _ _ _ _ _ _ _ (-κ) (-(lam / 4)) hSum h1 h2 h3

private theorem albouy_convex_row_contradiction {a b c d e f : ℝ}
    (hc : 0 < c) (he : 0 < e) (hcb : c < b) (hba : b < a) (hed : e ≤ d) (hdf : d < f)
    (hRow : rowDet a b c (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) +
      rowDet f e d (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) =
      2 * rowDet f e d (negativeInverseCube f) (negativeInverseCube e) (negativeInverseCube d)) : False := by
  let A := negativeInverseCube a
  let B := negativeInverseCube b
  let C := negativeInverseCube c
  have hAB : B < A := negativeInverseCube_strictMono (hc.trans hcb) (hc.trans (hcb.trans hba)) hba
  have hBC : C < B := negativeInverseCube_strictMono hc (hc.trans hcb) hcb
  have hFirst : 0 < rowDet a b c A B C := rowDet_inverseCube_descending hc hcb hba
  have hSecond : 0 < rowDet f e d A B C := by
    have hEq : rowDet f e d A B C = (f - d) * (B - C) + (d - e) * (A - C) := by
      unfold rowDet
      ring
    rw [hEq]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hdf) (sub_pos.mpr hBC))
      (mul_nonneg (sub_nonneg.mpr hed) (sub_nonneg.mpr (hBC.trans hAB).le))
  have hThird : rowDet f e d (negativeInverseCube f) (negativeInverseCube e) (negativeInverseCube d) ≤ 0 := by
    rcases hed.lt_or_eq with h | h
    · have hh := (rowDet_inverseCube_of_lt he h hdf).le
      unfold rowDet at hh ⊢
      nlinarith only [hh]
    · subst d
      unfold rowDet
      ring_nf
      exact le_rfl
  change rowDet a b c A B C + rowDet f e d A B C = _ at hRow
  linarith only [hFirst, hSecond, hThird, hRow]

private theorem albouy_concave_row_contradiction {a b c d e f p q r s μ ξ : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (had : a < d) (hde : d < e) (hef : e < f)
    (hq : 0 < q) (hqr : q < r) (hrs : r < s) (hp : p + q + r + s = 0) (hμ : 0 < μ)
    (hA : negativeInverseCube a = μ * (p * q) + ξ) (hB : negativeInverseCube b = μ * (p * r) + ξ)
    (hC : negativeInverseCube c = μ * (p * s) + ξ) (hD : negativeInverseCube d = μ * (q * r) + ξ)
    (hE : negativeInverseCube e = μ * (q * s) + ξ) (hF : negativeInverseCube f = μ * (r * s) + ξ)
    (hRow : rowDet a b c (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) +
      rowDet f e d (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) =
      2 * rowDet f e d (negativeInverseCube f) (negativeInverseCube e) (negativeInverseCube d)) : False := by
  let A := negativeInverseCube a
  let B := negativeInverseCube b
  let C := negativeInverseCube c
  let D := negativeInverseCube d
  let E := negativeInverseCube e
  let F := negativeInverseCube f
  have hd := hc.trans (hcb.trans (hba.trans had))
  have hDE : D < E := negativeInverseCube_strictMono hd (hd.trans hde) hde
  have hFirst : 0 < rowDet a b c A B C := rowDet_inverseCube_descending hc hcb hba
  have hThird : 0 < rowDet f e d F E D := rowDet_inverseCube_descending hd hde hef
  have hp' : p < 0 := by linarith only [hp, hq, hqr, hrs]
  have hShift : 2 * E - 2 * D - B + C = μ * ((2 * q + p) * (s - r)) := by
    change 2 * negativeInverseCube e - 2 * negativeInverseCube d - negativeInverseCube b +
      negativeInverseCube c = _
    rw [hE, hD, hB, hC]
    ring
  have hShift' : 2 * E - 2 * D - B + C < 0 := by
    rw [hShift]
    have hn : 2 * q + p < 0 := by linarith only [hp, hqr, hrs, hq]
    exact mul_neg_of_pos_of_neg hμ (mul_neg_of_neg_of_pos hn (sub_pos.mpr hrs))
  have hDet : rowDet F E D A B C = μ ^ 2 * (-p * ((r - q) * (s - q) * (s - r))) := by
    change rowDet (negativeInverseCube f) (negativeInverseCube e) (negativeInverseCube d)
      (negativeInverseCube a) (negativeInverseCube b) (negativeInverseCube c) = _
    rw [hF, hE, hD, hA, hB, hC]
    unfold rowDet
    ring
  have hDet' : 0 < rowDet F E D A B C := by
    rw [hDet]
    exact mul_pos (sq_pos_of_pos hμ) (mul_pos (neg_pos.mpr hp')
      (mul_pos (mul_pos (sub_pos.mpr hqr) (sub_pos.mpr (hqr.trans hrs))) (sub_pos.mpr hrs)))
  let t := (e - d) / (E - D)
  let z := f - e - t * (F - E)
  have ht : 0 < t := div_pos (sub_pos.mpr hde) (sub_pos.mpr hDE)
  have hE' : e = d + t * (E - D) := by
    unfold t
    field_simp [(sub_pos.mpr hDE).ne']
  have hF' : f = e + t * (F - E) + z := by dsimp only [z]; ring
  have hThirdEq : rowDet f e d F E D = z * (E - D) := by
    rw [hF', hE']
    unfold rowDet
    ring
  have hz : 0 < z := (mul_pos_iff_of_pos_right (sub_pos.mpr hDE)).mp (hThirdEq ▸ hThird)
  have hTotal : 2 * rowDet f e d F E D - rowDet f e d A B C =
      -t * rowDet F E D A B C + z * (2 * E - 2 * D - B + C) := by
    rw [hF', hE']
    unfold rowDet
    ring
  have hNegative : 2 * rowDet f e d F E D - rowDet f e d A B C < 0 := by
    rw [hTotal]
    exact add_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hDet') (mul_neg_of_pos_of_neg hz hShift')
  change rowDet a b c A B C + rowDet f e d A B C = 2 * rowDet f e d F E D at hRow
  linarith only [hNegative, hFirst, hRow]

/-- The ordered nonsymmetric case in Albouy's four-body symmetry
argument contradicts the affine distance rows and strict concavity of
the negative inverse cube as a function of squared distance. -/
theorem fourBody_dziobek_sorted_contradiction (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    (hpq : A 0 < A 1) (hqr : A 1 < A 2) (hrs : A 2 < A 3) (hExtreme : A 0 + A 3 < 0) : False := by
  let ds := squaredEdge x y
  let a := ds 0 1
  let b := ds 0 2
  let c := ds 0 3
  let d := ds 1 2
  let e := ds 1 3
  let f := ds 2 3
  let p := A 0
  let q := A 1
  let r := A 2
  let s := A 3
  let μ := -κ
  let ξ := -(lam / 4)
  have hμ : 0 < μ := neg_pos.mpr hκ
  have hSum : p + q + r + s = 0 := by simpa only [Fin.sum_univ_four] using hA
  have hPos (i j : Fin 4) (h : i ≠ j) : 0 < ds i j := pow_pos (newtonDistance_pos _ _ _ _ (hDistinct i j h)) 2
  have hc : 0 < c := hPos 0 3 (by decide)
  have hCube (i j : Fin 4) (h : i ≠ j) : negativeInverseCube (ds i j) = μ * (A i * A j) + ξ := by
    simpa only [sub_eq_add_neg] using negativeInverseCube_dziobek x y A hD i j h
  have ha : negativeInverseCube a = μ * (p * q) + ξ := hCube 0 1 (by decide)
  have hb : negativeInverseCube b = μ * (p * r) + ξ := hCube 0 2 (by decide)
  have hc' : negativeInverseCube c = μ * (p * s) + ξ := hCube 0 3 (by decide)
  have hd : negativeInverseCube d = μ * (q * r) + ξ := hCube 1 2 (by decide)
  have he : negativeInverseCube e = μ * (q * s) + ξ := hCube 1 3 (by decide)
  have hf : negativeInverseCube f = μ * (r * s) + ξ := hCube 2 3 (by decide)
  have hIdentity := albouy_row_identity_of_dziobek x y A hA hX hY hD
  have hlt {u v α β : ℝ} (hu : 0 < u) (hv : 0 < v)
      (hα : negativeInverseCube u = μ * α + ξ) (hβ : negativeInverseCube v = μ * β + ξ) (h : α < β) : u < v := by
    apply lt_of_not_ge
    intro hn
    have hm := negativeInverseCube_strictMono.monotoneOn hv hu hn
    rw [hα, hβ] at hm
    linarith only [hm, mul_lt_mul_of_pos_left h hμ]
  have hle {u v α β : ℝ} (hu : 0 < u) (hv : 0 < v)
      (hα : negativeInverseCube u = μ * α + ξ) (hβ : negativeInverseCube v = μ * β + ξ) (h : α ≤ β) : u ≤ v := by
    apply le_of_not_gt
    intro hn
    have hm := negativeInverseCube_strictMono hv hu hn
    rw [hα, hβ] at hm
    linarith only [hm, mul_le_mul_of_nonneg_left h hμ.le]
  have hpq' : p < q := hpq
  have hqr' : q < r := hqr
  have hrs' : r < s := hrs
  have hExt : p + s < 0 := hExtreme
  have hMiddle : 0 < q + r := by linarith only [hSum, hExt]
  have hr : 0 < r := by linarith only [hMiddle, hqr']
  have hs : 0 < s := hr.trans hrs'
  have hp : p < 0 := by linarith only [hExt, hs]
  have hcb : c < b := hlt hc (hPos 0 2 (by decide)) hc' hb (mul_lt_mul_of_neg_left hrs' hp)
  by_cases hq : q ≤ 0
  · have hDiff1 : q * s - p * r = (q + r) * (r + s) := by linear_combination -r * hSum
    have hDiff2 : r * s - p * q = (q + r) * (q + s) := by linear_combination -q * hSum
    have hBE : p * r < q * s := by
      linarith only [hDiff1, mul_pos hMiddle (add_pos hr hs)]
    have hAF : p * q < r * s := by
      have hqs : 0 < q + s := by linarith only [hMiddle, hrs']
      linarith only [hDiff2, mul_pos hMiddle hqs]
    have hDA : q * r ≤ p * q := by
      simpa only [mul_comm] using mul_le_mul_of_nonpos_left (hpq'.trans hqr').le hq
    have hbe := hlt (hPos 0 2 (by decide)) (hPos 1 3 (by decide)) hb he hBE
    have hed := hle (hPos 1 3 (by decide)) (hPos 1 2 (by decide)) he hd (mul_le_mul_of_nonpos_left hrs'.le hq)
    have hda := hle (hPos 1 2 (by decide)) (hPos 0 1 (by decide)) hd ha hDA
    have haf := hlt (hPos 0 1 (by decide)) (hPos 2 3 (by decide)) ha hf hAF
    exact albouy_convex_row_contradiction hc (hPos 1 3 (by decide)) hcb (hbe.trans_le (hed.trans hda))
      hed (hda.trans_lt haf) hIdentity
  · have hq' := lt_of_not_ge hq
    have hAD : p * q < q * r := by
      have hh := mul_lt_mul_of_pos_right (hpq'.trans hqr') hq'
      rwa [mul_comm r q] at hh
    have hEF : q * s < r * s := mul_lt_mul_of_pos_right hqr' hs
    exact albouy_concave_row_contradiction hc hcb
      (hlt (hPos 0 2 (by decide)) (hPos 0 1 (by decide)) hb ha (mul_lt_mul_of_neg_left hqr' hp))
      (hlt (hPos 0 1 (by decide)) (hPos 1 2 (by decide)) ha hd hAD)
      (hlt (hPos 1 2 (by decide)) (hPos 1 3 (by decide)) hd he (mul_lt_mul_of_pos_left hrs' hq'))
      (hlt (hPos 1 3 (by decide)) (hPos 2 3 (by decide)) he hf hEF) hq' hqr' hrs' hSum hμ ha hb hc' hd he hf hIdentity

/-- The affine-dependence coefficients of an equal-mass Dziobek
configuration admit a nonidentity permutation preserving them up to a
common sign. -/
theorem fourBody_dziobek_has_coefficient_symmetry (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j) :
    ∃ e : Equiv.Perm (Fin 4), e ≠ 1 ∧ ∃ t : ℝ, t ^ 2 = 1 ∧ ∀ i, A (e i) = t * A i := by
  classical
  by_cases hInj : Function.Injective A
  · have hOrdered (e : Equiv.Perm (Fin 4)) (t : ℝ) (ht : t ^ 2 = 1)
        (h₀ : t * A (e 0) < t * A (e 1)) (h₁ : t * A (e 1) < t * A (e 2))
        (h₂ : t * A (e 2) < t * A (e 3)) : ¬(t * A (e 0) + t * A (e 3) < 0) := by
      intro h
      let C (i : Fin 4) := t * A (e i)
      have hC : ∑ i, C i = 0 := by simp only [C, ← Finset.mul_sum, Equiv.sum_comp e A, hA, mul_zero]
      have hCX : ∑ i, C i * (x ∘ e) i = 0 := by
        simp only [C, Function.comp_apply, mul_assoc, ← Finset.mul_sum, Equiv.sum_comp e (fun i => A i * x i), hX, mul_zero]
      have hCY : ∑ i, C i * (y ∘ e) i = 0 := by
        simp only [C, Function.comp_apply, mul_assoc, ← Finset.mul_sum, Equiv.sum_comp e (fun i => A i * y i), hY, mul_zero]
      have hCD (i j : Fin 4) (hij : i ≠ j) :
          (newtonDistance (x ∘ e) (y ∘ e) i j ^ 3)⁻¹ - lam / 4 = κ * C i * C j := by
        change (newtonDistance x y (e i) (e j) ^ 3)⁻¹ - lam / 4 = _
        rw [hD _ _ (e.injective.ne hij)]
        calc
          _ = t ^ 2 * (κ * A (e i) * A (e j)) := by rw [ht, one_mul]
          _ = _ := by dsimp only [C]; ring
      exact fourBody_dziobek_sorted_contradiction (x ∘ e) (y ∘ e) C hκ hC hCX hCY
        (fun i j hij => hDistinct (e i) (e j) (e.injective.ne hij)) hCD h₀ h₁ h₂ h
    let e := Tuple.sort A
    let B (i : Fin 4) := A (e i)
    have hB : StrictMono B := by
      intro i j hij
      exact lt_of_le_of_ne (Tuple.monotone_sort A hij.le) ((hInj.comp e.injective).ne hij.ne)
    have hSum : B 0 + B 1 + B 2 + B 3 = 0 := by
      have h := (Equiv.sum_comp e A).trans hA
      simpa only [Fin.sum_univ_four] using h
    have hExtreme : B 0 + B 3 = 0 := by
      rcases lt_trichotomy (B 0 + B 3) 0 with h | h | h
      · exact False.elim (hOrdered e 1 (by norm_num) (by simpa only [one_mul] using hB (by decide : (0 : Fin 4) < 1))
          (by simpa only [one_mul] using hB (by decide : (1 : Fin 4) < 2))
          (by simpa only [one_mul] using hB (by decide : (2 : Fin 4) < 3)) (by simpa only [one_mul] using h))
      · exact h
      · let e' := Fin.revPerm.trans e
        have hRev : StrictMono (fun i : Fin 4 => (-1 : ℝ) * A (e' i)) := by
          intro i j hij
          exact mul_lt_mul_of_neg_left (hB (by exact (Fin.rev_lt_rev).mpr hij)) (by norm_num)
        have hNeg : (-1 : ℝ) * A (e' 0) + (-1 : ℝ) * A (e' 3) < 0 := by
          change (-1 : ℝ) * B 3 + (-1 : ℝ) * B 0 < 0
          linarith only [h]
        exact False.elim (hOrdered e' (-1) (by norm_num) (hRev (by decide : (0 : Fin 4) < 1))
          (hRev (by decide : (1 : Fin 4) < 2)) (hRev (by decide : (2 : Fin 4) < 3)) hNeg)
    have hNeg (i : Fin 4) : B i.rev = -B i := by
      fin_cases i
      · change B 3 = -B 0; linarith only [hExtreme]
      · change B 2 = -B 1; linarith only [hExtreme, hSum]
      · change B 1 = -B 2; linarith only [hExtreme, hSum]
      · change B 0 = -B 3; linarith only [hExtreme]
    let σ := (e.symm.trans Fin.revPerm).trans e
    refine ⟨σ, ?_, -1, by norm_num, ?_⟩
    · intro h
      have he := congrArg (fun u : Equiv.Perm (Fin 4) => u (e 0)) h
      change e (e.symm (e 0)).rev = e 0 at he
      rw [e.symm_apply_apply] at he
      exact (by decide : (3 : Fin 4) ≠ 0) (e.injective he)
    · intro i
      change B (e.symm i).rev = (-1 : ℝ) * A i
      rw [hNeg, neg_one_mul]
      change -A (e (e.symm i)) = -A i
      rw [e.apply_symm_apply]
  · have hex : ∃ i j, i ≠ j ∧ A i = A j := by
      by_contra h
      apply hInj
      intro i j he
      by_contra hh
      exact h ⟨i, j, hh, he⟩
    obtain ⟨i, j, hij, he⟩ := hex
    refine ⟨Equiv.swap i j, ?_, 1, by norm_num, ?_⟩
    · intro h
      have h' := congrArg (fun σ : Equiv.Perm (Fin 4) => σ i) h
      exact hij (by simpa only [Equiv.swap_apply_left] using h'.symm)
    · intro k
      by_cases hki : k = i
      · subst k; simpa only [Equiv.swap_apply_left, one_mul] using he.symm
      by_cases hkj : k = j
      · subst k; simpa only [Equiv.swap_apply_right, one_mul] using he
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj, one_mul]

/-- Distance symmetry for a centered four-body central configuration of
equal masses with a spanning triangle. -/
theorem fourBody_central_has_distance_symmetry (x y : Fin 4 → ℝ) {lam : ℝ} (hLam : 0 < lam)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hTriangle : (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) ≠ 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i) :
    ∃ e : Equiv.Perm (Fin 4), e ≠ 1 ∧ ∀ i j, newtonDistance x y (e i) (e j) = newtonDistance x y i j := by
  obtain ⟨A, κ, hA₃, hA, hX, hY, hD⟩ := fourBody_dziobek x y lam hx hy hTriangle hAx hAy
  have hκ := fourBody_dziobek_coefficient_neg x y A hLam hA₃ hA hX hY hDistinct hD
  obtain ⟨e, he, t, ht, hCoeff⟩ := fourBody_dziobek_has_coefficient_symmetry x y A hκ hA hX hY hDistinct hD
  refine ⟨e, he, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j; simp
  let a := newtonDistance x y (e i) (e j)
  let b := newtonDistance x y i j
  have ha' : (a ^ 3)⁻¹ - lam / 4 = κ * A (e i) * A (e j) := hD _ _ (e.injective.ne hij)
  have hb' : (b ^ 3)⁻¹ - lam / 4 = κ * A i * A j := hD i j hij
  have he' : κ * A (e i) * A (e j) = κ * A i * A j := by
    rw [hCoeff i, hCoeff j]
    linear_combination (κ * A i * A j) * ht
  have hInv : (a ^ 3)⁻¹ = (b ^ 3)⁻¹ := by linarith only [ha', hb', he']
  have hCube : a ^ 3 = b ^ 3 := inv_injective hInv
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hPow := pow_le_pow_iff_left₀ ha hb (by decide : (3 : ℕ) ≠ 0)
  have hPow' := pow_le_pow_iff_left₀ hb ha (by decide : (3 : ℕ) ≠ 0)
  exact le_antisymm (hPow.mp hCube.le) (hPow'.mp hCube.ge)

private theorem convex_dziobek_eq_positive_pair (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    (h₀ : A 0 ≤ A 1) (h₁ : A 1 < 0) (h₂ : 0 < A 2) (h₃ : A 2 ≤ A 3) : A 2 = A 3 := by
  by_contra hn
  have h₂₃ := lt_of_le_of_ne h₃ hn
  have h₀₀ := h₀.trans_lt h₁
  have h₃₀ := h₂.trans h₂₃
  have hPos (i j : Fin 4) (hij : i ≠ j) : 0 < squaredEdge x y i j :=
    pow_pos (newtonDistance_pos _ _ _ _ (hDistinct i j hij)) 2
  have hLT (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) (h : A i * A j < A k * A l) :
      squaredEdge x y i j < squaredEdge x y k l := by
    apply lt_of_not_ge
    intro he
    have hm := negativeInverseCube_strictMono.monotoneOn (hPos k l hkl) (hPos i j hij) he
    rw [negativeInverseCube_dziobek x y A hD i j hij, negativeInverseCube_dziobek x y A hD k l hkl] at hm
    linarith only [hm, mul_lt_mul_of_pos_left h (neg_pos.mpr hκ)]
  have hLE (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) (h : A i * A j ≤ A k * A l) :
      squaredEdge x y i j ≤ squaredEdge x y k l := by
    apply le_of_not_gt
    intro he
    have hm := negativeInverseCube_strictMono (hPos k l hkl) (hPos i j hij) he
    rw [negativeInverseCube_dziobek x y A hD i j hij, negativeInverseCube_dziobek x y A hD k l hkl] at hm
    linarith only [hm, mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hκ.le)]
  have hcb := hLT 0 3 0 2 (by decide) (by decide) (mul_lt_mul_of_neg_left h₂₃ h₀₀)
  have hba := hLT 0 2 0 1 (by decide) (by decide) (mul_lt_mul_of_neg_left (h₁.trans h₂) h₀₀)
  have hed := hLE 1 3 1 2 (by decide) (by decide) (mul_le_mul_of_nonpos_left h₃ h₁.le)
  have hdf := hLT 1 2 2 3 (by decide) (by decide)
    ((mul_neg_of_neg_of_pos h₁ h₂).trans (mul_pos h₂ h₃₀))
  exact albouy_convex_row_contradiction (hPos 0 3 (by decide)) (hPos 1 3 (by decide)) hcb hba hed hdf
    (albouy_row_identity_of_dziobek x y A hA hX hY hD)

/-- With two strictly negative and two strictly positive coefficients,
the Dziobek equations force equality inside each sign pair. -/
theorem fourBody_convex_dziobek_pairs_eq (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    (h₀ : A 0 ≤ A 1) (h₁ : A 1 < 0) (h₂ : 0 < A 2) (h₃ : A 2 ≤ A 3) : A 0 = A 1 ∧ A 2 = A 3 := by
  refine ⟨?_, convex_dziobek_eq_positive_pair x y A hκ hA hX hY hDistinct hD h₀ h₁ h₂ h₃⟩
  let e : Equiv.Perm (Fin 4) := Fin.revPerm
  let B (i : Fin 4) := - A (e i)
  have hB : ∑ i, B i = 0 := by simp only [B, Finset.sum_neg_distrib, Equiv.sum_comp e A, hA, neg_zero]
  have hBX : ∑ i, B i * (x ∘ e) i = 0 := by
    simp only [B, Function.comp_apply, neg_mul, Finset.sum_neg_distrib, Equiv.sum_comp e (fun i => A i * x i), hX, neg_zero]
  have hBY : ∑ i, B i * (y ∘ e) i = 0 := by
    simp only [B, Function.comp_apply, neg_mul, Finset.sum_neg_distrib, Equiv.sum_comp e (fun i => A i * y i), hY, neg_zero]
  have hBD (i j : Fin 4) (hij : i ≠ j) :
      (newtonDistance (x ∘ e) (y ∘ e) i j ^ 3)⁻¹ - lam / 4 = κ * B i * B j := by
    change (newtonDistance x y (e i) (e j) ^ 3)⁻¹ - lam / 4 = _
    rw [hD _ _ (e.injective.ne hij)]
    dsimp only [B]
    ring
  have h := convex_dziobek_eq_positive_pair (x ∘ e) (y ∘ e) B hκ hB hBX hBY
    (fun i j hij => hDistinct _ _ (e.injective.ne hij)) hBD
    (show (-A 3 : ℝ) ≤ -A 2 from neg_le_neg h₃) (show -A 2 < 0 from neg_lt_zero.mpr h₂)
    (show 0 < -A 1 from neg_pos.mpr h₁) (show -A 1 ≤ -A 0 from neg_le_neg h₀)
  change -A 1 = -A 0 at h
  exact (neg_injective h).symm

private theorem two_body_affine_eq_zero {a b x₁ x₂ y₁ y₂ : ℝ}
    (hDistinct : (x₁, y₁) ≠ (x₂, y₂)) (hA : a + b = 0)
    (hX : a * x₁ + b * x₂ = 0) (hY : a * y₁ + b * y₂ = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra h
    have hx : a * (x₁ - x₂) = 0 := by linear_combination hX - x₂ * hA
    have hy : a * (y₁ - y₂) = 0 := by linear_combination hY - y₂ * hA
    exact hDistinct (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h)))
  exact ⟨ha, by linarith only [ha, hA]⟩

private theorem dziobek_last_coefficient_ne_zero (x y A : Fin 4 → ℝ) {lam κ : ℝ}
    (hNZ : ∃ i, A i ≠ 0) (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j) : A 3 ≠ 0 := by
  intro h3
  simp only [Fin.sum_univ_four, h3, zero_mul, add_zero] at hA hX hY
  have h0 : A 0 ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_add] at hA hX hY
    obtain ⟨h1, h2⟩ := two_body_affine_eq_zero (hDistinct 1 2 (by decide)) hA hX hY
    obtain ⟨i, hi⟩ := hNZ
    fin_cases i <;> contradiction
  have h1 : A 1 ≠ 0 := by
    intro h
    simp only [h, zero_mul, add_zero] at hA hX hY
    exact h0 (two_body_affine_eq_zero (hDistinct 0 2 (by decide)) hA hX hY).1
  have hEqual (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) : squaredEdge x y i 3 = squaredEdge x y j 3 := by
    have hPos (k : Fin 4) (hk : k ≠ 3) : 0 < squaredEdge x y k 3 :=
      pow_pos (newtonDistance_pos _ _ _ _ (hDistinct k 3 hk)) 2
    apply negativeInverseCube_strictMono.injOn (hPos i hi) (hPos j hj)
    rw [negativeInverseCube_dziobek x y A hD i 3 hi, negativeInverseCube_dziobek x y A hD j 3 hj, h3]
    ring
  have hX' : A 2 * (x 2 - x 3) = -A 0 * (x 0 - x 3) - A 1 * (x 1 - x 3) := by
    linear_combination hX - x 3 * hA
  have hY' : A 2 * (y 2 - y 3) = -A 0 * (y 0 - y 3) - A 1 * (y 1 - y 3) := by
    linear_combination hY - y 3 * hA
  have hGeometry : A 2 ^ 2 * squaredEdge x y 2 3 =
      (A 0 + A 1) * (A 0 * squaredEdge x y 0 3 + A 1 * squaredEdge x y 1 3) -
      A 0 * A 1 * squaredEdge x y 0 1 := by
    simp only [squaredEdge, newtonDistance_sq, squaredDistance]
    linear_combination (congrArg (fun t : ℝ => t ^ 2) hX') + (congrArg (fun t : ℝ => t ^ 2) hY')
  rw [hEqual 2 0 (by decide) (by decide), hEqual 1 0 (by decide) (by decide),
    show A 2 = -(A 0 + A 1) by linarith only [hA]] at hGeometry
  have hZero : A 0 * A 1 * squaredEdge x y 0 1 = 0 := by linear_combination hGeometry
  exact (mul_ne_zero (mul_ne_zero h0 h1) (pow_ne_zero 2 (newtonDistance_pos _ _ _ _ (hDistinct 0 1 (by decide))).ne')) hZero

/-- A nontrivial affine dependence in a planar Dziobek configuration
has no zero coefficient. -/
theorem fourBody_dziobek_coefficients_ne_zero (x y A : Fin 4 → ℝ) {lam κ : ℝ}
    (hNZ : ∃ i, A i ≠ 0) (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j) (i : Fin 4) : A i ≠ 0 := by
  classical
  let e := Equiv.swap 3 i
  let B := A ∘ e
  have hB : ∑ j, B j = 0 := (Equiv.sum_comp e A).trans hA
  have hBX : ∑ j, B j * (x ∘ e) j = 0 := (Equiv.sum_comp e (fun j => A j * x j)).trans hX
  have hBY : ∑ j, B j * (y ∘ e) j = 0 := (Equiv.sum_comp e (fun j => A j * y j)).trans hY
  obtain ⟨j, hj⟩ := hNZ
  have hBNZ : ∃ k, B k ≠ 0 := ⟨e.symm j, by simpa only [B, Function.comp_apply, e.apply_symm_apply] using hj⟩
  have h := dziobek_last_coefficient_ne_zero (x ∘ e) (y ∘ e) B hBNZ hB hBX hBY
    (fun j k hjk => hDistinct _ _ (e.injective.ne hjk)) (fun j k hjk => hD _ _ (e.injective.ne hjk))
  simpa only [B, Function.comp_apply, e, Equiv.swap_apply_left] using h

/-- In the convex central case, the like-sign pairs are the diagonals
of a square. At unit inertia the six squared lengths are fixed. -/
theorem fourBody_convex_unit_dziobek_square_profile (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hI : inertia x y = 1)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    (h₀ : A 0 ≤ A 1) (h₁ : A 1 < 0) (h₂ : 0 < A 2) (h₃ : A 2 ≤ A 3) :
    (fun i : Fin 6 => (fourShapeDistance x y i) ^ 2) = ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1] := by
  obtain ⟨h01, h23⟩ := fourBody_convex_dziobek_pairs_eq x y A hκ hA hX hY hDistinct hD h₀ h₁ h₂ h₃
  simp only [Fin.sum_univ_four, h01, h23] at hA hX hY
  have hOpp : A 3 = -A 1 := by linarith only [hA]
  have hMidX : x 1 = -x 0 ∧ x 3 = -x 2 := by
    simp only [Fin.sum_univ_four] at hx
    have hZero : A 1 * (2 * (x 0 + x 1)) = 0 := by
      rw [hOpp] at hX
      linear_combination hX + A 1 * hx
    have hPair := (mul_eq_zero.mp hZero).resolve_left h₁.ne
    constructor <;> linarith only [hPair, hx]
  have hMidY : y 1 = -y 0 ∧ y 3 = -y 2 := by
    simp only [Fin.sum_univ_four] at hy
    have hZero : A 1 * (2 * (y 0 + y 1)) = 0 := by
      rw [hOpp] at hY
      linear_combination hY + A 1 * hy
    have hPair := (mul_eq_zero.mp hZero).resolve_left h₁.ne
    constructor <;> linarith only [hPair, hy]
  have hEdgePos (i j : Fin 4) (hij : i ≠ j) : 0 < squaredEdge x y i j :=
    pow_pos (newtonDistance_pos _ _ _ _ (hDistinct i j hij)) 2
  have hDiag : squaredEdge x y 0 1 = squaredEdge x y 2 3 := by
    apply negativeInverseCube_strictMono.injOn (hEdgePos 0 1 (by decide)) (hEdgePos 2 3 (by decide))
    rw [negativeInverseCube_dziobek x y A hD 0 1 (by decide), negativeInverseCube_dziobek x y A hD 2 3 (by decide),
      h01, h23, hOpp]
    ring
  have hCross : squaredEdge x y 0 2 = squaredEdge x y 0 3 := by
    apply negativeInverseCube_strictMono.injOn (hEdgePos 0 2 (by decide)) (hEdgePos 0 3 (by decide))
    rw [negativeInverseCube_dziobek x y A hD 0 2 (by decide), negativeInverseCube_dziobek x y A hD 0 3 (by decide), h23]
  simp only [squaredEdge, newtonDistance_sq, squaredDistance, hMidX.1, hMidX.2, hMidY.1, hMidY.2] at hDiag hCross
  simp only [inertia, Fin.sum_univ_four, hMidX.1, hMidX.2, hMidY.1, hMidY.2, neg_sq] at hI
  funext i
  fin_cases i <;> change _ = _ <;>
    simp only [fourShapeDistance, newtonDistance_sq, squaredDistance, fourPairs] <;>
    norm_num [hMidX.1, hMidX.2, hMidY.1, hMidY.2, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] <;>
    nlinarith only [hDiag, hCross, hI]

/-- With one negative coefficient and three positive coefficients, two
positive coefficients agree. The bodies with these two labels are at
equal distances from both of the remaining bodies. -/
theorem fourBody_concave_dziobek_has_equal_positive_pair (x y A : Fin 4 → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    {j : Fin 4} (hj : A j < 0) (hOthers : ∀ i, i ≠ j → 0 < A i) :
    ∃ i k : Fin 4, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ A i = A k ∧
      ∀ l, i ≠ l → k ≠ l → newtonDistance x y i l = newtonDistance x y k l := by
  classical
  obtain ⟨e, he, t, ht, h⟩ := fourBody_dziobek_has_coefficient_symmetry x y A hκ hA hX hY hDistinct hD
  have ht' : t ^ 2 = (1 : ℝ) ^ 2 := by simpa only [one_pow] using ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with hOne | hNeg
  · have hMove : ∃ i, e i ≠ i := by
      by_contra hm
      apply he
      apply Equiv.ext
      intro i
      change e i = i
      exact not_not.mp fun hi => hm ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hMove
    have hVal : A (e i) = A i := by simpa only [hOne, one_mul] using h i
    have hij : i ≠ j := by
      intro eq
      subst j
      exact (not_lt_of_ge ((hOthers (e i) hi).le.trans_eq hVal)) hj
    have hej : e i ≠ j := by
      intro eq
      rw [eq] at hVal
      exact (not_lt_of_ge ((hOthers i hij).le.trans_eq hVal.symm)) hj
    exact ⟨i, e i, hi.symm, hij, hej, hVal.symm, fun l hil hel =>
      fourBody_distances_equal_of_dziobek_equal x y A lam κ hDistinct hD hil hel hVal.symm⟩
  · have heNeg (i : Fin 4) (hi : i ≠ j) : A (e i) < 0 := by
      rw [h, hNeg, neg_one_mul]
      exact neg_lt_zero.mpr (hOthers i hi)
    have heEq (i : Fin 4) (hi : i ≠ j) : e i = j := by
      by_cases hh : e i = j
      · exact hh
      · exact ((not_lt_of_ge (hOthers (e i) hh).le) (heNeg i hi)).elim
    have hPair : ∀ j : Fin 4, ∃ a b, a ≠ b ∧ a ≠ j ∧ b ≠ j := by decide
    obtain ⟨a, b, hab, ha, hb⟩ := hPair j
    exact (hab (e.injective ((heEq a ha).trans (heEq b hb).symm))).elim

end SaariVerification
