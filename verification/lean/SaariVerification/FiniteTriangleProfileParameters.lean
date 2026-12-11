import SaariVerification.FiniteTransverseTriangleJetProfiles
import SaariVerification.FiniteTransverseTriangleNormalizedShape

namespace SaariVerification

open scoped BigOperators

/-- The centered column with prescribed first two cyclic differences. -/
def triangleColumnFromDifferences {K : Type*} [Field K] (a b : K) : Fin 3 → K :=
  let x := -(2 * a + b) / 3
  ![x, x + a, x + a + b]

private theorem triangleColumnFromDifferences_eq {K : Type*} [Field K] [CharZero K]
    (x : Fin 3 → K) (hx : ∑ i, x i = 0) :
    triangleColumnFromDifferences (x 1 - x 0) (x 2 - x 1) = x := by
  rw [Fin.sum_univ_three] at hx
  have he : -(2 * (x 1 - x 0) + (x 2 - x 1)) / 3 = x 0 := by
    apply (div_eq_iff (by norm_num : (3 : K) ≠ 0)).mpr
    linear_combination -hx
  funext i
  fin_cases i
  · change -(2 * (x 1 - x 0) + (x 2 - x 1)) / 3 = x 0
    exact he
  · change -(2 * (x 1 - x 0) + (x 2 - x 1)) / 3 + (x 1 - x 0) = x 1
    rw [he]
    ring
  · change -(2 * (x 1 - x 0) + (x 2 - x 1)) / 3 + (x 1 - x 0) + (x 2 - x 1) = x 2
    rw [he]
    ring

/-- The reciprocal vector in the normalization with first signed length one. -/
def triangleNormalizedReciprocals {K : Type*} [Ring K] (r : K) : Fin 3 → K := ![1, r, -1 - r]

/-- The common centered column on a normalized proportional profile. -/
def triangleProportionalColumn {K : Type*} [Field K] (r : K) : Fin 3 → K :=
  let z := triangleNormalizedReciprocals r
  triangleColumnFromDifferences 1 (((z 2)⁻¹ ^ 2 - (z 1)⁻¹ ^ 2 - 1) / 2)

/-- The two centered columns on a normalized independent profile. -/
def triangleIndependentColumns {K : Type*} [Field K] (r : K) : (Fin 3 → K) × (Fin 3 → K) :=
  let z := triangleNormalizedReciprocals r
  let w (i : Fin 3) := z i ^ 3
  let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
  let v := W 1 / W 0
  (triangleColumnFromDifferences 1 ((z 1)⁻¹ ^ 2 / v), triangleColumnFromDifferences 1 v)

set_option maxHeartbeats 4700000 in
/-- Either normalized noncubic force profile fixes the leading circular
columns as rational expressions of a single reciprocal ratio. -/
theorem triangle_noncubic_columns_eq_parameters {K : Type*} [Field K] [CharZero K]
    (z x y : Fin 3 → K)
    (hz₀ : z 0 = 1) (hz : ∑ i, z i = 0) (hX : ∑ i, x i = 0) (hY : ∑ i, y i = 0)
    (hx : x 1 - x 0 = 1) (hy : y 1 - y 0 = 1)
    (hSq : ∀ i, (z i)⁻¹ ^ 2 = triangleEdgeProduct x y i) :
    let r := z 1
    let w (i : Fin 3) := z i ^ 3
    let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    ((q ^ 3 + 8 * s ^ 2 = 0 ∧ ∃ μ, ∀ i, triangleCircularDifferences y i = μ * triangleCircularDifferences x i) ∨
      (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 ∧
        (∀ i, W i ≠ 0) ∧ ∀ i, triangleCircularDifferences y i / triangleCircularDifferences y 0 = W i / W 0)) →
    z = triangleNormalizedReciprocals r ∧
      ((-(1 + r + r ^ 2) ^ 3 + 8 * (r * (1 + r)) ^ 2 = 0 ∧
          x = triangleProportionalColumn r ∧ y = triangleProportionalColumn r) ∨
        (((1 + r + r ^ 2) ^ 3 - 4 * (r * (1 + r)) ^ 2) ^ 2 - 7 * (r * (1 + r)) ^ 4 = 0 ∧
          x = (triangleIndependentColumns r).1 ∧ y = (triangleIndependentColumns r).2)) := by
  intro r w W q s h
  have hz₂ : z 2 = -1 - r := by
    rw [Fin.sum_univ_three, hz₀] at hz
    dsimp only [r]
    linear_combination hz
  have hzEq : z = triangleNormalizedReciprocals r := by
    funext i
    fin_cases i
    · exact hz₀
    · rfl
    · exact hz₂
  have hPoly := transverse_triangle_normalized_reciprocal_polynomial z
    (hz₀.trans_ne one_ne_zero) hz
  have hX' := (triangleColumnFromDifferences_eq x hX).symm
  have hY' := (triangleColumnFromDifferences_eq y hY).symm
  rw [hx] at hX'
  rw [hy] at hY'
  refine ⟨hzEq, ?_⟩
  rcases h with ⟨hP, μ, hμ⟩ | ⟨hP, hW, hRatios⟩
  · have hR := hPoly.1 hP
    rw [hz₀, div_one] at hR
    have he : μ = 1 := by
      have h := hμ 0
      change y 1 - y 0 = μ * (x 1 - x 0) at h
      rw [hx, hy, mul_one] at h
      exact h.symm
    have hXY : y = x := by
      have h := hμ 1
      change y 2 - y 1 = μ * (x 2 - x 1) at h
      rw [he, one_mul] at h
      rw [hY', h, ← hX']
    have hSq₁ := hSq 1
    have hSq₂ := hSq 2
    rw [hXY, triangleEdgeProduct_one, ← pow_two] at hSq₁
    rw [hXY, triangleEdgeProduct_two, ← pow_two] at hSq₂
    have hh : x 2 - x 1 = ((z 2)⁻¹ ^ 2 - (z 1)⁻¹ ^ 2 - 1) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
      linear_combination hSq₁ - hSq₂ + (x 0 + x 1 - 2 * x 2 - 1) * hx
    have hXC : x = triangleProportionalColumn r := by
      rw [hX', hh, hzEq]
      rfl
    exact Or.inl ⟨hR, hXC, hXY.trans hXC⟩
  · have hR := hPoly.2 hP
    rw [hz₀, div_one] at hR
    have he : y 2 - y 1 = W 1 / W 0 := by
      have h := hRatios 1
      change (y 2 - y 1) / (y 1 - y 0) = W 1 / W 0 at h
      rwa [hy, div_one] at h
    have hzY : y 2 - y 1 ≠ 0 := he.trans_ne (div_ne_zero (hW 1) (hW 0))
    have hX₂ : x 2 - x 1 = (z 1)⁻¹ ^ 2 / (W 1 / W 0) := by
      rw [← he]
      apply (eq_div_iff hzY).mpr
      exact (hSq 1).symm
    have hParam : (W 1 / W 0) =
        let w (i : Fin 3) := (triangleNormalizedReciprocals r i) ^ 3
        (w 1 * (w (1 + 1) - w (1 + 2))) / (w 0 * (w (0 + 1) - w (0 + 2))) := by
      dsimp only [W, w]
      rw [hzEq]
    refine Or.inr ⟨hR, ?_, ?_⟩
    · rw [hX', hX₂, hParam, hzEq]
      rfl
    · rw [hY', he, hParam]
      rfl

end SaariVerification
