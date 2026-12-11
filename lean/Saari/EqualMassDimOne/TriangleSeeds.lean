import Saari.EqualMassDimOne.TriangleProfile
import Saari.EqualMassDimOne.TriangleExterior

open scoped LaurentSeries

namespace Saari.EqualMass.FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] {M : FiniteInertialLaurentModel K}

theorem IsNontrueTriangle.boundary_ne_zero (h : M.IsNontrueTriangle) :
    triangleBoundary 1 M.inverseConicRatio (4*(1+M.inverseConicRatio)/3) M.exteriorSlope ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h01, _, h20⟩ := h.leading_relations
  have h0 (f : LaurentSeries K) (hf : ((2 : ℤ) : WithTop ℤ) ≤ f.orderTop) :
      f.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 2)).trans_le hf)
  apply M.exterior_boundary_ne_zero h.hd2 h.hd4 h.hd5 h.hqP0_ne h.hqP1_ne h.hqP3_ne (h0 _ h01)
  have hz := h0 _ h20
  simp only [HahnSeries.coeff_sub] at hz ⊢
  linear_combination -hz

private theorem inverseConicRatio_eq :
    M.inverseConicRatio = M.ntX2/(M.ntX1+M.ntX2) := by
  dsimp only [inverseConicRatio, ntX1, ntX2]
  simp only [HahnSeries.coeff_sub]
  congr 1
  ring

private theorem leading_sum_ne_zero (h : M.IsNontrueTriangle) : M.ntX1+M.ntX2 ≠ 0 := by
  have hs := h.leading_relations.1
  have hn := h.leading_nonzero.2.2.1
  intro hz
  rw [hz, zero_add] at hs
  exact hn hs

theorem IsNontrueTriangle.golden_boundary (h : M.IsNontrueTriangle) {a : K}
    (hP : a^2-a-1 = 0) (hz₁ : M.ntZ1 = (-1-a)*M.ntZ3) (hz₂ : M.ntZ2 = a*M.ntZ3)
    (hW : M.ntY1*M.ntX2-M.ntX1*M.ntY2 = 0) :
    M.inverseConicRatio = a-1 ∧
    triangleBoundary 3 (3*(a-1)) (4*a) (3*M.exteriorSlope) ≠ 0 := by
  obtain ⟨sx, sy, _, p₁, p₂, p₃, _⟩ := h.leading_relations
  let c := M.ntY1 / M.ntX1
  have hc₁ : c * M.ntX1 = M.ntY1 := div_mul_cancel₀ _ h.leading_nonzero.1
  have hc₂ : c * M.ntX2 = M.ntY2 := by
    apply mul_left_cancel₀ h.leading_nonzero.1
    linear_combination M.ntX2 * hc₁ + hW
  have hx₃ : M.ntX3 = -(M.ntX1+M.ntX2) := by linear_combination sx
  have hy₃ : M.ntY3 = -c*(M.ntX1+M.ntX2) := by linear_combination sy + hc₁ + hc₂
  rw [hz₁, ← hc₁] at p₁
  rw [hz₂, ← hc₂] at p₂
  rw [hx₃, hy₃] at p₃
  have ht : M.inverseConicRatio = a-1 := by
    rw [inverseConicRatio_eq]
    apply (div_eq_iff (leading_sum_ne_zero h)).2
    exact goldenTriangle_ratio (c := c*M.ntZ3^2) hP
      (by linear_combination p₁) (by linear_combination p₂) (by linear_combination p₃)
  have hn := h.boundary_ne_zero
  rw [ht] at hn
  exact ⟨ht, by rw [goldenTriangle_boundary_rescale]; exact mul_ne_zero (by norm_num) hn⟩

theorem IsNontrueTriangle.independent_boundary (h : M.IsNontrueTriangle) {a cy : K}
    (hP : ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0)
    (hz₂ : M.ntZ2 = a*M.ntZ1) (hz₃ : M.ntZ3 = (-1-a)*M.ntZ1)
    (hy₁ : M.ntY1 = cy*M.ntZ1^3*(M.ntZ2^3-M.ntZ3^3))
    (hy₂ : M.ntY2 = cy*M.ntZ2^3*(M.ntZ3^3-M.ntZ1^3)) :
    3*M.inverseConicRatio = independentTriangleRatioNumerator a ∧
    triangleBoundary 9 (3*independentTriangleRatioNumerator a) (4*(3+independentTriangleRatioNumerator a))
      (9*M.exteriorSlope) ≠ 0 := by
  obtain ⟨_, _, _, p₁, p₂, _⟩ := h.leading_relations
  rw [hy₁, hz₂, hz₃] at p₁
  rw [hy₂, hz₂, hz₃] at p₂
  have he := independentTriangle_ratio (x := M.ntX1) (y := M.ntX2) (C₀ := cy*M.ntZ1^8) hP
    (by linear_combination p₁) (by linear_combination p₂)
  have ht : 3*M.inverseConicRatio = independentTriangleRatioNumerator a := by
    rw [inverseConicRatio_eq, ← mul_div_assoc, div_eq_iff (leading_sum_ne_zero h)]
    exact he
  refine ⟨ht, ?_⟩
  rw [independentTriangle_boundary_rescale ht]
  exact mul_ne_zero (by norm_num) h.boundary_ne_zero

/-- Both surviving profiles give a finite seed away from the integral
boundary, after the cyclic relabeling already present in the golden branch. -/
theorem IsNontrueTriangle.exists_scaled_seed [IsAlgClosed K] (h : M.IsNontrueTriangle) :
    (∃ (M' : FiniteInertialLaurentModel K) (a : K),
      M'.IsNontrueTriangle ∧ M'.U0 = M.U0 ∧ M'.L0 = M.L0 ∧
      a^2-a-1 = 0 ∧ M'.ntZ1 = (-1-a)*M'.ntZ3 ∧ M'.ntZ2 = a*M'.ntZ3 ∧
      M'.inverseConicRatio = a-1 ∧
      triangleBoundary 3 (3*(a-1)) (4*a) (3*M'.exteriorSlope) ≠ 0) ∨
    (∃ a : K,
      ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0 ∧
      M.ntZ2 = a*M.ntZ1 ∧ M.ntZ3 = (-1-a)*M.ntZ1 ∧
      3*M.inverseConicRatio = independentTriangleRatioNumerator a ∧
      triangleBoundary 9 (3*independentTriangleRatioNumerator a)
        (4*(3+independentTriangleRatioNumerator a)) (9*M.exteriorSlope) ≠ 0) := by
  rcases h.golden_or_indep_profile with ⟨M',a,h',hU,hL,hP,h₁,h₂,hW⟩ |
    ⟨a,hP,h₂,h₃,_,_,_,_,cy,_,hy₁,hy₂,_⟩
  · exact Or.inl ⟨M',a,h',hU,hL,hP,h₁,h₂,h'.golden_boundary hP h₁ h₂ hW⟩
  · exact Or.inr ⟨a,hP,h₂,h₃,h.independent_boundary hP h₂ h₃ hy₁ hy₂⟩

end Saari.EqualMass.FiniteInertialLaurentModel
