import Saari.EqualMassDimTwo.TangentCriticalAttachedB

/-!
# Equal-Mass (D2.6): exclusion of the critical attached triangle (`0 sorry`)

TeX Section 4.17 (lines 2263-2398). Given Puiseux places at `ξ = ∞` (`PuiseuxSupply P`), the
system `AttachedCritical P` is contradictory:

* `V = B - A` is affine and nonzero, so `A, B`, the four signed lengths and `Z` are algebraic
  over `C(ξ) = C(p)`;
* a place `Q : PuiseuxInfty P K` with `K ∋ A, B, Z, β₁₂, β₁₃, β₂₃, β₁₄` transports the system to
  `CritAtt.Sys C` in `C((T))`, which has no solution (`CritAtt.Sys.no_branch`, module
  `Saari.EqualMassDimTwo.TangentCriticalAttachedB`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open HahnSeries

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace CritAtt

/-- Elements with vanishing second derivative are affine in `ξ`. -/
theorem aff_of_dd (P : FlowCoeff C F) {f : F} (h : P.d (P.d f) = 0) :
    ∃ a b : C, f = algebraMap C F a * P.ξ + algebraMap C F b := by
  obtain ⟨a, ha⟩ := P.const _ h
  have h2 : P.d (f - algebraMap C F a * P.ξ) = 0 := by
    rw [map_sub, P.d.leibniz, P.d_ξ, P.d_algebraMap, ← ha]; simp
  obtain ⟨b, hb⟩ := P.const _ h2
  exact ⟨a, b, by rw [hb]; ring⟩

/-- The leading term of `ι ξ` at a Puiseux place. -/
theorem lead_ξ {P : FlowCoeff C F} {K : IntermediateField C F} (Q : PuiseuxInfty P K) :
    Lead (Q.ι ⟨P.ξ, Q.ξ_mem⟩) (-(Q.e : ℤ)) ((Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ))) :=
  ⟨fun m hm => coeff_eq_zero_of_lt_orderTop (by rw [Q.ord_ξ]; exact_mod_cast hm), rfl⟩

theorem lead_ξ_ne {P : FlowCoeff C F} {K : IntermediateField C F} (Q : PuiseuxInfty P K) :
    (Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ)) ≠ 0 :=
  coeff_orderTop_ne Q.ord_ξ

/-- `ι ∘ d = dl (ι ξ) ∘ ι`. -/
theorem ι_d_eq {P : FlowCoeff C F} {K : IntermediateField C F} (Q : PuiseuxInfty P K) (x : K) :
    Q.ι ⟨P.d x, Q.d_mem x x.2⟩ = dl (Q.ι ⟨P.ξ, Q.ξ_mem⟩) (Q.ι x) := by
  have hξ' := deriv_ne_zero (Nat.cast_pos.mpr Q.he) (lead_ξ_ne Q) (lead_ξ Q)
  unfold dl
  rw [eq_div_iff hξ']
  exact Q.ι_d x

end CritAtt

open CritAtt in
/-- **TeX Section 4.17** (critical attached triangle), from the supply of Puiseux places. -/
theorem AttachedCritical.false_of_supply {P : FlowCoeff C F} (hS : PuiseuxSupply P)
    (H : AttachedCritical P) : False := by
  classical
  obtain ⟨p, q, A, B, Z, β₁₂, β₁₃, β₂₃, β₁₄, p₀, w, hp₀, hw, hdp, hddp, hq, hA, hB, hZ, h12, h13,
    h23, h14, n12, n13, n23, n14, hsum, algA, algB⟩ := H
  -- `p = s₀ ξ + c₀`
  obtain ⟨s₀, c₀, hp⟩ := aff_of_dd P hddp
  have hs₀ : s₀ ≠ 0 := by
    rintro rfl
    apply hdp
    rw [hp, map_zero, zero_mul, zero_add, P.d_algebraMap]
  -- `C(p) = C(ξ)`
  have hE : IntermediateField.adjoin C {p} = IntermediateField.adjoin C {P.ξ} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff, hp]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self C P.ξ)) (IntermediateField.algebraMap_mem _ _)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hξ : P.ξ = (algebraMap C F s₀)⁻¹ * (p - algebraMap C F c₀) := by
        have h0 : algebraMap C F s₀ ≠ 0 := (map_ne_zero _).mpr hs₀
        rw [hp]; field_simp; ring
      rw [hξ]
      exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
        (sub_mem (IntermediateField.mem_adjoin_simple_self C p)
          (IntermediateField.algebraMap_mem _ _))
  rw [hE] at algA algB
  -- `V = B - A` is affine and nonzero
  have hVdd : P.d (P.d (B - A)) = 0 := by rw [map_sub, map_sub, hA, hB, sub_self]
  obtain ⟨c₁, v₀, hV⟩ := aff_of_dd P hVdd
  have hVne : B - A ≠ 0 := by
    intro h
    rw [h, mul_zero] at h23
    exact n23 ((pow_eq_zero_iff two_ne_zero).mp h23)
  have hξE : P.ξ ∈ IntermediateField.adjoin C {P.ξ} :=
    IntermediateField.mem_adjoin_simple_self C P.ξ
  have hVE : B - A ∈ IntermediateField.adjoin C {P.ξ} := by
    rw [hV]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hξE)
      (IntermediateField.algebraMap_mem _ _)
  have hpE : p ∈ IntermediateField.adjoin C {P.ξ} := by
    rw [hp]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hξE)
      (IntermediateField.algebraMap_mem _ _)
  have hqE : q ∈ IntermediateField.adjoin C {P.ξ} := by
    rw [hq]; exact sub_mem (IntermediateField.algebraMap_mem _ _) hpE
  have algE : ∀ {x : F}, x ∈ IntermediateField.adjoin C {P.ξ} →
      IsAlgebraic (IntermediateField.adjoin C {P.ξ}) x := fun {x} hx =>
    isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin C {P.ξ})
  have aA : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) A := by
    have h := algA.mul (algE hVE)
    rwa [div_mul_cancel₀ _ hVne] at h
  have aB : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) B := by
    have h := algB.mul (algE hVE)
    rwa [div_mul_cancel₀ _ hVne] at h
  have a12 : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₁₂ :=
    IsAlgebraic.of_pow two_pos (h12 ▸ (algE hpE).mul aA)
  have a13 : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₁₃ :=
    IsAlgebraic.of_pow two_pos (h13 ▸ (algE hqE).mul aB)
  have a23 : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₂₃ :=
    IsAlgebraic.of_pow two_pos (h23 ▸ (algE (sub_mem hqE hpE)).mul (algE hVE))
  have hZeq : Z = algebraMap C F w⁻¹ * β₁₄ ^ 2 := by
    rw [h14, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, one_mul]
  have a14 : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₁₄ := by
    have h : β₁₄⁻¹ = -(β₁₂⁻¹ + β₁₃⁻¹ + β₂₃⁻¹) := eq_neg_of_add_eq_zero_right hsum
    have h' : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₁₄⁻¹ := by
      rw [h]; exact ((a12.inv.add a13.inv).add a23.inv).neg
    exact IsAlgebraic.inv_iff.mp h'
  have aZ : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) Z := by
    rw [hZeq]
    exact (algE (IntermediateField.algebraMap_mem _ _)).mul (a14.pow 2)
  -- a Puiseux place whose field contains all seven elements
  obtain ⟨K, hK, ⟨Q⟩⟩ := hS {A, B, Z, β₁₂, β₁₃, β₂₃, β₁₄} (by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h | h | h | h | h <;> rw [h] <;> assumption)
  obtain ⟨AK, hAK⟩ : ∃ a : K, (a : F) = A := ⟨⟨A, hK A (by simp)⟩, rfl⟩
  obtain ⟨BK, hBK⟩ : ∃ a : K, (a : F) = B := ⟨⟨B, hK B (by simp)⟩, rfl⟩
  obtain ⟨ZK, hZK⟩ : ∃ a : K, (a : F) = Z := ⟨⟨Z, hK Z (by simp)⟩, rfl⟩
  obtain ⟨xK, hxK⟩ : ∃ a : K, (a : F) = β₁₂ := ⟨⟨β₁₂, hK β₁₂ (by simp)⟩, rfl⟩
  obtain ⟨yK, hyK⟩ : ∃ a : K, (a : F) = β₁₃ := ⟨⟨β₁₃, hK β₁₃ (by simp)⟩, rfl⟩
  obtain ⟨sK, hsK⟩ : ∃ a : K, (a : F) = β₂₃ := ⟨⟨β₂₃, hK β₂₃ (by simp)⟩, rfl⟩
  obtain ⟨tK, htK⟩ : ∃ a : K, (a : F) = β₁₄ := ⟨⟨β₁₄, hK β₁₄ (by simp)⟩, rfl⟩
  obtain ⟨pK, hpK, hpKF⟩ : ∃ a : K, a = algebraMap C K s₀ * ⟨P.ξ, Q.ξ_mem⟩ + algebraMap C K c₀ ∧
      (a : F) = p := ⟨_, rfl, by rw [hp]; rfl⟩
  obtain ⟨qK, hqK, hqKF⟩ : ∃ a : K, a = algebraMap C K p₀ - pK ∧ (a : F) = q :=
    ⟨_, rfl, by rw [hq, ← hpKF]; rfl⟩
  have eA : (⟨P.d (P.d AK), Q.d_mem _ (Q.d_mem AK AK.2)⟩ : K) = -(algebraMap C K w * tK⁻¹ ^ 3) := Subtype.ext (by
    simp only [IntermediateField.coe_neg,
      IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow,
      IntermediateField.coe_algebraMap_apply, hAK, 
      htK, hpKF]
    exact hA)
  have eB : (⟨P.d (P.d BK), Q.d_mem _ (Q.d_mem BK BK.2)⟩ : K) = -(algebraMap C K w * tK⁻¹ ^ 3) := Subtype.ext (by
    simp only [IntermediateField.coe_neg,
      IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow,
      IntermediateField.coe_algebraMap_apply, hBK, 
      htK, hpKF]
    exact hB)
  have eZ : (⟨P.d (P.d ZK), Q.d_mem _ (Q.d_mem ZK ZK.2)⟩ : K) =
      -(pK * xK⁻¹ ^ 3) - qK * yK⁻¹ ^ 3 := Subtype.ext (by
    simp only [AddSubgroupClass.coe_sub, IntermediateField.coe_neg,
      IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow,
      hZK, hxK, hyK,
      hpKF, hqKF]
    exact hZ)
  have ex : xK ^ 2 = pK * AK := Subtype.ext (by
    simp only [
      IntermediateField.coe_mul, IntermediateField.coe_pow,
      hAK, hxK, 
      hpKF]
    exact h12)
  have ey : yK ^ 2 = qK * BK := Subtype.ext (by
    simp only [
      IntermediateField.coe_mul, IntermediateField.coe_pow,
      hBK, hyK,
      hqKF]
    exact h13)
  have es : sK ^ 2 = (qK - pK) * (BK - AK) := Subtype.ext (by
    simp only [AddSubgroupClass.coe_sub, 
      IntermediateField.coe_mul, IntermediateField.coe_pow,
      hAK, hBK, 
      hsK, hpKF, hqKF]
    exact h23)
  have et : tK ^ 2 = algebraMap C K w * ZK := Subtype.ext (by
    simp only [
      IntermediateField.coe_mul, IntermediateField.coe_pow,
      IntermediateField.coe_algebraMap_apply, hZK, 
      htK, hpKF]
    exact h14)
  have esum : xK⁻¹ + yK⁻¹ + sK⁻¹ + tK⁻¹ = 0 := Subtype.ext (by
    simp only [IntermediateField.coe_add, 
      IntermediateField.coe_inv, 
      IntermediateField.coe_zero, hxK, hyK,
      hsK, htK, hpKF]
    exact hsum)
  have ne : ∀ {a : K} {b : F}, (a : F) = b → b ≠ 0 → Q.ι a ≠ 0 := fun {a b} h hb =>
    (map_ne_zero Q.ι).mpr (fun h0 => hb (by rw [← h, h0]; rfl))
  have hdd : ∀ a : K, dd (Q.ι ⟨P.ξ, Q.ξ_mem⟩) (Q.ι a) =
      Q.ι ⟨P.d (P.d a), Q.d_mem _ (Q.d_mem a a.2)⟩ := fun a => by
    unfold dd
    rw [← ι_d_eq Q a, ← ι_d_eq Q ⟨P.d a, Q.d_mem a a.2⟩]
  exact CritAtt.Sys.no_branch
    { e := (Q.e : ℤ)
      he := Nat.cast_pos.mpr Q.he
      ξ := Q.ι ⟨P.ξ, Q.ξ_mem⟩
      ξ₀ := (Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ))
      hξ₀ := lead_ξ_ne Q
      hξ := lead_ξ Q
      s₀ := s₀
      c₀ := c₀
      p₀ := p₀
      w := w
      hs₀ := hs₀
      hw := hw
      p := Q.ι pK
      q := Q.ι qK
      A := Q.ι AK
      B := Q.ι BK
      Z := Q.ι ZK
      x := Q.ι xK
      y := Q.ι yK
      s := Q.ι sK
      t := Q.ι tK
      hp := by rw [hpK]; simp only [map_add, map_mul, Q.ι_C]
      hq := by rw [hqK]; simp only [map_sub, Q.ι_C]
      hA := by rw [hdd, eA]; simp only [map_neg, map_mul, map_pow, map_inv₀, Q.ι_C]
      hB := by rw [hdd, eB]; simp only [map_neg, map_mul, map_pow, map_inv₀, Q.ι_C]
      hZ := by rw [hdd, eZ]; simp only [map_sub, map_neg, map_mul, map_pow, map_inv₀, map_zero]
      hx := by have h := congrArg Q.ι ex; simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_inv₀, map_zero, Q.ι_C] using h
      hy := by have h := congrArg Q.ι ey; simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_inv₀, map_zero, Q.ι_C] using h
      hs := by have h := congrArg Q.ι es; simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_inv₀, map_zero, Q.ι_C] using h
      ht := by have h := congrArg Q.ι et; simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_inv₀, map_zero, Q.ι_C] using h
      x0 := ne hxK n12
      y0 := ne hyK n13
      s0 := ne hsK n23
      t0 := ne htK n14
      hsum := by have h := congrArg Q.ι esum; simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_inv₀, map_zero, Q.ι_C] using h }

/-- **TeX Section 4.17**: the critical attached triangle is excluded (the form requested by the
combined theorem; `IsAlgClosed C` is only needed to produce `PuiseuxSupply P`). -/
theorem AttachedCritical.false [IsAlgClosed C] {P : FlowCoeff C F} (hS : PuiseuxSupply P)
    (H : AttachedCritical P) : False :=
  AttachedCritical.false_of_supply hS H

end DimTwoTangent
end Saari.EqualMass
