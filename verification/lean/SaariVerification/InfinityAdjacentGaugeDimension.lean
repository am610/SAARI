import SaariVerification.FiniteTriangleGaugeDimension

namespace SaariVerification

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

universe u

set_option maxHeartbeats 6700000 in
/-- A nonzero affine component or its nonzero constant velocity in
each circular column gives two differential constants. Their product
determines a positive power of the time unit, and then either factor
determines the rotation unit over the algebraic closure of the base curve. -/
theorem infinity_adjacent_gauged_residue_trdeg_le_one {k K F : Type u}
    [Field k] [IsAlgClosed k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (i : K →ₐ[k] F) (d₀ : Derivation k K K) (d : Derivation k F F)
    (t : K) (ht : d₀ t ≠ 0) (hDim : Algebra.trdeg k K ≤ 1)
    (rotation time : F) (hRotation : rotation ≠ 0) (hTime : time ≠ 0)
    (m n : ℕ) (hn : 0 < n) (h l : F) (hh : h ≠ 0) (hl : l ≠ 0)
    (h₀ h₁ l₀ l₁ : K)
    (hH : h = rotation * time ^ n * i h₀) (hL : l = rotation⁻¹ * time ^ n * i l₀)
    (hDH : d h = rotation * time ^ (m + n) * i h₁)
    (hDL : d l = rotation⁻¹ * time ^ (m + n) * i l₁)
    (hAffineH : d (d h) = 0) (hAffineL : d (d l) = 0)
    (hGen : let C := derivationConstantSubfield d
      ∀ E : IntermediateField C F, (∀ a, i a ∈ E) → rotation ∈ E → time ∈ E → E = ⊤) :
    Algebra.trdeg (derivationConstantSubfield d) F ≤ 1 := by
  classical
  let C := derivationConstantSubfield d
  let B := adjoin C {i t}
  let E := (algebraicClosure B F).restrictScalars C
  have ht' : Transcendental k t := transcendental_iff_injective.mpr
    (aeval_injective_of_nonconstant_derivative d₀ t ht)
  have hBase (a : K) : i a ∈ E := mem_algebraicClosure_iff.mpr
    (algebraic_over_extended_curve_parameter i C (fun c => d.map_algebraMap c) t ht' hDim a)
  have hConst (a : F) (ha : d a = 0) : a ∈ E := E.algebraMap_mem (⟨a, ha⟩ : C)
  have hPositive : ∃ (p : ℕ) (a : K) (H : F),
      n ≤ p ∧ H ≠ 0 ∧ d H = 0 ∧ H = rotation * time ^ p * i a := by
    by_cases he : d h = 0
    · exact ⟨n, h₀, h, le_rfl, hh, he, hH⟩
    · exact ⟨m + n, h₁, d h, by omega, he, hAffineH, hDH⟩
  have hNegative : ∃ (p : ℕ) (a : K) (L : F),
      n ≤ p ∧ L ≠ 0 ∧ d L = 0 ∧ L = rotation⁻¹ * time ^ p * i a := by
    by_cases he : d l = 0
    · exact ⟨n, l₀, l, le_rfl, hl, he, hL⟩
    · exact ⟨m + n, l₁, d l, by omega, he, hAffineL, hDL⟩
  obtain ⟨p, a, H, hp, hH₀, hHC, hHE⟩ := hPositive
  obtain ⟨q, b, L, hq, hL₀, hLC, hLE⟩ := hNegative
  have ha : i a ≠ 0 := fun he => hH₀ (by rw [hHE, he, mul_zero])
  have hb : i b ≠ 0 := fun he => hL₀ (by rw [hLE, he, mul_zero])
  have hPow : time ^ (p + q) = H * L / (i a * i b) := by
    apply (eq_div_iff (mul_ne_zero ha hb)).mpr
    rw [pow_add, hHE, hLE]
    calc
      time ^ p * time ^ q * (i a * i b) = 1 * (time ^ p * time ^ q * (i a * i b)) := (one_mul _).symm
      _ = _ := by rw [← mul_inv_cancel₀ hRotation]; ring
  have hTimeE : time ∈ E := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := p + q) (by omega)
    apply mem_algebraicClosure_iff.mp
    rw [hPow]
    exact E.div_mem (E.mul_mem (hConst H hHC) (hConst L hLC)) (E.mul_mem (hBase a) (hBase b))
  have hRotE : rotation ∈ E := by
    have he : rotation = H / (time ^ p * i a) := (eq_div_iff (mul_ne_zero (pow_ne_zero p hTime) ha)).mpr
      (by rw [hHE, ← mul_assoc])
    rw [he]
    have hpE : time ^ p ∈ E := by simpa only [zpow_natCast] using E.pow_mem hTimeE (p : ℤ)
    exact E.div_mem (hConst H hHC) (E.mul_mem hpE (hBase a))
  have hTop : E = ⊤ := hGen E hBase hRotE hTimeE
  letI : Algebra.IsAlgebraic B F := by
    constructor
    intro x
    apply mem_algebraicClosure_iff.mp
    show x ∈ E
    rw [hTop]
    exact mem_top
  letI : Algebra.IsAlgebraic (Algebra.adjoin C {i t}) F := Algebra.IsAlgebraic.trans _ B F
  simpa only [Cardinal.mk_singleton] using
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (A := F) C ({i t} : Set F))

end SaariVerification
