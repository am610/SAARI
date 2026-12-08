import SaariVerification.FiniteTriangleGaugeDimension
import SaariVerification.FiniteTriangleCriticalMetric
import SaariVerification.FiniteTriangleCriticalIntegrals
import SaariVerification.FiniteTriangleNullInertia

/-!
The critical leading force gives algebraicity of the time unit without
requiring a curve hypothesis on the full residue field.
-/
namespace SaariVerification
open scoped BigOperators

private theorem algebraic_time_from_weighted_constant {F : Type*} [Field F]
    (E : Subfield F) (s P : F) (j : ℕ) (hj : 0 < j)
    (hP : P ∈ E) (hP₀ : P ≠ 0) (hWt : s ^ j * P ∈ E) : IsAlgebraic E s := by
  have hMem : s ^ j ∈ E := by
    have hR : s ^ j = (s ^ j * P) / P := (mul_div_cancel_right₀ _ hP₀).symm
    rw [hR]
    exact E.div_mem hWt hP
  exact isAlgebraic_of_positive_pow_mem_subfield E s j hj hMem

set_option maxHeartbeats 2700000 in
/-- The critical leading Newtonian system forces the time unit to be
algebraic before the augmented residue field has been shown to be a curve.
A nonzero cross pairing supplies the power of the unit. In the remaining
case the bilinear moment supplies it, or the null-moment scalar equations
supply the conserved edge wedge. -/
theorem critical_triangle_time_unit_isAlgebraic_of_leading_force {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D δ : Derivation k F F)
    (E : Subfield F) (hConst : ∀ a, D a = 0 → a ∈ E)
    (hStable : ∀ a ∈ E, δ a ∈ E)
    (s c : F) (hs : s ≠ 0) (m n : ℕ) (hn : 0 < n) (hm : m < 2 * n)
    (hD : ∀ a, D a = s ^ m * δ a) (hLog : δ s = c * s) (hc : c ∈ E)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, x i ∈ E) (hY : ∀ i, s ^ (2 * n) * y i ∈ E) (hβ₀ : s ^ n * β 0 ∈ E)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i) : IsAlgebraic E s := by
  let Q := ∑ i, x i * y i
  let P := ∑ i, D (x i) * y i
  let R := ∑ i, x i * D (y i)
  obtain ⟨hP, hR⟩ := critical_triangle_cross_pairings_constant D β x y hβ hSq hU hT hForceX hForceY
  have hPScale (a : F) : s ^ (2 * n - m) * D a = s ^ (2 * n) * δ a := by
    rw [hD, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm.le]
  have hPow (j : ℕ) : δ (s ^ j) = (j : F) * c * s ^ j := by
    induction j with
    | zero => simp only [pow_zero, δ.map_one_eq_zero, Nat.cast_zero, zero_mul]
    | succ j ih =>
      rw [pow_succ, δ.leibniz, smul_eq_mul, smul_eq_mul, ih, hLog, Nat.cast_succ]
      ring
  by_cases hP₀ : P = 0
  · by_cases hR₀ : R = 0
    · by_cases hQ₀ : Q = 0
      · obtain ⟨-, hSquare, hAccH, hAccL⟩ := critical_triangle_null_inertia_scalar_dynamics D β x y
          hβ hSq hU hx hy hQ₀ hForceX hForceY
        let h := x 1 - x 0
        let l := y 1 - y 0
        have hC : D (-3 : F) = 0 := by rw [map_neg, show D (3 : F) = 0 from D.map_natCast 3, neg_zero]
        have hWedge := (critical_triangle_scalar_integrals D h l (β 0) (-3) (hβ 0) hC hSquare hAccH hAccL).1
        apply critical_triangle_time_unit_isAlgebraic_of_normalized_derivation D δ E hConst hStable
          s h l (β 0) (s ^ (2 * n) * l) (s ^ n * β 0) c hs (hβ 0) m n hn hm hD hLog hc
          (E.sub_mem (hX 1) (hX 0)) _ hβ₀ rfl rfl hSquare hWedge
        change s ^ (2 * n) * (y 1 - y 0) ∈ E
        rw [mul_sub]
        exact E.sub_mem (hY 1) (hY 0)
      · have hQ : D Q = 0 := by
          change D (∑ i, x i * y i) = 0
          simp only [map_sum, D.leibniz, smul_eq_mul, Finset.sum_add_distrib, mul_comm (y _)]
          change R + P = 0
          rw [hR₀, hP₀, add_zero]
        apply algebraic_time_from_weighted_constant E s Q (2 * n) (by omega) (hConst _ hQ) hQ₀
        change s ^ (2 * n) * (∑ i, x i * y i) ∈ E
        rw [Finset.mul_sum]
        apply E.toSubring.sum_mem
        intro i _
        rw [mul_left_comm]
        exact E.mul_mem (hX i) (hY i)
    · apply algebraic_time_from_weighted_constant E s R (2 * n - m) (by omega) (hConst _ hR) hR₀
      change s ^ (2 * n - m) * (∑ i, x i * D (y i)) ∈ E
      rw [Finset.mul_sum]
      apply E.toSubring.sum_mem
      intro i _
      rw [mul_left_comm, hPScale]
      let b := s ^ (2 * n) * y i
      have he : s ^ (2 * n) * δ (y i) = δ b - ((2 * n : ℕ) : F) * c * b := by
        dsimp only [b]
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hPow]
        ring
      rw [he]
      exact E.mul_mem (hX i) (E.sub_mem (hStable _ (hY i)) (E.mul_mem (E.mul_mem (natCast_mem E _) hc) (hY i)))
  · apply algebraic_time_from_weighted_constant E s P (2 * n - m) (by omega) (hConst _ hP) hP₀
    change s ^ (2 * n - m) * (∑ i, D (x i) * y i) ∈ E
    rw [Finset.mul_sum]
    apply E.toSubring.sum_mem
    intro i _
    rw [← mul_assoc, hPScale, mul_comm (s ^ (2 * n)) (δ (x i)), mul_assoc]
    exact E.mul_mem (hStable _ (hX i)) (hY i)


set_option maxHeartbeats 2900000 in
/-- The critical leading force preserves curve dimension after adjoining the
rotation and time units and enlarging the constant field. -/
theorem critical_triangle_gauged_residue_trdeg_le_one_of_leading_force {k K F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field F] [CharZero F]
    [Algebra k K] [Algebra k F] (ι : K →ₐ[k] F) (d₀ : Derivation k K K)
    (D δ : Derivation k F F) (hd : ∀ a, δ (ι a) = ι (d₀ a))
    (t : K) (ht : d₀ t ≠ 0) (hDim : Algebra.trdeg k K ≤ 1)
    (rotation time : F) (hs : time ≠ 0) (m n : ℕ) (hn : 0 < n) (hm : m < 2 * n)
    (hD : ∀ a, D a = time ^ m * δ a)
    (w₀ c u₀ : K) (hw₀ : w₀ ≠ 0) (hRot : D (rotation * ι w₀) = 0)
    (hLog : δ time = ι c * time)
    (x₀ y₀ : Fin 3 → K) (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, x i = rotation * ι (x₀ i))
    (hY : ∀ i, time ^ (2 * n) * y i = rotation⁻¹ * ι (y₀ i))
    (hScale : time ^ n * β 0 = ι u₀)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i)
    (hGenerators : let C := derivationConstantSubfield D
      ∀ E : IntermediateField C F, (∀ a, ι a ∈ E) → rotation ∈ E → time ∈ E → E = ⊤) :
    Algebra.trdeg (derivationConstantSubfield D) F ≤ 1 := by
  refine triangle_gauged_residue_trdeg_le_one_of_time_algebraic ι d₀ D δ hd t ht hDim rotation time hs
    m hD w₀ hw₀ hRot ?_ hGenerators
  intro C G hRotation hConst hStable
  have hBase (a : K) : ι a ∈ G := IntermediateField.subset_adjoin C _ ⟨a, rfl⟩
  apply critical_triangle_time_unit_isAlgebraic_of_leading_force D δ G.toSubfield hConst hStable
    time (ι c) hs m n hn hm hD hLog (hBase c) β x y hβ _ _ (hScale.symm ▸ hBase u₀)
    hx hy hSq hU hT hForceX hForceY
  · intro i
    rw [hX i]
    exact G.mul_mem hRotation (hBase (x₀ i))
  · intro i
    rw [hY i]
    exact G.mul_mem (G.inv_mem hRotation) (hBase (y₀ i))

end SaariVerification
