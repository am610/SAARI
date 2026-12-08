import SaariVerification.TrueTripleCoefficientTable
import SaariVerification.FiniteTrueTripleSolvedJets
import SaariVerification.FiniteTrueTripleSixthInertia

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

variable {k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]

/-- Read the divided series and signed inverse cubes as coefficient functions. -/
def CenteredTrueTriple.coefficientTable
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    {S : FiniteLaurentNewtonianSystem k K D I J U} (T : CenteredTrueTriple S) : TrueTripleCoefficientTable K where
  x i j := coeff K j (T.x i)
  y i j := coeff K j (T.y i)
  p j := coeff K j T.wPlus
  q j := coeff K j T.wMinus
  innerCube i j := coeff K j ((↑(T.u i)⁻¹ : K⟦X⟧) ^ 3)
  outerCube i j := coeff K j ((↑(T.e i)⁻¹ : K⟦X⟧) ^ 3)

private theorem coefficientTable_edge (v : Fin 3 → K⟦X⟧) (i : Fin 3) (j : ℕ) :
    TrueTripleCoefficientTable.edge (fun l d => coeff K d (v l)) i j = coeff K j (triangleCircularDifferences v i) :=
  (map_triangle_circular_differences (coeff K j).toAddMonoidHom v i).symm

private theorem coefficientTable_edge_eq (v : Fin 3 → K⟦X⟧) (i : Fin 3) :
    TrueTripleCoefficientTable.edge (fun l d => coeff K d (v l)) i =
      fun j => coeff K j (triangleCircularDifferences v i) :=
  funext (coefficientTable_edge v i)

private theorem coefficientTable_separation (w : K⟦X⟧) (x : Fin 3 → K⟦X⟧) (i : Fin 3) (j : ℕ) :
    TrueTripleCoefficientTable.separation (fun d => coeff K d w) (fun l d => coeff K d (x l)) i j =
      coeff K j (4 * w - PowerSeries.X ^ 2 * x i) := by
  rw [map_sub, coeff_X_pow_mul', show (4 : K⟦X⟧) = C K 4 from (map_ofNat (C K) 4).symm, coeff_C_mul]
  rfl

private theorem coefficientTable_separation_eq (w : K⟦X⟧) (x : Fin 3 → K⟦X⟧) (i : Fin 3) :
    TrueTripleCoefficientTable.separation (fun d => coeff K d w) (fun l d => coeff K d (x l)) i =
      fun j => coeff K j (4 * w - PowerSeries.X ^ 2 * x i) :=
  funext (coefficientTable_separation w x i)

private theorem coefficientTable_inner_lower_force (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧) (n : ℕ) (i : Fin 3) :
    TrueTripleCoefficientTable.innerLowerForce (fun l d => coeff K d (x l)) (fun l d => coeff K d (y l))
      (fun l d => coeff K d ((↑(u l)⁻¹ : K⟦X⟧) ^ 3)) n i = trueTripleLowerTriangleForce u x y n i := by
  unfold TrueTripleCoefficientTable.innerLowerForce trueTripleLowerTriangleForce
  congr 1
  funext e
  simp only [coefficientTable_edge_eq, ← powerSeries_coeff_eq_convolution, coeff_zero_eq_constantCoeff_apply,
    trueTripleLowerEdgeForce]

private theorem coefficientTable_cubeNext (u : K⟦X⟧ˣ) (x y : K⟦X⟧) (hSq : (u : K⟦X⟧) ^ 2 = x * y)
    (n : ℕ) :
    coeff K (n + 1) ((↑u⁻¹ : K⟦X⟧) ^ 3) = TrueTripleCoefficientTable.cubeNext
      (powerSeriesConvolutionCoeff (fun j => coeff K j x) (fun j => coeff K j y))
      (fun j => coeff K j ((↑u⁻¹ : K⟦X⟧) ^ 3)) n := by
  have h := powerSeries_signed_inverse_cube_next_coeff u n
  simpa only [TrueTripleCoefficientTable.cubeNext, hSq, ← powerSeries_coeff_eq_convolution,
    coeff_zero_eq_constantCoeff_apply] using h

private theorem coefficientTable_scalar_mul (r : k) (v : K⟦X⟧) (j : ℕ) :
    coeff K j (algebraMap k K⟦X⟧ r * v) = algebraMap k K r * coeff K j v := by
  rw [PowerSeries.algebraMap_apply, coeff_C_mul]

set_option maxRecDepth 4800 in
set_option maxHeartbeats 15500000 in
/-- The exact power-series chart supplies a coefficient table
satisfying the inner, exterior, and inverse-cube recurrences. -/
theorem CenteredTrueTriple.coefficientTable_recurrence (a : K) (ha : a ^ 2 = 3 / 2) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (T : CenteredTrueTriple S), T.m = 1 →
      constantCoeff K (T.u 0 : K⟦X⟧) = 1 →
      (∀ i, constantCoeff K (T.x i) = constantCoeff K (T.y i)) → T.coefficientTable.SatisfiesRecurrence := by
  intro t D S T hm hU hXY
  let A := K⟦X⟧
  let c (w : A) (v : Fin 3 → A) (i : Fin 3) := 4 * w - (PowerSeries.X : A) ^ 2 * v i
  let B := T.coefficientTable
  have hF (w : A) (v : Fin 3 → A) (i : Fin 3) (j : ℕ) :
      B.outerForce (TrueTripleCoefficientTable.separation (fun d => coeff K d w) (fun l d => coeff K d (v l))) i j =
        coeff K j (c w v i * (↑(T.e i)⁻¹ : A) ^ 3) := by
    simp only [TrueTripleCoefficientTable.outerForce, coefficientTable_separation_eq, B, CenteredTrueTriple.coefficientTable,
      ← powerSeries_coeff_eq_convolution, c]
  have hM (w : A) (v : Fin 3 → A) (j : ℕ) :
      B.outerMeanForce (TrueTripleCoefficientTable.separation (fun d => coeff K d w) (fun l d => coeff K d (v l))) j =
        coeff K j (algebraMap k A (3 : k)⁻¹ * ∑ i, c w v i * (↑(T.e i)⁻¹ : A) ^ 3) := by
    simp only [TrueTripleCoefficientTable.outerMeanForce, hF]
    change _ = coeff K j (algebraMap k K⟦X⟧ (3 : k)⁻¹ * _)
    rw [coefficientTable_scalar_mul, map_sum, map_inv₀, map_ofNat]
  have hC (w : A) (v : Fin 3 → A) (i : Fin 3) (j : ℕ) :
      B.outerForce (TrueTripleCoefficientTable.separation (fun d => coeff K d w) (fun l d => coeff K d (v l))) i j -
        B.outerMeanForce (TrueTripleCoefficientTable.separation (fun d => coeff K d w) (fun l d => coeff K d (v l))) j =
          coeff K j (triangleCenteredExteriorForce (k := k) T.e (c w v) i) := by
    rw [hF, hM, triangleCenteredExteriorForce, map_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n h₂ i
    have hL (w : A) (x y : Fin 3 → A) :
        B.lowerForce (fun d => coeff K d w) (fun l d => coeff K d (x l)) (fun l d => coeff K d (y l)) n i =
          trueTripleLowerTriangleForce T.u x y n i + (if 4 ≤ n + 1 then
            coeff K (n + 1 - 4) (triangleCenteredExteriorForce (k := k) T.e (c w x) i) else 0) := by
      unfold TrueTripleCoefficientTable.lowerForce
      dsimp only
      rw [hC]
      exact congrArg (· + _) (coefficientTable_inner_lower_force T.u x y n i)
    have h := CenteredTrueTriple.solved_inner_jet_equations a ha I J U S T hm hU hXY n h₂ i
    change (coeff K (n + 1) (T.x i) + coeff K (n + 1) (T.y i)) / 2 = _ ∧
      (coeff K (n + 1) (T.x i) - coeff K (n + 1) (T.y i)) / 2 = _
    have hP := hL T.wPlus T.x T.y
    have hQ := hL T.wMinus T.y T.x
    change B.lowerForce B.p B.x B.y n i = _ at hP
    change B.lowerForce B.q B.y B.x n i = _ at hQ
    change _ = (B.lowerForce B.p B.x B.y n i + B.lowerForce B.q B.y B.x n i) / _ ∧
      _ = (B.lowerForce B.p B.x B.y n i - B.lowerForce B.q B.y B.x n i) / _
    simpa only [hP, hQ] using h
  · intro n h₃
    let j := n + 1
    have h₀ : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [j]; omega)
    have h₃' : (j : K) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h₃)
    have hD : (3 / 2 : K) * (j : K) * ((j : K) - 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h₀) h₃'
    obtain ⟨hp, hq⟩ := CenteredTrueTriple.exterior_jet_equations a I J U S T j
    simp only [hm, mul_one, ha, map_neg] at hp hq
    constructor
    · change coeff K j T.wPlus = (if 6 ≤ j then -B.outerMeanForce
        (TrueTripleCoefficientTable.separation (fun d => coeff K d T.wPlus) (fun i d => coeff K d (T.x i))) (j - 6) else 0) / _
      apply (eq_div_iff hD).mpr
      rw [hM, mul_comm]
      exact hp
    · change coeff K j T.wMinus = (if 6 ≤ j then -B.outerMeanForce
        (TrueTripleCoefficientTable.separation (fun d => coeff K d T.wMinus) (fun i d => coeff K d (T.y i))) (j - 6) else 0) / _
      apply (eq_div_iff hD).mpr
      rw [hM, mul_comm]
      exact hq
  · intro n i
    have h := (T.inner_square i).trans (triangle_edge_product_eq_circular_differences T.x T.y i)
    simpa only [CenteredTrueTriple.coefficientTable, coefficientTable_edge_eq] using
      coefficientTable_cubeNext (T.u i) _ _ h n
  · intro n i
    have h := T.outer_square i
    rw [hm, mul_one] at h
    simpa only [CenteredTrueTriple.coefficientTable, coefficientTable_separation_eq] using
      coefficientTable_cubeNext (T.e i) _ _ h n

set_option maxHeartbeats 8000000 in
/-- The table's positive-degree inertia coefficients vanish identically. -/
theorem CenteredTrueTriple.coefficientTable_inertia_zero
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    {S : FiniteLaurentNewtonianSystem k K D I J U} (T : CenteredTrueTriple S) (hm : T.m = 1) (j : ℕ)
    (hj : 0 < j) : T.coefficientTable.inertiaCoeff j = 0 := by
  have h := congrArg (coeff K j) T.conserved_series.1
  simp only [hm, mul_one, map_add, coeff_X_pow_mul', map_sum, PowerSeries.algebraMap_apply, coeff_C,
    if_neg hj.ne', show (12 : K⟦X⟧) = C K 12 from (map_ofNat (C K) 12).symm, coeff_C_mul] at h
  simpa only [TrueTripleCoefficientTable.inertiaCoeff, CenteredTrueTriple.coefficientTable,
    ← powerSeries_coeff_eq_convolution] using h

end

end SaariVerification.FiniteLaurentNewtonianSystem
