import SaariVerification.FiniteTrueTripleConservedSeries
import SaariVerification.FiniteTrueTripleLeadingPhase

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxHeartbeats 7500000 in
/-- A normalized true-triple chart has the cube-root inner column
and three exterior signed residues equal to signs. -/
theorem CenteredTrueTriple.normalized_residues {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    {S : FiniteLaurentNewtonianSystem k K D I J U} (P : CenteredTrueTriple S)
    (hI : algebraMap k K I = 3 / 4) :
    let A := K⟦X⟧
    let ρ := constantCoeff K
    let x := ρ ∘ P.x
    let y := ρ ∘ P.y
    let β (i : Fin 3) := ρ (P.u i : A)
    let e (i : Fin 3) := ρ (P.e i : A)
    β 0 = 1 → x 1 - x 0 = 1 → x = y →
    let w := β 1
    w ^ 2 + w + 1 = 0 ∧
      β = (![1, w, w ^ 2] : Fin 3 → K) ∧
      (∀ i, x i = β i / (w - 1) ∧ y i = β i / (w - 1)) ∧
      (∀ i, e i = 1 ∨ e i = -1) ∧
      (4 * ρ P.wPlus) * (4 * ρ P.wMinus) = 1 := by
  intro A ρ x y β e hβ₀ hDiff hXY w
  obtain ⟨hPotential, hMoment, hOutside⟩ := P.leading_conserved_values
  change (∑ i, (β i)⁻¹) = 0 at hPotential
  have hCube (i : Fin 3) : β i ^ 3 = 1 := by
    have h := P.signed_cubes i
    change β i ^ 3 = β 0 ^ 3 at h
    rwa [hβ₀, one_pow] at h
  have hCenter : ∑ i, x i = 0 := by
    simpa only [x, Function.comp_apply, map_sum ρ, map_zero ρ] using congrArg ρ P.centered_x
  have hSquare (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x x i := by
    have h := congrArg ρ (P.inner_square i)
    change ρ ((P.u i : A) ^ 2) = ρ (triangleEdgeProduct P.x P.y i) at h
    rw [map_pow ρ, map_triangle_edge_product ρ] at h
    change β i ^ 2 = triangleEdgeProduct x y i at h
    rwa [← hXY] at h
  obtain ⟨hW, hβ₂, hCol⟩ := normalized_true_triple_root_column β x hβ₀ hCube hPotential hCenter hSquare hDiff
  have hBeta : β = (![1, w, w ^ 2] : Fin 3 → K) := by
    funext i
    fin_cases i
    · exact hβ₀
    · rfl
    · exact hβ₂
  have hCol' (i : Fin 3) : x i = β i / (w - 1) := by
    rw [hBeta]
    exact hCol i
  have hAB : (4 * ρ P.wPlus) * (4 * ρ P.wMinus) = 1 := by
    rw [hI] at hMoment
    change (3 / 4 : K) * (4 * ρ P.wPlus) * (4 * ρ P.wMinus) = 3 / 4 at hMoment
    linear_combination (4 / 3 : K) * hMoment
  refine ⟨hW, hBeta, fun i => ⟨hCol' i, (congrFun hXY i).symm.trans (hCol' i)⟩, fun i => ?_, hAB⟩
  have h := hOutside i
  change e i ^ 2 = (4 * ρ P.wPlus) * (4 * ρ P.wMinus) at h
  rw [hAB] at h
  have he : (e i - 1) * (e i + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with h₀ | h₁
  · exact Or.inl (sub_eq_zero.mp h₀)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₁)

end

end SaariVerification.FiniteLaurentNewtonianSystem
