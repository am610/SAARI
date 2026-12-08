import SaariVerification.FiniteTransverseTriangleJetEquations
import SaariVerification.FiniteTriangleSecondPlusPotential
import SaariVerification.TriangleCenteredPairingSolve

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12400000 in
/-- The fourth inertia coefficient and the first regular potential
coefficient determine the second plus column when their pairings are independent. -/
theorem CenteredTriangle.second_plus_seed {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (a : K) (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : A)
      let x₂ (i : Fin 3) := coeff K 2 (P.x i)
      let y₀ := ρ ∘ P.y
      let FY := triangleNewtonForce β y₀
      let dx := triangleCircularDifferences P.x
      let dy := triangleCircularDifferences P.y
      let B₁ (i : Fin 3) := ρ (dx i) * coeff K 1 (dy i) + coeff K 1 (dx i) * ρ (dy i)
      let B₂ (i : Fin 3) := ρ (dx i) * coeff K 2 (dy i) + coeff K 1 (dx i) * coeff K 1 (dy i)
      let R (i : Fin 3) := -(1 / 2 : K) * (β i)⁻¹ ^ 3 * B₂ i + (3 / 8 : K) * (β i)⁻¹ ^ 5 * (B₁ i) ^ 2
      let b := -(12 * coeff K 4 (P.wPlus * P.wMinus) +
        ∑ i, (ρ (P.x i) * coeff K 2 (P.y i) + coeff K 1 (P.x i) * coeff K 1 (P.y i)))
      let c := -2 * ((∑ i, R i) + (∑ i, coeff K 1 (↑(P.e i)⁻¹ : A)))
      let u := y₀ 0 - y₀ 2
      let v := y₀ 1 - y₀ 2
      let w := FY 0 - FY 2
      let z := FY 1 - FY 2
      let d := u * z - v * w
      d ≠ 0 →
      x₂ 0 = (b * z - v * c) / d ∧ x₂ 1 = (u * c - b * w) / d ∧ x₂ 2 = -x₂ 0 - x₂ 1 := by
  intro A t ρ D S P hn β x₂ y₀ FY dx dy B₁ B₂ R b c u v w z d hd
  have hJet := CenteredTriangle.jet_equations a I J U S P hn
  have hI := hJet.2.2.2.2.1 4
  norm_num at hI
  simp only [powerSeries_coeff_two_mul, Finset.sum_add_distrib] at hI
  have hB : (∑ i, x₂ i * y₀ i) = b := by
    change (∑ i, coeff K 2 (P.x i) * ρ (P.y i)) = _
    dsimp only [b, ρ]
    rw [Finset.sum_add_distrib]
    linear_combination hI
  have hU := hJet.2.2.2.2.2 1 (by decide)
  have hP : (∑ i, coeff K 2 (↑(P.u i)⁻¹ : A)) = (1 / 2 : K) * (∑ i, x₂ i * FY i) + ∑ i, R i :=
    finite_triangle_second_plus_inner_potential P.u P.x P.y P.inner_square
  change (∑ i, coeff K 2 (↑(P.u i)⁻¹ : A)) + (∑ i, coeff K 1 (↑(P.e i)⁻¹ : A)) = 0 at hU
  rw [hP] at hU
  have hC : (∑ i, x₂ i * FY i) = c := by dsimp only [c]; linear_combination 2 * hU
  have hx : (∑ i, x₂ i) = 0 := by
    simpa only [x₂, map_sum, map_zero] using congrArg (coeff K 2) P.centered_x
  exact triangle_centered_pairing_solve x₂ y₀ FY hx b c hB hC hd

end

end SaariVerification.FiniteLaurentNewtonianSystem
