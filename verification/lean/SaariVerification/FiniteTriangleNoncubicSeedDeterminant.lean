import SaariVerification.FiniteTransverseTriangleJetProfiles
import SaariVerification.TriangleProportionalPairing
import SaariVerification.TriangleResonantPairing

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4700 in
set_option maxHeartbeats 13300000 in
/-- Every noncubic normalized transverse triangle has an invertible
linear system for the resonant second plus coefficient. -/
theorem CenteredTriangle.noncubic_seed_determinant_ne_zero {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : K⟦X⟧)
      let z (i : Fin 3) := (β i)⁻¹
      let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
      let y := ρ ∘ P.y
      let F := triangleNewtonForce β y
      q ≠ 0 → (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2) ≠ 0 := by
  intro t ρ D S P hn β z q y F hq
  let x := ρ ∘ P.x
  let w (i : Fin 3) := z i ^ 3
  let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
  let s := z 0 * z 1 * z 2
  have hβ (i : Fin 3) : β i ≠ 0 := ((P.u i).map ρ.toMonoidHom).ne_zero
  have hz (i : Fin 3) : z i ≠ 0 := inv_ne_zero (hβ i)
  have hX : (∑ i, x i) = 0 := by simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_x
  have hY : (∑ i, y i) = 0 := by simpa only [y, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_y
  have hSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := by
    have h := congrArg ρ (P.inner_square i)
    rw [map_pow, map_triangle_edge_product] at h
    exact h
  have hY₀ : triangleCircularDifferences y 0 ≠ 0 := by
    have h := (hSq 0).trans (triangle_edge_product_eq_circular_differences x y 0)
    exact right_ne_zero_of_mul (h.symm.trans_ne (pow_ne_zero _ (hβ 0)))
  have hDX : ρ ∘ triangleCircularDifferences P.x = triangleCircularDifferences x :=
    funext fun i => map_triangle_circular_differences ρ.toAddMonoidHom P.x i
  have hDY : ρ ∘ triangleCircularDifferences P.y = triangleCircularDifferences y :=
    funext fun i => map_triangle_circular_differences ρ.toAddMonoidHom P.y i
  have hData := CenteredTriangle.jet_profiles (1 / 2 : K) (by norm_num) I J U S P hn
  have hZ : (∑ i, z i) = 0 := hData.1
  have hAlternatives := hData.2.resolve_left hq
  rw [hDX, hDY] at hAlternatives
  rcases hAlternatives with ⟨_, μ, hμ⟩ | ⟨hRecip, hW, hRatios⟩
  · exact triangle_proportional_pairing_determinant_ne_zero β x y hβ hX hY hSq hZ μ
      (triangle_centered_columns_proportional_of_differences x y hX hY μ hμ) hq
  · have hNZ (i : Fin 3) : W i ≠ 0 := hW i
    let m := triangleCircularDifferences y 0 / W 0
    have hm : m ≠ 0 := div_ne_zero hY₀ (hNZ 0)
    have hEdge (i : Fin 3) : triangleCircularDifferences y i = m * W i := by
      have h : triangleCircularDifferences y i / triangleCircularDifferences y 0 = W i / W 0 := hRatios i
      apply mul_right_cancel₀ (hNZ 0)
      calc
        _ = W i * triangleCircularDifferences y 0 := (div_eq_div_iff hY₀ (hNZ 0)).mp h
        _ = _ := by dsimp only [m]; field_simp [hNZ 0]; ring
    have hF : triangleWeightedForce w y = F := by
      funext i
      fin_cases i <;> simp only [F, triangleWeightedForce, triangleNewtonForce, w, z, div_eq_mul_inv, inv_pow]
    have hP : q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := hRecip
    have h := triangle_independent_pairing_determinant_ne_zero z y hz hZ hY m hm hP hNZ hEdge
    change (y 0 - y 2) * (triangleWeightedForce w y 1 - triangleWeightedForce w y 2) -
      (y 1 - y 2) * (triangleWeightedForce w y 0 - triangleWeightedForce w y 2) ≠ 0 at h
    rwa [hF] at h

end

end SaariVerification.FiniteLaurentNewtonianSystem
