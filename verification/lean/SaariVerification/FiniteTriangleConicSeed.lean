import SaariVerification.FiniteTriangleSecondPlusInitialization
import SaariVerification.FiniteTransverseTriangleExteriorConic

namespace SaariVerification

open PowerSeries
open scoped PowerSeries LaurentSeries

/-- Initialize the triangular recurrence in terms of the exterior
conic slope, the third signed length, and the angular value. -/
def TriangleJetSeed.ofConic {K : Type*} [Field K]
    (x y r : Fin 3 → K) (q h ℓ : K) : TriangleJetSeed K :=
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let bScale := (u ^ 2 - 1) / (x 2 - x 0)
  TriangleJetSeed.ofExterior x y r ![(h * u)⁻¹, (h * v)⁻¹, h⁻¹]
    (x 2 + bScale⁻¹) (h ^ 2 * bScale) ℓ

open FiniteLaurentNewtonianSystem

set_option maxRecDepth 4900 in
set_option maxHeartbeats 17700000 in
/-- The normalized triangular chart makes every positive computed
potential coefficient vanish at its admissible exterior conic seed. -/
theorem TriangleJetSeed.conic_potentialCoeff_eq_zero {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) (hI : I ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let x := ρ ∘ P.x
      let y := ρ ∘ P.y
      let β (i : Fin 3) := ρ (P.u i : K⟦X⟧)
      let F := triangleNewtonForce β y
      let r (i : Fin 3) := ρ (P.e i : K⟦X⟧)
      let q := (r 1 / r 2 - 1) / (r 0 / r 2 - 1)
      let h := r 2
      let ℓ := -(algebraMap k K J) / 2
      let c := (x 2 - x 0) / (x 2 - x 1)
      let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
      let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
      let bScale := (u ^ 2 - 1) / (x 2 - x 0)
      let a := x 2 + bScale⁻¹
      (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2) ≠ 0 →
      h ≠ 0 ∧ 1 - c * q ^ 2 ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ bScale ≠ 0 ∧ a ≠ 0 ∧
      ∀ j : ℕ, 0 < j → TriangleJetCoefficients.potentialCoeff
        (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y (fun i => (β i)⁻¹) q h ℓ) (j + 1)) j = 0 := by
  intro t ρ D S P hn x y β F r q h ℓ c u v bScale a hd
  let A := K⟦X⟧
  let a₀ := 4 * ρ P.wPlus
  let b₀ := 4 * ρ P.wMinus
  obtain ⟨ha, hb, _, _, _⟩ := CenteredTriangle.exterior_seed I J U hI S P hn
  have ha₀ : a₀ ≠ 0 := ha
  have hb₀ : b₀ ≠ 0 := hb
  have hβ (i : Fin 3) : β i ≠ 0 := ((P.u i).map ρ.toMonoidHom).ne_zero
  have hr (i : Fin 3) : r i ≠ 0 := ((P.e i).map ρ.toMonoidHom).ne_zero
  have hInner (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := by
    have h := congrArg ρ (P.inner_square i)
    rw [map_pow, map_triangle_edge_product] at h
    exact h
  have hX : Function.Injective x := triangle_left_column_injective β x y hβ hInner
  have hShift : ρ ((PowerSeries.X : A) ^ (2 * P.n)) = 0 := by
    rw [hn, Nat.mul_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hOuter (i : Fin 3) : r i ^ 2 = (a₀ - x i) * b₀ := by
    have h := congrArg ρ (P.outer_square i)
    simp only [map_pow, map_mul, map_sub, map_ofNat, hShift, zero_mul, sub_zero] at h
    exact h
  obtain ⟨_, _, _, _, hDen, hU, hV, hB, hA⟩ := finite_transverse_triangle_exterior_conic_chart x r hX hr
    a₀ b₀ hb₀ hOuter
  have hh : h ≠ 0 := hr 2
  have hU' : u = r 0 / h := hU.symm
  have hV' : v = r 1 / h := hV.symm
  have hu : u ≠ 0 := hU'.trans_ne (div_ne_zero (hr 0) hh)
  have hv : v ≠ 0 := hV'.trans_ne (div_ne_zero (hr 1) hh)
  have hBr : b₀ = h ^ 2 * bScale := by
    change b₀ = h ^ 2 * ((u ^ 2 - 1) / (x 2 - x 0))
    rw [hU', ← mul_div_assoc]
    exact hB
  have hBs : bScale ≠ 0 := right_ne_zero_of_mul (hBr.symm.trans_ne hb₀)
  have hAr : a₀ = a := by
    have he : h ^ 2 / b₀ = 1 / bScale := by
      apply (div_eq_div_iff hb₀ hBs).mpr
      rw [hBr, one_mul]
    rw [one_div] at he
    change a₀ = x 2 + bScale⁻¹
    rw [hA, he]
  have he : ![(h * u)⁻¹, (h * v)⁻¹, h⁻¹] = fun i => (r i)⁻¹ := by
    funext i
    fin_cases i
    · change (h * u)⁻¹ = (r 0)⁻¹
      rw [hU', mul_comm, div_mul_cancel₀ _ hh]
    · change (h * v)⁻¹ = (r 1)⁻¹
      rw [hV', mul_comm, div_mul_cancel₀ _ hh]
    · rfl
  have hSeed := TriangleJetSeed.ofExterior_eq_exact_seed I J U hI S P hn hd
  have hSeed' : TriangleJetSeed.ofConic x y (fun i => (β i)⁻¹) q h ℓ =
      (TriangleJetCoefficients.ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus).seed := by
    change TriangleJetSeed.ofExterior x y (fun i => (β i)⁻¹) ![(h * u)⁻¹, (h * v)⁻¹, h⁻¹] a (h ^ 2 * bScale) ℓ = _
    rw [he, ← hAr, ← hBr]
    exact hSeed
  refine ⟨hh, hDen, hu, hv, hBs, hAr ▸ ha₀, fun j hj => ?_⟩
  rw [hSeed']
  exact TriangleJetCoefficients.calculate_potentialCoeff_eq_zero I J U j hj S P hn

end SaariVerification
