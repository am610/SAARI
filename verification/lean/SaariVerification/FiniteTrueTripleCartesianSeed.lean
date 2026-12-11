import SaariVerification.FiniteTrueTripleSixthInertia
import SaariVerification.FiniteTrueTripleNormalizedResidues
import SaariVerification.FiniteTrueTripleOuterVelocity
import SaariVerification.TrueTripleParallelModes

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4400 in
set_option maxHeartbeats 14000000 in
/-- The normalized cube-root chart determines the Cartesian exterior seed,
the free parallel modes, and their first inertia relation. -/
theorem CenteredTrueTriple.cartesian_seed {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a ι : K) (ha : a ^ 2 = 3 / 2) (hι : ι ^ 2 = -1) (I J U : k) (hI : algebraMap k K I = 3 / 4) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := constantCoeff K
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (T : CenteredTrueTriple S), T.m = 1 →
      ρ (T.u 0 : K⟦X⟧) = 1 → ρ (T.x 1) - ρ (T.x 0) = 1 → (∀ i, ρ (T.x i) = ρ (T.y i)) →
      let ω := ρ (T.u 1 : K⟦X⟧)
      let ζ : Fin 3 → K := ![1, ω, ω ^ 2]
      let r := 2 * ω + 1
      let p := 4 * ρ T.wPlus
      let q := 4 * ρ T.wMinus
      let V := 4 * coeff K 3 T.wPlus
      let W := 4 * coeff K 3 T.wMinus
      let X := (p + q) / 2
      let Y := (p - q) / (2 * ι)
      let spin := V / (ι * p)
      let v (i : Fin 3) := coeff K 2 (T.x i)
      let P := (v 0 + ω ^ 2 * v 1 + ω * v 2) / 3
      let Q := (v 0 + ω * v 1 + ω ^ 2 * v 2) / 3
      let σ := ∑ i, (ρ (T.e i : K⟦X⟧))⁻¹ ^ 3
      ω ^ 2 + ω + 1 = 0 ∧ X ^ 2 + Y ^ 2 = 1 ∧
      (V + W) / 2 = -spin * Y ∧ (V - W) / (2 * ι) = spin * X ∧
      (∀ i, v i = P * ζ i + Q * ζ i ^ 2) ∧
      (3 / 4 : K) * spin ^ 2 - (3 + r) * Q - (2 / 27 : K) * σ = 0 := by
  intro t D ρ S T hm hβ hDiff hXY ω ζ r p q V W X Y spin v P Q σ
  obtain ⟨hω, hβζ, hCol, _, hUnit⟩ := T.normalized_residues hI hβ hDiff (funext hXY)
  change ω ^ 2 + ω + 1 = 0 at hω
  have ha₀ : a ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ (0 : ℕ))] at ha; norm_num at ha
  obtain ⟨hV, hW⟩ := CenteredTrueTriple.outer_velocity_coefficients a ha₀ I J U S T hm
  have hTang : q * V + p * W = 0 := by
    apply mul_left_cancel₀ ha₀
    rw [mul_zero]
    dsimp only [p, q, V, W]
    linear_combination (4 / 9 : K) * hV + (4 / 9 : K) * hW
  obtain ⟨hUnitXY, hVX, hVY, hVW⟩ := true_triple_exterior_cartesian_data ι p q V W hι hUnit hTang
  have hv : ∑ i, v i = 0 := by
    simpa only [v, map_sum, map_zero] using congrArg (coeff K 2) T.centered_x
  obtain ⟨hMode, hSum⟩ := true_triple_parallel_modes ω hω v hv
  change (∑ i, ζ i * v i) = 3 * Q at hSum
  have hζ (i : Fin 3) : ρ (T.x i) = ζ i / (ω - 1) := by
    have h := (hCol i).1
    rw [hβζ] at h
    exact h
  have hDot : (∑ i, ρ (T.x i) * v i) = (3 * Q) / (ω - 1) := by
    simp only [hζ, div_mul_eq_mul_div, ← Finset.sum_div, hSum]
  have hω₁ : ω - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hω
    norm_num at hω
  have hInv : 6 / (ω - 1) = -(3 + r) := by
    apply (div_eq_iff hω₁).2
    dsimp only [r]
    linear_combination 2 * hω
  have hDot' : 2 * (∑ i, ρ (T.x i) * v i) = -(3 + r) * Q := by
    rw [hDot, ← hInv]
    ring
  have hMoment := CenteredTrueTriple.sixth_inertia_equation a ha I J U hI S T hm hβ hXY
  change 2 * (∑ i, ρ (T.x i) * v i) + 12 * coeff K 3 T.wPlus * coeff K 3 T.wMinus - (2 / 27 : K) * σ = 0 at hMoment
  change V * W = spin ^ 2 at hVW
  dsimp only [V, W] at hVW
  rw [hDot'] at hMoment
  exact ⟨hω, hUnitXY, hVX, hVY, hMode, by linear_combination hMoment - (3 / 4 : K) * hVW⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
