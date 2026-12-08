import SaariVerification.FiniteTrueTripleCentered
import SaariVerification.FiniteTriangleCenteredInvariants
import SaariVerification.FiniteTrianglePotentialPowerSeries

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4300 in
set_option maxHeartbeats 11000000 in
/-- The true-triple conserved moment and potential take regular
power-series form after separating the exterior center. -/
theorem CenteredTrueTriple.conserved_series {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    {S : FiniteLaurentNewtonianSystem k K D I J U} (P : CenteredTrueTriple S) :
    let A := K⟦X⟧
    let z := (PowerSeries.X : A)
    12 * (P.wPlus * P.wMinus) + z ^ (4 * P.m) * (∑ i, P.x i * P.y i) = algebraMap k A I ∧
      (∑ i, (↑(P.u i)⁻¹ : A)) + z ^ (2 * P.m) * (∑ i, (↑(P.e i)⁻¹ : A)) =
        z ^ (2 * P.m) * algebraMap k A U := by
  intro A z
  let F := K⸨X⸩
  let f := HahnSeries.ofPowerSeries ℤ K
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let X (i : Fin 3) := z ^ (2 * P.m) * P.x i
  let Y (i : Fin 3) := z ^ (2 * P.m) * P.y i
  have hX : ∑ i, X i = 0 := by rw [show (∑ i, X i) = ∑ i, z ^ (2 * P.m) * P.x i from rfl,
    ← Finset.mul_sum, P.centered_x, mul_zero]
  have hY : ∑ i, Y i = 0 := by rw [show (∑ i, Y i) = ∑ i, z ^ (2 * P.m) * P.y i from rfl,
    ← Finset.mul_sum, P.centered_y, mul_zero]
  have hMoment : ∑ i, S.x i * S.y i = algebraMap k A I := by
    apply hf
    simpa only [map_sum f, map_mul f] using S.moment
  have hCenter : (∑ i, S.x i * S.y i) = 12 * (P.wPlus * P.wMinus) + ∑ i, X i * Y i := by
    rw [P.position_x, P.position_y]
    exact four_centered_pairing X Y P.wPlus P.wMinus hX hY
  have hProd (i : Fin 3) : X i * Y i = z ^ (4 * P.m) * (P.x i * P.y i) := by
    dsimp only [X, Y]
    rw [mul_mul_mul_comm (z ^ (2 * P.m)), ← pow_add, show 2 * P.m + 2 * P.m = 4 * P.m by omega]
  rw [hCenter] at hMoment
  simp_rw [hProd, ← Finset.mul_sum] at hMoment
  refine ⟨hMoment, finite_triangle_potential_powerSeries (2 * P.m) P.u P.e U ?_⟩
  let r (i : Fin 3) := f (z ^ (2 * P.m) * (P.u i : A))
  let e (i : Fin 3) := f (P.e i : A)
  have hR₀ : r 0 = f (S.length 1 2) := congrArg f (P.inner_length 0).symm
  have hR₁ : r 1 = f (S.length 2 3) := congrArg f (P.inner_length 1).symm
  have hR₂ : r 2 = f (S.length 1 3) := (congrArg f (P.inner_length 2).symm).trans
    (congrArg f (S.length_symm 3 1))
  have hE (i : Fin 3) : e i = f (S.length 0 i.succ) := congrArg f (P.outer_length i)
  have h := S.potential
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change (f (S.length 0 1))⁻¹ + ((f (S.length 0 2))⁻¹ + ((f (S.length 0 3))⁻¹ +
    ((f (S.length 1 2))⁻¹ + ((f (S.length 1 3))⁻¹ + (f (S.length 2 3))⁻¹)))) = algebraMap k F U at h
  rw [← hR₀, ← hR₁, ← hR₂] at h
  change (f (S.length 0 1))⁻¹ + ((f (S.length 0 2))⁻¹ + ((f (S.length 0 3))⁻¹ +
    ((r 0)⁻¹ + ((r 2)⁻¹ + (r 1)⁻¹)))) = algebraMap k F U at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change ((r 0)⁻¹ + (r 1)⁻¹ + (r 2)⁻¹) + ((e 0)⁻¹ + (e 1)⁻¹ + (e 2)⁻¹) = _
  have he₀ : e 0 = f (S.length 0 1) := hE 0
  have he₁ : e 1 = f (S.length 0 2) := hE 1
  have he₂ : e 2 = f (S.length 0 3) := hE 2
  rw [he₀, he₁, he₂]
  change _ = algebraMap k F U
  linear_combination h

set_option maxHeartbeats 6000000 in
/-- The limiting outer squares agree, and the leading signed
reciprocals of the true triple sum to zero. -/
theorem CenteredTrueTriple.leading_conserved_values {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    {S : FiniteLaurentNewtonianSystem k K D I J U} (P : CenteredTrueTriple S) :
    let A := K⟦X⟧
    let ρ := constantCoeff K
    (∑ i, (ρ (P.u i : A))⁻¹) = 0 ∧
      (3 / 4 : K) * (4 * ρ P.wPlus) * (4 * ρ P.wMinus) = algebraMap k K I ∧
      ∀ i, ρ (P.e i : A) ^ 2 = (4 * ρ P.wPlus) * (4 * ρ P.wMinus) := by
  intro A ρ
  obtain ⟨hI, hU⟩ := P.conserved_series
  have hz : ρ (PowerSeries.X : A) = 0 := constantCoeff_X
  have hm := P.positive_order
  have h₂ : 2 * P.m ≠ 0 := by omega
  have h₄ : 4 * P.m ≠ 0 := by omega
  have hV := congrArg ρ hU
  have hM := congrArg ρ hI
  have hScalar (c : k) : ρ (algebraMap k A c) = algebraMap k K c := by
    rw [PowerSeries.algebraMap_apply, constantCoeff_C]
  change ρ (12 * (P.wPlus * P.wMinus) + (PowerSeries.X : A) ^ (4 * P.m) * (∑ i, P.x i * P.y i)) =
    ρ (algebraMap k A I) at hM
  simp only [map_add ρ, map_mul ρ, map_pow ρ, map_ofNat ρ, hz, zero_pow h₄, zero_mul, add_zero, hScalar] at hM
  change ρ ((∑ i, (↑(P.u i)⁻¹ : A)) + (PowerSeries.X : A) ^ (2 * P.m) * (∑ i, (↑(P.e i)⁻¹ : A))) =
    ρ ((PowerSeries.X : A) ^ (2 * P.m) * algebraMap k A U) at hV
  simp only [map_add ρ, map_sum ρ, map_mul ρ, map_pow ρ, map_units_inv, hz, zero_pow h₂, zero_mul, add_zero] at hV
  refine ⟨hV, by linear_combination hM, fun i => ?_⟩
  rw [← map_pow ρ, P.outer_square]
  simp only [map_mul ρ, map_sub ρ, map_ofNat ρ, map_pow ρ, hz, zero_pow h₂, zero_mul, sub_zero]

end

end SaariVerification.FiniteLaurentNewtonianSystem
