import SaariVerification.Newtonian
import SaariVerification.TransversePhysicalTimeSameField

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3300 in
set_option maxHeartbeats 6300000 in
/-- Changing to a monomial physical-time parameter preserves the exact
four-body equations, conservation laws, and finite boundary residues. -/
theorem finite_transverse_newtonian_reexpansion {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (x y : Fin 4 → K⟦X⟧)
    (R : Fin 4 → Fin 4 → K⟦X⟧) (I J U : k) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let ρ := PowerSeries.constantCoeff K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C (ρ (c : A))) (0 : Derivation k K K)
    (∀ i j, R i j = R j i) →
    (∀ i j, i ≠ j → R i j ≠ 0) →
    (∀ i j, (x i - x j) * (y i - y j) = R i j ^ 2) →
    (∀ i, D (D (x i : L)) = ∑ j, ((x j : L) - x i) * (↑(R i j) : L)⁻¹ ^ 3) →
    (∀ i, D (D (y i : L)) = ∑ j, ((y j : L) - y i) * (↑(R i j) : L)⁻¹ ^ 3) →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 →
    (∑ i, (x i : L) * y i) = algebraMap k L I →
    (∑ i, ((x i : L) * D (y i) - D (x i) * y i)) = algebraMap k L J →
    (∑ i, D (x i) * D (y i)) = algebraMap k L U →
    (∑ a : Fin 6, (↑(R (fourPairs a).1 (fourPairs a).2) : L)⁻¹) = algebraMap k L U →
    ∃ (x' y' : Fin 4 → A) (R' : Fin 4 → Fin 4 → A),
      (∀ i, ρ (x' i) = ρ (x i) ∧ ρ (y' i) = ρ (y i)) ∧
      (∀ i j, ρ (R' i j) = ρ (R i j)) ∧
      (∀ i j, R' i j = R' j i) ∧
      (∀ i j, i ≠ j → R' i j ≠ 0) ∧
      (∀ i j, (x' i - x' j) * (y' i - y' j) = R' i j ^ 2) ∧
      (∀ i, E (E (x' i : L)) = ∑ j, ((x' j : L) - x' i) * (↑(R' i j) : L)⁻¹ ^ 3) ∧
      (∀ i, E (E (y' i : L)) = ∑ j, ((y' j : L) - y' i) * (↑(R' i j) : L)⁻¹ ^ 3) ∧
      (∑ i, x' i) = 0 ∧ (∑ i, y' i) = 0 ∧
      (∑ i, (x' i : L) * y' i) = algebraMap k L I ∧
      (∑ i, ((x' i : L) * E (y' i) - E (x' i) * y' i)) = algebraMap k L J ∧
      (∑ i, E (x' i) * E (y' i)) = algebraMap k L U ∧
      (∑ a : Fin 6, (↑(R' (fourPairs a).1 (fourPairs a).2) : L)⁻¹) = algebraMap k L U := by
  intro A L ρ t D E hSym hNe hSq hFX hFY hX hY hI hJ hT hU
  obtain ⟨P, g, _, hρ, hLocal, hD⟩ := exists_transverse_physical_time_reexpansion (k := k) N hN c
  have hTime (x₀ : L) : g (D x₀) = E (g x₀) := by
    simpa only [LaurentSeries.algebraMap_apply] using hD x₀
  have hf : Function.Injective (HahnSeries.ofPowerSeries ℤ K) := HahnSeries.ofPowerSeries_injective
  have hP : Function.Injective P := by
    intro a b h
    apply hf
    apply g.injective
    change g (a : L) = g (b : L)
    rw [hLocal, hLocal, h]
  have hScalar (d : k) : g (algebraMap k L d) = algebraMap k L d := by
    have h : algebraMap k L d = algebraMap K L (algebraMap k K d) := by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C]
    rw [h]
    exact g.commutes _
  have hForces (p : Fin 4 → A)
      (hF : ∀ i, D (D (p i : L)) = ∑ j, ((p j : L) - p i) * (↑(R i j) : L)⁻¹ ^ 3)
      (i : Fin 4) : E (E (P (p i) : L)) =
        ∑ j, ((P (p j) : L) - P (p i)) * (↑(P (R i j)) : L)⁻¹ ^ 3 := by
    simpa only [hTime, hLocal, map_sum, map_mul, map_sub, map_pow, map_inv₀] using
      congrArg g (hF i)
  refine ⟨P ∘ x, P ∘ y, fun i j => P (R i j), fun i => ⟨hρ (x i), hρ (y i)⟩,
    fun i j => hρ (R i j), fun i j => congrArg P (hSym i j),
    fun i j hij => (map_ne_zero_iff P hP).mpr (hNe i j hij), ?_,
    hForces x hFX, hForces y hFY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa only [Function.comp_apply, map_mul, map_sub, map_pow] using congrArg P (hSq i j)
  · simpa only [Function.comp_apply, map_sum, map_zero] using congrArg P hX
  · simpa only [Function.comp_apply, map_sum, map_zero] using congrArg P hY
  · simpa only [Function.comp_apply, hLocal, hScalar, map_sum, map_mul] using congrArg g hI
  · simpa only [Function.comp_apply, hTime, hLocal, hScalar, map_sum, map_mul, map_sub] using congrArg g hJ
  · simpa only [Function.comp_apply, hTime, hLocal, hScalar, map_sum, map_mul] using congrArg g hT
  · simpa only [hLocal, hScalar, map_sum, map_inv₀] using congrArg g hU

end

end SaariVerification
