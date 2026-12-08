import SaariVerification.FiniteTrueTripleCyclicRelabel
import SaariVerification.FiniteTrueTripleReplay

namespace SaariVerification

open PowerSeries TrueTripleCoefficientTable
open scoped PowerSeries LaurentSeries BigOperators

/-- A cyclic shift puts three exterior signs into one of four ordered profiles. -/
def TrueTripleCanonicalSigns {K : Type*} [Field K] (sign : Fin 3 → K) : Prop :=
  sign = ![1, 1, 1] ∨ sign = ![-1, -1, -1] ∨ sign = ![1, 1, -1] ∨ sign = ![1, -1, -1]

theorem exists_canonical_true_triple_sign_cycle {K : Type*} [Field K] (e : Fin 3 → K)
    (he : ∀ i, e i = 1 ∨ e i = -1) : ∃ j : Fin 3, TrueTripleCanonicalSigns (fun i => e (i + j)) := by
  rcases he 0 with h₀ | h₀ <;> rcases he 1 with h₁ | h₁ <;> rcases he 2 with h₂ | h₂
  · refine ⟨0, Or.inl ?_⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨0, Or.inr (Or.inr (Or.inl ?_))⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨2, Or.inr (Or.inr (Or.inl ?_))⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨0, Or.inr (Or.inr (Or.inr ?_))⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨1, Or.inr (Or.inr (Or.inl ?_))⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨1, Or.inr (Or.inr (Or.inr ?_))⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨2, Or.inr (Or.inr (Or.inr ?_))⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  · refine ⟨0, Or.inr (Or.inl ?_)⟩
    funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂

/-- The arithmetic obstruction required for the four canonical
sign profiles of the normalized true triple. -/
def CanonicalTrueTripleReplayObstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A : CartesianSeed K),
    A.omega ^ 2 + A.omega + 1 = 0 → A.imaginary ^ 2 = -1 → A.offsetX ^ 2 + A.offsetY ^ 2 = 1 →
    TrueTripleCanonicalSigns A.sign →
    (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond - (2 / 27 : K) * (∑ i, A.sign i) = 0 →
    (∀ n : ℕ, 0 < n → A.replayInertia (Rat.castHom K) n = 0) → False

set_option maxHeartbeats 14000000 in
/-- Closing the four canonical arithmetic profiles closes the normalized chart. -/
theorem normalized_true_triple_obstruction_of_canonical_replay (h : CanonicalTrueTripleReplayObstruction) :
    NormalizedTrueTripleJetObstruction := by
  intro K _ _ _ a I J U hI ha t D S P hm hβ hDiff hXY
  let ρ := constantCoeff K
  let e (i : Fin 3) := ρ (P.e i : K⟦X⟧)
  have hI' : algebraMap K K I = 3 / 4 := hI
  obtain ⟨_, _, _, hE, _⟩ := P.normalized_residues hI' hβ hDiff (funext hXY)
  obtain ⟨j, hSigns⟩ := exists_canonical_true_triple_sign_cycle e hE
  obtain ⟨T, Q, hQ, hQβ, hQdiff, hQxy, hOuter⟩ :=
    FiniteLaurentNewtonianSystem.exists_cyclic_normalized_true_triple a I J U hI' ha S P hm hβ hDiff hXY j
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
  obtain ⟨A, hω, hi, hUnit, _, hSix, hJets, hResidues⟩ :=
    FiniteLaurentNewtonianSystem.CenteredTrueTriple.exists_cartesian_replay a ι ha hι I J U hI' T Q hQ hQβ hQdiff hQxy
  have hS (i : Fin 3) : A.sign i = e (i + j) := by
    rw [hResidues, hOuter]
    change (e (i + j))⁻¹ ^ 3 = _
    rcases hE (i + j) with he | he <;> change e (i + j) = _ at he <;> norm_num [he]
  rw [← funext hS] at hSigns
  exact h K A hω (hi ▸ hι) hUnit hSigns hSix hJets

end SaariVerification
