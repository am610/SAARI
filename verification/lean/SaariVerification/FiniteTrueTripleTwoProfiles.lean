import SaariVerification.FiniteTrueTripleSignReversal

namespace SaariVerification

open PowerSeries TrueTripleCoefficientTable
open scoped PowerSeries LaurentSeries BigOperators

/-- The exact sign reversal and cyclic relabeling leave only these two
arithmetic profiles to check in the normalized true triple. -/
def TwoProfileTrueTripleReplayObstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A : CartesianSeed K),
    A.omega ^ 2 + A.omega + 1 = 0 → A.imaginary ^ 2 = -1 → A.offsetX ^ 2 + A.offsetY ^ 2 = 1 →
    (A.sign = ![1, 1, 1] ∨ A.sign = ![1, 1, -1]) →
    (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond - (2 / 27 : K) * (∑ i, A.sign i) = 0 →
    (∀ n : ℕ, 0 < n → A.replayInertia (Rat.castHom K) n = 0) → False

set_option maxRecDepth 4700 in
set_option maxHeartbeats 14000000 in
theorem normalized_true_triple_obstruction_of_two_replays (h : TwoProfileTrueTripleReplayObstruction) :
    NormalizedTrueTripleJetObstruction := by
  intro K _ _ _ a I J U hI ha t D S P hm hβ hDiff hXY
  let ρ := constantCoeff K
  let e (i : Fin 3) := ρ (P.e i : K⟦X⟧)
  have hI' : algebraMap K K I = 3 / 4 := hI
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
  have hι₀ : ι ≠ 0 := by intro he; rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hι; norm_num at hι
  let unit := Units.mk0 ι hι₀
  have hUse (J' U' : K) (T : FiniteLaurentNewtonianSystem K K D I J' U') (Q : T.CenteredTrueTriple)
      (hQ : Q.m = 1) (hQβ : ρ (Q.u 0 : K⟦X⟧) = 1) (hQdiff : ρ (Q.x 1) - ρ (Q.x 0) = 1)
      (hQxy : ∀ i, ρ (Q.x i) = ρ (Q.y i))
      (hE : (fun i => ρ (Q.e i : K⟦X⟧)) = ![1, 1, 1] ∨ (fun i => ρ (Q.e i : K⟦X⟧)) = ![1, 1, -1]) : False := by
    obtain ⟨A, hω, hi, hUnit, _, hSix, hJets, hResidues⟩ :=
      FiniteLaurentNewtonianSystem.CenteredTrueTriple.exists_cartesian_replay a ι ha hι I J' U' hI' T Q hQ hQβ hQdiff hQxy
    have hS : A.sign = fun i => ρ (Q.e i : K⟦X⟧) := by
      funext i
      rw [hResidues]
      rcases hE with hE | hE
      · have he := congrFun hE i
        have hv : (![1, 1, 1] : Fin 3 → K) i = 1 := by fin_cases i <;> rfl
        rw [hv] at he
        change ρ (Q.e i : K⟦X⟧) = 1 at he
        rw [he, inv_one, one_pow]
      · have he := congrFun hE i
        change ρ (Q.e i : K⟦X⟧) = (![1, 1, -1] : Fin 3 → K) i at he
        rw [he]
        fin_cases i <;> norm_num
    have hSA : A.sign = ![1, 1, 1] ∨ A.sign = ![1, 1, -1] := by rwa [hS]
    exact h K A hω (hi ▸ hι) hUnit hSA hSix hJets
  obtain ⟨_, _, _, hE, _⟩ := P.normalized_residues hI' hβ hDiff (funext hXY)
  obtain ⟨j, hSigns⟩ := exists_canonical_true_triple_sign_cycle e hE
  obtain ⟨T, Q, hQ, hQβ, hQdiff, hQxy, hOuter⟩ :=
    FiniteLaurentNewtonianSystem.exists_cyclic_normalized_true_triple a I J U hI' ha S P hm hβ hDiff hXY j
  have hCanonical : TrueTripleCanonicalSigns (fun i => ρ (Q.e i : K⟦X⟧)) := by
    have he : (fun i => ρ (Q.e i : K⟦X⟧)) = fun i => e (i + j) := funext hOuter
    rwa [he]
  rcases hCanonical with hPos | hNeg | hOne | hTwo
  · exact hUse J U T Q hQ hQβ hQdiff hQxy (Or.inl hPos)
  · obtain ⟨R, W, hW, hWβ, hWdiff, hWxy, hNegated⟩ :=
      FiniteLaurentNewtonianSystem.exists_sign_reversed_normalized_true_triple a I J U unit hι ha T Q hQ hQβ hQdiff
    apply hUse _ _ R W hW hWβ hWdiff hWxy
    left
    funext i
    rw [hNegated]
    have he := congrFun hNeg i
    change ρ (Q.e i : K⟦X⟧) = (![-1, -1, -1] : Fin 3 → K) i at he
    rw [he]
    fin_cases i <;> norm_num
  · exact hUse J U T Q hQ hQβ hQdiff hQxy (Or.inr hOne)
  · obtain ⟨R, W, hW, hWβ, hWdiff, hWxy, hNegated⟩ :=
      FiniteLaurentNewtonianSystem.exists_sign_reversed_normalized_true_triple a I J U unit hι ha T Q hQ hQβ hQdiff
    obtain ⟨M, L, hL, hLβ, hLdiff, hLxy, hCycle⟩ :=
      FiniteLaurentNewtonianSystem.exists_cyclic_normalized_true_triple a I _ _ hI' ha R W hW hWβ hWdiff hWxy 1
    apply hUse _ _ M L hL hLβ hLdiff hLxy
    right
    funext i
    rw [hCycle, hNegated]
    have he := congrFun hTwo (i + 1)
    change ρ (Q.e (i + 1) : K⟦X⟧) = (![1, -1, -1] : Fin 3 → K) (i + 1) at he
    rw [he]
    fin_cases i
    · change -(-1 : K) = 1
      exact neg_neg 1
    · change -(-1 : K) = 1
      exact neg_neg 1
    · rfl

end SaariVerification
