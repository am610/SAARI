import SaariVerification.FiniteTransverseTrueTriangleNewtonian
import SaariVerification.FourEdgeLabeling

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxHeartbeats 4000000 in
/-- The transverse true-edge triangle exclusion applies in every body
labeling and in either circular orientation. -/
theorem finite_transverse_true_triangle_false_reindexed {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (X Y : Fin 4 → K⟦X⟧)
    (R : Fin 4 → Fin 4 → K⟦X⟧) (hSym : ∀ a b, R a b = R b a)
    (hR : ∀ a b, a ≠ b → R a b ≠ 0)
    (p : Equiv.Perm (Fin 4)) (hOuter : ∀ a : Fin 3, IsUnit (R (p 0) (p a.succ)))
    (hSquare : ∀ a b, (X a - X b) * (Y a - Y b) = R a b ^ 2)
    (U : k) (hPotential : (∑ i : Fin 6, (R (fourPairs i).1 (fourPairs i).2 : K⸨X⸩)⁻¹) =
        algebraMap k K⸨X⸩ U) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)) (0 : Derivation k K K)
    let w (a b : Fin 4) := (R a b : K⸨X⸩)⁻¹
    (∀ a, D (D (X a : K⸨X⸩)) = ∑ b, ((X b : K⸨X⸩) - X a) * w a b ^ 3) →
    (∀ a, D (D (Y a : K⸨X⸩)) = ∑ b, ((Y b : K⸨X⸩) - Y a) * w a b ^ 3) →
    let ρ := IsLocalRing.residue K⟦X⟧
    let IsTriangle (A B : Fin 4 → K⟦X⟧) :=
      ρ (A (p 2)) = ρ (A (p 1)) ∧ ρ (A (p 3)) ≠ ρ (A (p 1)) ∧
      ρ (B (p 2)) = ρ (B (p 1)) ∧ ρ (B (p 3)) = ρ (B (p 1))
    IsTriangle X Y ∨ IsTriangle Y X → False := by
  intro t D w hFX hFY ρ IsTriangle hTriangle
  let r (a b : Fin 4) := R (p a) (p b)
  have hPot : (∑ i : Fin 6, (r (fourPairs i).1 (fourPairs i).2 : K⸨X⸩)⁻¹) =
      algebraMap k K⸨X⸩ U := by
    have hEdge (i : Fin 6) : r (fourPairs i).1 (fourPairs i).2 =
        R (fourPairs (fourEdgeOrder p i)).1 (fourPairs (fourEdgeOrder p i)).2 := by
      dsimp only [r]
      rcases fourPairs_fourEdgeOrder p i with h | h
      · rw [h]
      · rw [h, hSym]
    simp_rw [hEdge]
    exact (Equiv.sum_comp (fourEdgeOrder p)
      (fun e => (R (fourPairs e).1 (fourPairs e).2 : K⸨X⸩)⁻¹)).trans hPotential
  have hForce (A : Fin 4 → K⟦X⟧)
      (hA : ∀ a, D (D (A a : K⸨X⸩)) = ∑ b, ((A b : K⸨X⸩) - A a) * w a b ^ 3)
      (a : Fin 4) : D (D (A (p a) : K⸨X⸩)) =
        ∑ b, ((A (p b) : K⸨X⸩) - A (p a)) * (r a b : K⸨X⸩)⁻¹ ^ 3 :=
    (hA (p a)).trans ((Equiv.sum_comp p
      (fun b => ((A b : K⸨X⸩) - A (p a)) * w (p a) b ^ 3)).symm)
  have hApply (A B : Fin 4 → K⟦X⟧)
      (hSq : ∀ a b, (A a - A b) * (B a - B b) = R a b ^ 2)
      (hA : ∀ a, D (D (A a : K⸨X⸩)) = ∑ b, ((A b : K⸨X⸩) - A a) * w a b ^ 3)
      (hB : ∀ a, D (D (B a : K⸨X⸩)) = ∑ b, ((B b : K⸨X⸩) - B a) * w a b ^ 3)
      (h : IsTriangle A B) : False := by
    obtain ⟨hTrue, hLarge, h₂, h₃⟩ := h
    exact finite_transverse_true_triangle_false_of_newtonian (k := k) N hN c (A ∘ p) (B ∘ p) r
      (fun a b => hSym (p a) (p b)) (fun a b hab => hR (p a) (p b) (p.injective.ne hab))
      hOuter (fun a b => hSq (p a) (p b)) U hPot (hForce A hA) (hForce B hB) hTrue hLarge h₂ h₃
  exact hTriangle.elim (hApply X Y hSquare hFX hFY) (hApply Y X
    (fun a b => (mul_comm _ _).trans (hSquare a b)) hFY hFX)

end

end SaariVerification
