import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.FourEdgeLabeling

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

namespace FiniteLaurentNewtonianSystem

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}

set_option maxRecDepth 3400 in
/-- A body permutation preserves the inertial equations and conserved quantities. -/
def reindex (S : FiniteLaurentNewtonianSystem k K D I J U)
    (p : Equiv.Perm (Fin 4)) : FiniteLaurentNewtonianSystem k K D I J U where
  x := S.x ∘ p
  y := S.y ∘ p
  length i j := S.length (p i) (p j)
  length_symm i j := S.length_symm (p i) (p j)
  length_ne_zero i j h := S.length_ne_zero (p i) (p j) (p.injective.ne h)
  length_sq i j := S.length_sq (p i) (p j)
  acceleration_x i :=
    (S.acceleration_x (p i)).trans ((Equiv.sum_comp p
      (fun j => ((S.x j : K⸨X⸩) - S.x (p i)) * (↑(S.length (p i) j) : K⸨X⸩)⁻¹ ^ 3)).symm)
  acceleration_y i :=
    (S.acceleration_y (p i)).trans ((Equiv.sum_comp p
      (fun j => ((S.y j : K⸨X⸩) - S.y (p i)) * (↑(S.length (p i) j) : K⸨X⸩)⁻¹ ^ 3)).symm)
  centered_x := (Equiv.sum_comp p S.x).trans S.centered_x
  centered_y := (Equiv.sum_comp p S.y).trans S.centered_y
  moment := (Equiv.sum_comp p (fun i => (S.x i : K⸨X⸩) * S.y i)).trans S.moment
  angular := (Equiv.sum_comp p (fun i =>
    (S.x i : K⸨X⸩) * D (S.y i) - D (S.x i) * S.y i)).trans S.angular
  kinetic := (Equiv.sum_comp p (fun i => D (S.x i) * D (S.y i))).trans S.kinetic
  potential := by
    have hEdge (e : Fin 6) :
        S.length (p (fourPairs e).1) (p (fourPairs e).2) = S.edge (fourEdgeOrder p e) := by
      change _ = S.length (fourPairs (fourEdgeOrder p e)).1 (fourPairs (fourEdgeOrder p e)).2
      rcases fourPairs_fourEdgeOrder p e with h | h
      · rw [h]
      · rw [h, S.length_symm]
    simp_rw [hEdge]
    exact (Equiv.sum_comp (fourEdgeOrder p) (fun e => (S.edge e : K⸨X⸩)⁻¹)).trans S.potential

theorem edge_reindex (S : FiniteLaurentNewtonianSystem k K D I J U)
    (p : Equiv.Perm (Fin 4)) (e : Fin 6) : (S.reindex p).edge e = S.edge (fourEdgeOrder p e) := by
  change S.length (p (fourPairs e).1) (p (fourPairs e).2) =
    S.length (fourPairs (fourEdgeOrder p e)).1 (fourPairs (fourEdgeOrder p e)).2
  rcases fourPairs_fourEdgeOrder p e with h | h
  · rw [h]
  · rw [h, S.length_symm]

/-- Exchanging the two circular columns reverses the signed angular momentum. -/
def exchange_columns (S : FiniteLaurentNewtonianSystem k K D I J U) :
    FiniteLaurentNewtonianSystem k K D I (-J) U where
  x := S.y
  y := S.x
  length := S.length
  length_symm := S.length_symm
  length_ne_zero := S.length_ne_zero
  length_sq i j := (mul_comm _ _).trans (S.length_sq i j)
  acceleration_x := S.acceleration_y
  acceleration_y := S.acceleration_x
  centered_x := S.centered_y
  centered_y := S.centered_x
  moment := by
    calc
      _ = ∑ i, (S.x i : K⸨X⸩) * S.y i := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := S.moment
  angular := by
    have h (i : Fin 4) : (S.y i : K⸨X⸩) * D (S.x i) - D (S.y i) * S.x i =
        -((S.x i : K⸨X⸩) * D (S.y i) - D (S.x i) * S.y i) := by ring
    simp_rw [h, Finset.sum_neg_distrib, S.angular, map_neg]
  kinetic := by
    calc
      _ = ∑ i, D (S.x i) * D (S.y i) := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := S.kinetic
  potential := S.potential

end FiniteLaurentNewtonianSystem

end

end SaariVerification
