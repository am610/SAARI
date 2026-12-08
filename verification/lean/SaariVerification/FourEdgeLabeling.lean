import SaariVerification.DistanceField
import Mathlib.Data.Fintype.EquivFin

namespace SaariVerification

private def unorderedFourEdge (a : Fin 6) : Finset (Fin 4) :=
  {(fourPairs a).1, (fourPairs a).2}

private theorem unorderedFourEdge_injective : Function.Injective unorderedFourEdge := by decide

private theorem exists_fourPairs_reindexed (p : Equiv.Perm (Fin 4)) (a : Fin 6) :
    ∃ b : Fin 6, fourPairs b = (p (fourPairs a).1, p (fourPairs a).2) ∨
      fourPairs b = (p (fourPairs a).2, p (fourPairs a).1) := by
  have hDistinct : ∀ a : Fin 6, (fourPairs a).1 ≠ (fourPairs a).2 := by decide
  exact (NewtonianTrajectory.fourPairs_exhaustive _ _).resolve_left (p.injective.ne (hDistinct a))

private noncomputable def permutedFourEdge (p : Equiv.Perm (Fin 4)) (a : Fin 6) : Fin 6 :=
  Classical.choose (exists_fourPairs_reindexed p a)

private theorem permutedFourEdge_endpoints (p : Equiv.Perm (Fin 4)) (a : Fin 6) :
    unorderedFourEdge (permutedFourEdge p a) = (unorderedFourEdge a).map p.toEmbedding := by
  have he := Classical.choose_spec (exists_fourPairs_reindexed p a)
  dsimp only [unorderedFourEdge, permutedFourEdge]
  rcases he with he | he
  · rw [he, Finset.map_insert, Finset.map_singleton]
    rfl
  · rw [he, Finset.map_insert, Finset.map_singleton]
    exact Finset.pair_comm _ _

/-- A permutation of the four body labels induces a permutation of the
    six unordered signed edges. -/
noncomputable def fourEdgeOrder (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) := by
  refine Equiv.ofBijective (permutedFourEdge p)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩)
  intro a b he
  apply unorderedFourEdge_injective
  apply Finset.map_injective p.toEmbedding
  rw [← permutedFourEdge_endpoints, ← permutedFourEdge_endpoints, he]

theorem fourPairs_fourEdgeOrder (p : Equiv.Perm (Fin 4)) (a : Fin 6) :
    fourPairs (fourEdgeOrder p a) = (p (fourPairs a).1, p (fourPairs a).2) ∨
      fourPairs (fourEdgeOrder p a) = (p (fourPairs a).2, p (fourPairs a).1) :=
  Classical.choose_spec (exists_fourPairs_reindexed p a)

@[simp]
theorem fourEdgeOrder_refl_apply (a : Fin 6) : fourEdgeOrder (Equiv.refl (Fin 4)) a = a := by
  apply unorderedFourEdge_injective
  change unorderedFourEdge (permutedFourEdge (Equiv.refl (Fin 4)) a) = unorderedFourEdge a
  rw [permutedFourEdge_endpoints]
  exact Finset.map_refl

private theorem unorderedFourEdge_rev (e : Fin 6) :
    unorderedFourEdge e.rev = Finset.univ \ unorderedFourEdge e := by
  fin_cases e <;> decide

/-- Relabeling the bodies commutes with taking the complementary edge. -/
theorem fourEdgeOrder_rev (p : Equiv.Perm (Fin 4)) (e : Fin 6) :
    fourEdgeOrder p e.rev = (fourEdgeOrder p e).rev := by
  apply unorderedFourEdge_injective
  change unorderedFourEdge (permutedFourEdge p e.rev) = unorderedFourEdge (permutedFourEdge p e).rev
  rw [unorderedFourEdge_rev (permutedFourEdge p e), permutedFourEdge_endpoints,
    permutedFourEdge_endpoints, unorderedFourEdge_rev]
  ext i
  simp only [Finset.mem_map_equiv, Finset.mem_sdiff, Finset.mem_univ, true_and]


namespace NewtonianTrajectory

/-- The induced edge order preserves the signed length, including when the
    stored order of the endpoints reverses. -/
theorem signedLength_fourEdgeOrder {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (p : Equiv.Perm (Fin 4)) (a : Fin 6) :
    q.signedLength (fourEdgeOrder p a) = algebraMap _ q.SignedDistanceField
      (q.signedCoordinate (p (fourPairs a).1, p (fourPairs a).2)) := by
  unfold signedLength signedEdge
  rcases fourPairs_fourEdgeOrder p a with he | he
  · rw [he]
  · rw [he, q.signedCoordinate_comm]

end NewtonianTrajectory
end SaariVerification
