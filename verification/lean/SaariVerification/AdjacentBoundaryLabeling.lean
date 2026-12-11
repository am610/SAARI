import SaariVerification.FourEdgeLabeling

namespace SaariVerification

private def fourEdgeEndpoints (a : Fin 6) : Finset (Fin 4) :=
  {(fourPairs a).1, (fourPairs a).2}

private theorem four_edge_endpoints_injective : Function.Injective fourEdgeEndpoints := by decide

private theorem fourEdgeOrder_eq_of_endpoints (order : Equiv.Perm (Fin 4)) (i j : Fin 6)
    (h : ({order (fourPairs i).1, order (fourPairs i).2} : Finset (Fin 4)) = fourEdgeEndpoints j) :
    fourEdgeOrder order i = j := by
  apply four_edge_endpoints_injective
  rcases fourPairs_fourEdgeOrder order i with he | he
  · simpa only [fourEdgeEndpoints, he] using h
  · unfold fourEdgeEndpoints
    rw [he, Finset.pair_comm]
    exact h

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 4096 in
private theorem adjacent_four_edges_order_data :
    ∀ a b : Fin 6, a ≠ b →
    ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) →
    ∃ g : Fin 4 → Fin 4, Function.Injective g ∧
      ({g 0, g 1} : Finset (Fin 4)) = fourEdgeEndpoints a ∧
      ({g 0, g 2} : Finset (Fin 4)) = fourEdgeEndpoints b := by decide

/-- A pair of distinct adjacent edges can be labeled as edges 01 and 02. -/
theorem adjacent_four_edges_reindexed (a b : Fin 6) (hab : a ≠ b)
    (hAdjacent : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) :
    ∃ order : Equiv.Perm (Fin 4), fourEdgeOrder order 0 = a ∧ fourEdgeOrder order 1 = b := by
  obtain ⟨g, hg, ha, hb⟩ := adjacent_four_edges_order_data a b hab hAdjacent
  let order := Equiv.ofBijective g ((Finite.injective_iff_bijective (f := g)).mp hg)
  exact ⟨order, fourEdgeOrder_eq_of_endpoints order 0 a ha, fourEdgeOrder_eq_of_endpoints order 1 b hb⟩

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 4096 in
private theorem complementary_four_edges_order_data :
    ∀ a b : Fin 6,
    ¬ ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) →
    ∃ g : Fin 4 → Fin 4, Function.Injective g ∧
      ({g 0, g 1} : Finset (Fin 4)) = fourEdgeEndpoints a ∧
      ({g 2, g 3} : Finset (Fin 4)) = fourEdgeEndpoints b := by decide

/-- A pair of complementary edges can be labeled as edges 01 and 23. -/
theorem complementary_four_edges_reindexed (a b : Fin 6)
    (hComplementary : ¬ ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)) :
    ∃ order : Equiv.Perm (Fin 4), fourEdgeOrder order 0 = a ∧ fourEdgeOrder order 5 = b := by
  obtain ⟨g, hg, ha, hb⟩ := complementary_four_edges_order_data a b hComplementary
  let order := Equiv.ofBijective g ((Finite.injective_iff_bijective (f := g)).mp hg)
  exact ⟨order, fourEdgeOrder_eq_of_endpoints order 0 a ha, fourEdgeOrder_eq_of_endpoints order 5 b hb⟩

end SaariVerification
