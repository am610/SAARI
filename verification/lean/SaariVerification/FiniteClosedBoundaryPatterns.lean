import SaariVerification.FiniteBoundaryGraph
import SaariVerification.FiniteTransverseBoundaryPatterns

namespace SaariVerification

open scoped BigOperators

namespace EdgeMask

/-- At nonzero inertia, the three additional closed-point patterns
have a true triple, a shared true pair among four zeros, or five zeros. -/
def finiteClosedPatterns : List (EdgeMask × EdgeMask) :=
  finiteDivisorPatterns ++ twoBlockFinitePatterns.take 3

end EdgeMask

private theorem alternating_cycle_zero_inertia {K : Type*} [Field K] [DecidableEq K]
    (x y : Fin 4 → K)
    (hx : EdgeMask.ofCoordinates (x 0) (x 1) (x 2) (x 3) = ⟨true, false, false, false, false, true⟩)
    (hy : EdgeMask.ofCoordinates (y 0) (y 1) (y 2) (y 3) = ⟨false, true, false, false, true, false⟩) :
    (∑ e : Fin 6, (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2)) = 0 := by
  have hx01 : x 0 = x 1 := of_decide_eq_true (congrArg EdgeMask.e12 hx)
  have hx23 : x 2 = x 3 := of_decide_eq_true (congrArg EdgeMask.e34 hx)
  have hy02 : y 0 = y 2 := of_decide_eq_true (congrArg EdgeMask.e13 hy)
  have hy13 : y 1 = y 3 := of_decide_eq_true (congrArg EdgeMask.e24 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fourPairs, add_zero]
  change (x 0 - x 1) * (y 0 - y 1) + ((x 0 - x 2) * (y 0 - y 2) +
      ((x 0 - x 3) * (y 0 - y 3) + ((x 1 - x 2) * (y 1 - y 2) +
        ((x 1 - x 3) * (y 1 - y 3) + (x 2 - x 3) * (y 2 - y 3))))) = 0
  simp only [← hx01, ← hx23, ← hy02, ← hy13]
  ring

set_option maxHeartbeats 4700000 in
/-- Three zero lengths at a finite point of nonzero inertia give one of
seven equality patterns up to relabeling and exchange of columns. -/
theorem finite_closed_circular_residue_patterns
    {K : Type*} [Field K] [DecidableEq K] (x y : Fin 4 → K) (r : Fin 6 → K)
    (hSq : ∀ e, r e ^ 2 =
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2))
    (hI : (∑ e, r e ^ 2) ≠ 0)
    (hThree : 3 ≤ (Finset.univ.filter (fun e => r e = 0)).card) :
    let g := EdgeMask.ofCoordinates (x 0) (x 1) (x 2) (x 3)
    let h := EdgeMask.ofCoordinates (y 0) (y 1) (y 2) (y 3)
    ∃ p : Equiv.Perm (Fin 4),
      (g.relabel p, h.relabel p) ∈ EdgeMask.finiteClosedPatterns ∨
      (h.relabel p, g.relabel p) ∈ EdgeMask.finiteClosedPatterns := by
  intro g h
  have hAny : ∃ e, r e ≠ 0 := by
    by_contra! hz
    apply hI
    simp [hz]
  obtain ⟨e, he⟩ := hAny
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp (hSq e ▸ pow_ne_zero 2 he)
  have hBlocks (f : Fin 4 → K) (hf : f (fourPairs e).1 - f (fourPairs e).2 ≠ 0) :
      2 ≤ (EdgeMask.ofCoordinates (f 0) (f 1) (f 2) (f 3)).blocks := by
    let s : Finset K := {f 3, f 2, f 1, f 0}
    have hMem (i : Fin 4) : f i ∈ s := by fin_cases i <;> simp [s]
    rw [EdgeMask.blocks_ofCoordinates_eq_card]
    exact Finset.one_lt_card.mpr ⟨_, hMem _, _, hMem _, sub_ne_zero.mp hf⟩
  have hg : g.isPartition = true := EdgeMask.ofCoordinates_isPartition ..
  have hh : h.isPartition = true := EdgeMask.ofCoordinates_isPartition ..
  have hbg : 2 ≤ g.blocks := hBlocks x hx
  have hbh : 2 ≤ h.blocks := hBlocks y hy
  have hCount : 3 ≤ (g.zip (· || ·) h).edgeCount := by
    rwa [circular_residue_zero_edge_count x y r hSq]
  by_cases hSum : 5 ≤ g.blocks + h.blocks
  · obtain ⟨p, hp | hp⟩ := EdgeMask.finiteDivisorGraph_relabel g h hg hh hbg hbh hSum hCount
    · exact ⟨p, Or.inl (List.mem_append_left _ hp)⟩
    · exact ⟨p, Or.inr (List.mem_append_left _ hp)⟩
  · obtain ⟨p, hp⟩ := EdgeMask.two_block_finite_graph_relabel g h hg hh (by omega) (by omega) hCount
    have hM (a b : Fin 4 → K) :
        (∑ e : Fin 6, (a (p (fourPairs e).1) - a (p (fourPairs e).2)) *
            (b (p (fourPairs e).1) - b (p (fourPairs e).2))) =
          ∑ e : Fin 6, (a (fourPairs e).1 - a (fourPairs e).2) *
            (b (fourPairs e).1 - b (fourPairs e).2) := by
      rw [show (∑ e : Fin 6, (a (p (fourPairs e).1) - a (p (fourPairs e).2)) *
            (b (p (fourPairs e).1) - b (p (fourPairs e).2))) =
        4 * (∑ i, (a ∘ p) i * (b ∘ p) i) - (∑ i, (a ∘ p) i) * (∑ i, (b ∘ p) i)
          from four_circular_pair_sum (a ∘ p) (b ∘ p)]
      rw [four_circular_pair_sum]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp p a, Equiv.sum_comp p b]
      exact congrArg (fun u : K => 4 * u - (∑ i, a i) * (∑ i, b i))
        (Equiv.sum_comp p (fun i => a i * b i))
    have hTake {a b : Fin 4 → K}
        (ha : (∑ e : Fin 6, (a (fourPairs e).1 - a (fourPairs e).2) *
          (b (fourPairs e).1 - b (fourPairs e).2)) ≠ 0)
        (hp : ((EdgeMask.ofCoordinates (a 0) (a 1) (a 2) (a 3)).relabel p,
          (EdgeMask.ofCoordinates (b 0) (b 1) (b 2) (b 3)).relabel p) ∈
          EdgeMask.twoBlockFinitePatterns) :
        ((EdgeMask.ofCoordinates (a 0) (a 1) (a 2) (a 3)).relabel p,
          (EdgeMask.ofCoordinates (b 0) (b 1) (b 2) (b 3)).relabel p) ∈
          EdgeMask.twoBlockFinitePatterns.take 3 := by
      simp only [EdgeMask.twoBlockFinitePatterns, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with he | he | he | he
      · rw [he]; simp [EdgeMask.twoBlockFinitePatterns]
      · rw [he]; simp [EdgeMask.twoBlockFinitePatterns]
      · rw [he]; simp [EdgeMask.twoBlockFinitePatterns]
      · exfalso
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [EdgeMask.relabel_ofCoordinates] at h1 h2
        exact ha ((hM a b).symm.trans (alternating_cycle_zero_inertia (a ∘ p) (b ∘ p) h1 h2))
    have hn : (∑ e : Fin 6, (x (fourPairs e).1 - x (fourPairs e).2) *
        (y (fourPairs e).1 - y (fourPairs e).2)) ≠ 0 := by simpa only [hSq] using hI
    rcases hp with hp | hp
    · exact ⟨p, Or.inl (List.mem_append_right _ (hTake hn hp))⟩
    · have hn' : (∑ e : Fin 6, (y (fourPairs e).1 - y (fourPairs e).2) *
          (x (fourPairs e).1 - x (fourPairs e).2)) ≠ 0 := by simpa only [mul_comm] using hn
      exact ⟨p, Or.inr (List.mem_append_right _ (hTake hn' hp))⟩

end SaariVerification
