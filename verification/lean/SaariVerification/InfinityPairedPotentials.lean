import SaariVerification.InfinityRegularTime
import SaariVerification.InfinityTwoPoleShapes
import SaariVerification.InfinityStarGram
import SaariVerification.AdjacentBoundaryLabeling
import SaariVerification.FiniteTransverseBoundaryPatterns

namespace SaariVerification

open scoped BigOperators LaurentSeries

private theorem card_le_three_of_complementary_disjoint (E : Finset (Fin 6))
    (h : ∀ e ∈ E, e.rev ∉ E) : E.card ≤ 3 := by
  have he : ∀ S : Finset (Fin 6), (∀ e ∈ S, e.rev ∉ S) → S.card ≤ 3 := by decide
  exact he E h

private theorem complement_of_disjoint_edges (a b : Fin 6)
    (h : ¬ ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)) :
    b = a.rev := by
  revert a b
  decide

namespace LaurentCircularNewtonianSystem

variable {K : Type*} [Field K] {D : K⸨X⸩ → K⸨X⸩} {I J U : K}

/-- The reciprocal of a signed length indexed by an unordered edge. -/
def reciprocal (S : LaurentCircularNewtonianSystem K D I J U) (e : Fin 6) : K⸨X⸩ :=
  S.w (fourPairs e).1 (fourPairs e).2

theorem reciprocal_eq_inv_edge (S : LaurentCircularNewtonianSystem K D I J U) (e : Fin 6) :
    S.reciprocal e = (S.edge e)⁻¹ := by
  rw [edge, inv_inv]
  rfl

theorem edge_nonzero (S : LaurentCircularNewtonianSystem K D I J U) (e : Fin 6) :
    S.edge e ≠ 0 := by
  have h : ∀ a : Fin 6, (fourPairs a).1 ≠ (fourPairs a).2 := by decide
  exact inv_ne_zero (S.reciprocal_nonzero _ _ (h e))

/-- At a pole the reciprocal has zero residue. Its complementary
reciprocal therefore has the full value of the pair's partial potential. -/
theorem complementary_reciprocal_coefficient_of_pole
    (S : LaurentCircularNewtonianSystem K D I J U) (e : Fin 6) (C : K)
    (hPair : S.reciprocal e + S.reciprocal e.rev = HahnSeries.C C)
    (hPole : (S.edge e).order < 0) :
    (S.reciprocal e.rev).coeff 0 = C := by
  have hLead := LaurentTermAt.of_series (S.edge e)
  have hNZ := HahnSeries.leadingCoeff_ne_iff.mpr (S.edge_nonzero e)
  have hInv := hLead.inv hNZ
  have hZero : (S.reciprocal e).coeff 0 = 0 := by
    rw [S.reciprocal_eq_inv_edge]
    exact (hInv.earlier (neg_pos.mpr hPole)).coeff
  have he := congrArg (fun x : K⸨X⸩ => x.coeff 0) hPair
  simpa only [HahnSeries.coeff_add, hZero, zero_add, HahnSeries.C_apply, HahnSeries.coeff_single_same] using he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2800000 in
/-- A nonzero constant complementary potential permits at most one pole
from each complementary pair. -/
theorem pole_count_le_three
    (S : LaurentCircularNewtonianSystem K D I J U) (C : Fin 6 → K) (hC : ∀ e, C e ≠ 0)
    (hPair : ∀ e, S.reciprocal e + S.reciprocal e.rev = HahnSeries.C (C e)) :
    (Finset.univ.filter (fun e : Fin 6 => (S.edge e).order < 0)).card ≤ 3 := by
  apply card_le_three_of_complementary_disjoint
  intro e he he'
  have h := S.complementary_reciprocal_coefficient_of_pole e (C e) (hPair e) (Finset.mem_filter.mp he).2
  have hLead := LaurentTermAt.of_series (S.edge e.rev)
  have hn := HahnSeries.leadingCoeff_ne_iff.mpr (S.edge_nonzero e.rev)
  have hZero : (S.reciprocal e.rev).coeff 0 = 0 := by
    rw [S.reciprocal_eq_inv_edge]
    exact ((hLead.inv hn).earlier (neg_pos.mpr (Finset.mem_filter.mp he').2)).coeff
  exact hC e (h.symm.trans hZero)

/-- The coefficients at the maximal pole satisfy the centered,
zero-inertia circular shape equations. -/
theorem leading_shape_equations
    (S : LaurentCircularNewtonianSystem K D I J U)
    (p : ℤ) (hp : p < 0) (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ a, LaurentTermAt (S.x a) p (x a))
    (hY : ∀ a, LaurentTermAt (S.y a) p (y a))
    (hR : ∀ e, LaurentTermAt (S.edge e) p (r e)) :
    (∑ a, x a) = 0 ∧ (∑ a, y a) = 0 ∧ (∑ a, x a * y a) = 0 ∧
      ∀ e, let a := (fourPairs e).1; let b := (fourPairs e).2
        (x a - x b) * (y a - y b) = r e ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := LaurentTermAt.finset_sum Finset.univ (fun a _ => hX a)
    rw [S.centered_x] at h
    exact h.coeff.symm.trans (by simp)
  · have h := LaurentTermAt.finset_sum Finset.univ (fun a _ => hY a)
    rw [S.centered_y] at h
    exact h.coeff.symm.trans (by simp)
  · have h := LaurentTermAt.finset_sum Finset.univ (fun a _ => (hX a).mul (hY a))
    rw [S.moment] at h
    exact h.coeff.symm.trans (HahnSeries.coeff_single_of_ne (by omega))
  · intro e a b
    have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
    have h := ((hX a).sub (hX b)).mul ((hY a).sub (hY b))
    rw [S.square a b (hDistinct e), ← two_mul] at h
    exact h.coeff.symm.trans (hR e).sq.coeff

private theorem at_least_two_leading_poles (r : Fin 6 → K)
    (hSum : ∑ e, r e ^ 2 = 0) (hAny : ∃ e, r e ≠ 0) :
    by
      classical
      exact 2 ≤ (Finset.univ.filter (fun e : Fin 6 => r e ≠ 0)).card := by
  classical
  let E := Finset.univ.filter (fun e : Fin 6 => r e ≠ 0)
  by_contra! h
  change E.card < 2 at h
  obtain ⟨a, ha⟩ := hAny
  have hm : a ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have he : E = {a} := Finset.Subset.antisymm
    (fun e he => Finset.mem_singleton.mpr (by
      by_contra hne
      have hCard : 1 < E.card := Finset.one_lt_card.mpr ⟨e, he, a, hm, hne⟩
      omega))
    (Finset.singleton_subset_iff.mpr hm)
  have hz (e : Fin 6) (hne : e ≠ a) : r e ^ 2 = 0 := by
    have he' : r e = 0 := by
      by_contra hn
      have hm : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hn⟩
      rw [he] at hm
      exact hne (Finset.mem_singleton.mp hm)
    simp [he']
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun e _ hne => hz e hne)] at hSum
  exact pow_ne_zero 2 ha hSum

set_option maxHeartbeats 6000000 in
/-- With bounded reciprocals and constant nonzero complementary
potentials, the edges with poles form a star. -/
theorem paired_potentials_polar_star
    {k : Type*} [Field k] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ a, LaurentTermAt (S.x a) p (x a)) (hY : ∀ a, LaurentTermAt (S.y a) p (y a))
    (hR : ∀ e, LaurentTermAt (S.edge e) p (r e)) (hAny : ∃ e, r e ≠ 0)
    (hW : ∀ a b, LaurentTermAt (S.w a b) 0 ((S.w a b).coeff 0))
    (C : Fin 6 → K) (hC : ∀ e, C e ≠ 0)
    (hPair : ∀ e, S.reciprocal e + S.reciprocal e.rev = HahnSeries.C (C e)) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e, ((S.relabel σ).edge e).order < 0 ↔ e.val < 3) ∧
      ∀ e, e.val < 2 → r (fourEdgeOrder σ e) ≠ 0 := by
  classical
  let E := Finset.univ.filter (fun e : Fin 6 => r e ≠ 0)
  let P := Finset.univ.filter (fun e : Fin 6 => (S.edge e).order < 0)
  have hP : P.card ≤ 3 := S.pole_count_le_three C hC hPair
  obtain ⟨hCX, hCY, hI, hSq⟩ := S.leading_shape_equations p hp x y r hX hY hR
  have hSum : (∑ e, r e ^ 2) = 0 := by
    simp only [← hSq]
    rw [four_circular_pair_sum, hCX, hCY, hI]
    ring
  have hIncl : E ⊆ P := by
    intro e he
    have hn := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hR e).order_eq hn).trans_lt hp⟩
  have hMin : 2 ≤ E.card := at_least_two_leading_poles r hSum hAny
  have hMax := (Finset.card_le_card hIncl).trans hP
  have hRev (e : Fin 6) (he : (S.edge e).order < 0) : ¬ (S.edge e.rev).order < 0 := by
    intro hr
    have h := S.complementary_reciprocal_coefficient_of_pole e (C e) (hPair e) he
    rw [S.reciprocal_eq_inv_edge] at h
    have hh := ((LaurentTermAt.of_series (S.edge e.rev)).inv
      (HahnSeries.leadingCoeff_ne_iff.mpr (S.edge_nonzero e.rev))).earlier (neg_pos.mpr hr)
    exact hC e (h.symm.trans hh.coeff)
  rcases (show E.card = 2 ∨ E.card = 3 by omega) with hTwo | hThree
  · obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.mp hTwo
    have hA : a ∈ E := hE.symm ▸ Finset.mem_insert_self _ _
    have hB : b ∈ E := hE.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
        (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2 := by
      by_contra hn
      have he := complement_of_disjoint_edges a b hn
      exact hRev a (Finset.mem_filter.mp (hIncl hA)).2 (he ▸ (Finset.mem_filter.mp (hIncl hB)).2)
    obtain ⟨σ, h0, h1⟩ := adjacent_four_edges_reindexed a b hab hAdj
    let T := S.relabel σ
    let X := x ∘ σ
    let Y := y ∘ σ
    let R := r ∘ fourEdgeOrder σ
    have hTX (i : Fin 4) : LaurentTermAt (T.x i) p (X i) := hX (σ i)
    have hTY (i : Fin 4) : LaurentTermAt (T.y i) p (Y i) := hY (σ i)
    have hTR (e : Fin 6) : LaurentTermAt (T.edge e) p (R e) := by
      rw [S.edge_relabel]
      exact hR _
    obtain ⟨hCX', hCY', hI', hSq'⟩ := T.leading_shape_equations p hp X Y R hTX hTY hTR
    have hNZ (e : Fin 6) : R e ≠ 0 ↔ e = 0 ∨ e = 1 := by
      rw [show R e ≠ 0 ↔ fourEdgeOrder σ e ∈ E by simp [R, E]]
      rw [hE, Finset.mem_insert, Finset.mem_singleton, ← h0, ← h1,
        (fourEdgeOrder σ).injective.eq_iff, (fourEdgeOrder σ).injective.eq_iff]
    have hLead (e : Fin 6) (he : e = 0 ∨ e = 1) : (T.edge e).order = p :=
      (hTR e).order_eq ((hNZ e).mpr he)
    have hZero (e : Fin 6) (he : ¬ (e = 0 ∨ e = 1)) :
        (X (fourPairs e).1 - X (fourPairs e).2) * (Y (fourPairs e).1 - Y (fourPairs e).2) = 0 := by
      rw [hSq', not_ne_iff.mp (fun hn => he ((hNZ e).mp hn)), zero_pow (by decide : 2 ≠ 0)]
    have hW0 (e : Fin 6) (he : e = 0 ∨ e = 1) : (T.reciprocal e).coeff 0 = 0 := by
      rw [T.reciprocal_eq_inv_edge]
      exact (((hTR e).inv ((hNZ e).mpr he)).earlier (neg_pos.mpr hp)).coeff
    have hW' (i l : Fin 4) : LaurentTermAt (T.w i l) 0 ((T.w i l).coeff 0) := hW (σ i) (σ l)
    have hL : (X 0 - X 1) * (Y 0 - Y 1) ≠ 0 :=
      (hSq' 0).trans_ne (pow_ne_zero 2 ((hNZ 0).mpr (Or.inl rfl)))
    have hThird : (T.edge 2).order < 0 := by
      rcases infinity_adjacent_two_poles_leading_shape X Y hCX' hCY' hI' hL
        (hZero 2 (by decide)) (hZero 3 (by decide)) (hZero 4 (by decide)) (hZero 5 (by decide)) with
        ⟨v, w, hv, hw, hx, hy⟩ | ⟨v, w, hv, hw, hy, hx⟩
      · exact T.third_pole_of_adjacent_leading_columns c p j hp hc hc₀ v w hv hw
          (hx ▸ hTX) (hy ▸ hTY) hW' (hW0 0 (Or.inl rfl)) (hW0 1 (Or.inr rfl))
      · exact T.exchange.third_pole_of_adjacent_leading_columns c p j hp hc hc₀ v w hv hw
          (hy ▸ hTY) (hx ▸ hTX) hW' (hW0 0 (Or.inl rfl)) (hW0 1 (Or.inr rfl))
    have hCard : (Finset.univ.filter (fun e : Fin 6 => (T.edge e).order < 0)).card ≤ 3 := by
      have heq : (Finset.univ.filter (fun e : Fin 6 => (T.edge e).order < 0)).map
          (fourEdgeOrder σ).toEmbedding = P := by
        ext e
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, P, T,
          S.edge_relabel]
        exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha,
          fun he => ⟨(fourEdgeOrder σ).symm e, by simpa, (fourEdgeOrder σ).apply_symm_apply e⟩⟩
      rw [← heq, Finset.card_map] at hP
      exact hP
    let A : Finset (Fin 6) := {0, 1, 2}
    have hSub : A ⊆ Finset.univ.filter (fun e : Fin 6 => (T.edge e).order < 0) := by
      intro e he
      have he' : e = 0 ∨ e = 1 ∨ e = 2 := by simpa [A] using he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases he' with rfl | rfl | rfl
      · exact (hLead 0 (Or.inl rfl)).trans_lt hp
      · exact (hLead 1 (Or.inr rfl)).trans_lt hp
      · exact hThird
    have hEq := Finset.eq_of_subset_of_card_le hSub (hCard.trans (show 3 ≤ A.card by decide))
    refine ⟨σ, fun e => ?_, fun e he => (hNZ e).mpr ?_⟩
    swap
    · have hel : ∀ e : Fin 6, e.val < 2 → e = 0 ∨ e = 1 := by decide
      exact hel e he
    rw [show ((S.relabel σ).edge e).order < 0 ↔
      e ∈ Finset.univ.filter (fun e : Fin 6 => (T.edge e).order < 0) by simp [T]]
    rw [← hEq]
    fin_cases e <;> decide
  · have hEq : E = P := Finset.eq_of_subset_of_card_le hIncl (hThree ▸ hP)
    let M (a b : Fin 4) := (x a - x b) * (y a - y b)
    have hMEdge (e : Fin 6) : M (fourPairs e).1 (fourPairs e).2 = r e ^ 2 := hSq e
    have hMSym (a b : Fin 4) : M a b = M b a := by unfold M; ring
    have hMGram : doubledGram (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) = 0 := by
      unfold doubledGram M
      ring
    have hMSum : (∑ e : Fin 6, M (fourPairs e).1 (fourPairs e).2) = 0 := by
      simpa only [hMEdge] using hSum
    have hE : Finset.univ.filter (fun e : Fin 6 => M (fourPairs e).1 (fourPairs e).2 ≠ 0) = E := by
      ext e
      simp only [E, Finset.mem_filter, hMEdge, pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)]
    obtain ⟨center, hCenter⟩ := three_edge_support_isStar M hMSym hMGram hMSum (hE.symm ▸ hThree)
    let σ := Equiv.swap 0 center
    have hσ : σ 0 = center := Equiv.swap_apply_left _ _
    let A : Finset (Fin 6) := Finset.univ.filter (fun e : Fin 6 =>
      (fourPairs e).1 = center ∨ (fourPairs e).2 = center)
    have hSub : E ⊆ A := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCenter e (hE.symm ▸ he)⟩
    have hCard : A.card = 3 := by
      have h : ∀ a : Fin 4, (Finset.univ.filter (fun e : Fin 6 =>
          (fourPairs e).1 = a ∨ (fourPairs e).2 = a)).card = 3 := by decide
      exact h center
    have hEA : E = A := Finset.eq_of_subset_of_card_le hSub (hCard.trans_le hThree.ge)
    have hStar (e : Fin 6) : fourEdgeOrder σ e ∈ A ↔ e.val < 3 := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ← hσ]
      have he : (fourPairs e).1 = 0 ∨ (fourPairs e).2 = 0 ↔ e.val < 3 := by
        fin_cases e <;> decide
      rcases fourPairs_fourEdgeOrder σ e with hf | hf
      · simpa only [hf, Equiv.apply_eq_iff_eq] using he
      · simpa only [hf, or_comm, Equiv.apply_eq_iff_eq] using he
    refine ⟨σ, fun e => ?_, fun e he => ?_⟩
    · rw [S.edge_relabel]
      rw [show (S.edge (fourEdgeOrder σ e)).order < 0 ↔ fourEdgeOrder σ e ∈ P by simp [P]]
      rw [← hEq, hEA]
      exact hStar e
    · have he' : fourEdgeOrder σ e ∈ E := hEA.symm ▸ (hStar e).mpr (by omega)
      exact (Finset.mem_filter.mp he').2


end LaurentCircularNewtonianSystem

end SaariVerification
