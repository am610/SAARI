import SaariVerification.FourEdgeLabeling
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

namespace SaariVerification

open scoped BigOperators

private def gramOfEdgeMatrix {F : Type*} [CommRing F] (r : Fin 4 → Fin 4 → F) : F :=
  doubledGram (r 0 1) (r 0 2) (r 0 3) (r 1 2) (r 1 3) (r 2 3)

set_option maxHeartbeats 2500000 in
private theorem gramOfEdgeMatrix_swap {F : Type*} [CommRing F] (r : Fin 4 → Fin 4 → F)
    (hSym : ∀ a b, r a b = r b a) (a b : Fin 4) :
    gramOfEdgeMatrix (fun i j => r (Equiv.swap a b i) (Equiv.swap a b j)) = gramOfEdgeMatrix r := by
  have h10 : r 1 0 = r 0 1 := hSym _ _
  have h20 : r 2 0 = r 0 2 := hSym _ _
  have h30 : r 3 0 = r 0 3 := hSym _ _
  have h21 : r 2 1 = r 1 2 := hSym _ _
  have h31 : r 3 1 = r 1 3 := hSym _ _
  have h32 : r 3 2 = r 2 3 := hSym _ _
  have h₀ (hp : 0 < 4) : (⟨0, hp⟩ : Fin 4) = 0 := rfl
  have h₁ (hp : 1 < 4) : (⟨1, hp⟩ : Fin 4) = 1 := rfl
  have h₂ (hp : 2 < 4) : (⟨2, hp⟩ : Fin 4) = 2 := rfl
  have h₃ (hp : 3 < 4) : (⟨3, hp⟩ : Fin 4) = 3 := rfl
  fin_cases a <;> fin_cases b <;>
    simp (disch := decide) only [gramOfEdgeMatrix, doubledGram, Equiv.swap_apply_def,
      if_pos, if_neg, h₀, h₁, h₂, h₃, h10, h20, h30, h21, h31, h32] <;> ring

private theorem gramOfEdgeMatrix_reindex {F : Type*} [CommRing F] (r : Fin 4 → Fin 4 → F)
    (hSym : ∀ a b, r a b = r b a) (p : Equiv.Perm (Fin 4)) :
    gramOfEdgeMatrix (fun i j => r (p i) (p j)) = gramOfEdgeMatrix r := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p a b _ ih =>
    exact (gramOfEdgeMatrix_swap (fun i j => r (p i) (p j)) (fun i j => hSym (p i) (p j)) a b).trans ih

private def matchingEdge (a b : Fin 4) (e : Fin 6) : Prop :=
  fourPairs e = (a, b) ∨ fourPairs e = (b, a)

private instance (a b : Fin 4) (e : Fin 6) : Decidable (matchingEdge a b e) :=
  inferInstanceAs (Decidable (fourPairs e = (a, b) ∨ fourPairs e = (b, a)))

private def reindexedSupport (S : Finset (Fin 6)) (p : Equiv.Perm (Fin 4)) : Finset (Fin 6) :=
  Finset.univ.filter fun e => ∃ d ∈ S, matchingEdge (p (fourPairs e).1) (p (fourPairs e).2) d

private def isStar (S : Finset (Fin 6)) : Prop :=
  ∃ a : Fin 4, ∀ e ∈ S, (fourPairs e).1 = a ∨ (fourPairs e).2 = a

private instance (S : Finset (Fin 6)) : Decidable (isStar S) :=
  inferInstanceAs (Decidable (∃ a : Fin 4, ∀ e ∈ S, (fourPairs e).1 = a ∨ (fourPairs e).2 = a))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem threeEdgeSupport (S : Finset (Fin 6)) (hThree : S.card = 3) :
    isStar S ∨ ∃ p : Equiv.Perm (Fin 4),
      reindexedSupport S p = {0, 1, 3} ∨ reindexedSupport S p = {1, 2, 4} := by
  have h : ∀ S : Finset (Fin 6), S.card = 3 → isStar S ∨ ∃ p : Equiv.Perm (Fin 4),
      reindexedSupport S p = {0, 1, 3} ∨ reindexedSupport S p = {1, 2, 4} := by decide
  exact h S hThree

set_option maxHeartbeats 3400000 in
/-- Three nonzero edges of a planar leading squared-distance system
with zero inertia sum form a star. -/
theorem three_edge_support_isStar {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (r : Fin 4 → Fin 4 → F) (hSym : ∀ a b, r a b = r b a)
    (hGram : doubledGram (r 0 1) (r 0 2) (r 0 3) (r 1 2) (r 1 3) (r 2 3) = 0)
    (hInertia : (∑ e : Fin 6, r (fourPairs e).1 (fourPairs e).2) = 0) :
    let S := Finset.univ.filter (fun e : Fin 6 => r (fourPairs e).1 (fourPairs e).2 ≠ 0)
    S.card = 3 → ∃ a : Fin 4, ∀ e ∈ S, (fourPairs e).1 = a ∨ (fourPairs e).2 = a := by
  intro S hThree
  rcases threeEdgeSupport S hThree with h | ⟨p, h⟩
  · exact h
  have hMem (e : Fin 6) : e ∈ reindexedSupport S p ↔ r (p (fourPairs e).1) (p (fourPairs e).2) ≠ 0 := by
    have hEq (d : Fin 6) (hd : matchingEdge (p (fourPairs e).1) (p (fourPairs e).2) d) :
        r (fourPairs d).1 (fourPairs d).2 = r (p (fourPairs e).1) (p (fourPairs e).2) := by
      rcases (show _ ∨ _ from hd) with h | h
      · rw [h]
      · rw [h, hSym]
    simp only [reindexedSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hdS, hd⟩
      rw [← hEq d hd]
      exact (Finset.mem_filter.mp hdS).2
    · intro he
      let d := fourEdgeOrder p e
      have hd : matchingEdge (p (fourPairs e).1) (p (fourPairs e).2) d := fourPairs_fourEdgeOrder p e
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, (hEq d hd).symm ▸ he⟩, hd⟩
  let v (e : Fin 6) := r (p (fourPairs e).1) (p (fourPairs e).2)
  have hG₀ : doubledGram (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = 0 :=
    (gramOfEdgeMatrix_reindex r hSym p).trans hGram
  have hS₀ : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 := by
    have he (e : Fin 6) : v e = r (fourPairs (fourEdgeOrder p e)).1 (fourPairs (fourEdgeOrder p e)).2 := by
      dsimp only [v]
      rcases fourPairs_fourEdgeOrder p e with h | h
      · rw [h]
      · rw [h, hSym]
    have hSum : (∑ e, v e) = 0 := by
      simp_rw [he]
      exact (Equiv.sum_comp (fourEdgeOrder p) (fun e => r (fourPairs e).1 (fourPairs e).2)).trans hInertia
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero, add_assoc] using hSum
  have hZero (e : Fin 6) (he : e ∉ reindexedSupport S p) : v e = 0 :=
    not_ne_iff.mp (fun h => he ((hMem e).mpr h))
  rcases h with h | h
  · have h₂ := hZero 2 (h.symm ▸ (by decide : (2 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6))))
    have h₄ := hZero 4 (h.symm ▸ (by decide : (4 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6))))
    have h₅ := hZero 5 (h.symm ▸ (by decide : (5 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6))))
    have hn (e : Fin 6) (he : e ∈ ({0, 1, 3} : Finset (Fin 6))) : v e ≠ 0 := (hMem e).mp (h.symm ▸ he)
    have hP : -2 * v 0 * v 1 * v 3 = 0 := by
      rw [h₂, h₄, h₅] at hG₀
      unfold doubledGram at hG₀
      linear_combination hG₀
    exact ((mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn 0 (by decide)))
      (hn 1 (by decide))) (hn 3 (by decide))) hP).elim
  · have h₀ := hZero 0 (h.symm ▸ (by decide : (0 : Fin 6) ∉ ({1, 2, 4} : Finset (Fin 6))))
    have h₃ := hZero 3 (h.symm ▸ (by decide : (3 : Fin 6) ∉ ({1, 2, 4} : Finset (Fin 6))))
    have h₅ := hZero 5 (h.symm ▸ (by decide : (5 : Fin 6) ∉ ({1, 2, 4} : Finset (Fin 6))))
    have hn (e : Fin 6) (he : e ∈ ({1, 2, 4} : Finset (Fin 6))) : v e ≠ 0 := (hMem e).mp (h.symm ▸ he)
    have hP : 2 * v 1 * v 4 * (v 2 - v 1 - v 4) = 0 := by
      rw [h₀, h₃, h₅] at hG₀
      unfold doubledGram at hG₀
      linear_combination hG₀
    have hP' := (mul_eq_zero.mp hP).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (hn 1 (by decide))) (hn 4 (by decide)))
    have hz : 2 * v 2 = 0 := by
      rw [h₀, h₃, h₅] at hS₀
      linear_combination hS₀ + hP'
    exact ((mul_ne_zero (by norm_num) (hn 2 (by decide))) hz).elim

end SaariVerification
