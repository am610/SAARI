import Saari.EqualMassDimOne.InfinityBase

/-!
# Equal-Mass (`no_dim_two`): the finite collision-graph census (`0 sorry`)

`saari_equal_mass.tex` Section 4.11 (`sec:d2-tangent-finite-graphs`). At a finite tangential divisor, partition the
four bodies by equality of each limiting circular coordinate (`P = q⁺`, `M = q⁻`), with `b₊`, `b₋`
blocks. A distance vanishes on edge `{i,j}` iff `P i = P j` or `M i = M j`; it is a true
coincidence iff both hold. A curve as distance image needs `b₊ + b₋ ≥ 5`; both columns are nonzero
(nonzero inertia), so `b₊, b₋ ≥ 2`. With at least three vanishing lengths only four patterns
remain, up to exchanging the circular axes:

* `A`: a nontrue triangle (`P` has a triple, `M` is injective);
* `B`: a triangle with one true coincidence (`M` pairs two vertices of the `P`-triple);
* `C`: a nontrue triangle with an attached nontrue edge (`M` pairs a triple vertex with the fourth);
* `D`: a path of three nontrue zeros (`P` is two pairs, `M` joins the pairs).

The census is a kernel `decide` over the `64 × 64` edge codes.
-/

namespace Saari.EqualMass
namespace DimTwoGraphs

open Finset

/-- Edge mask of the equality pattern of `P : Fin 4 → α`. -/
def eqMask {α : Type*} [DecidableEq α] (P : Fin 4 → α) (e : Fin 6) : Bool :=
  decide (P (sqDistPair e).1 = P (sqDistPair e).2)

/-- Transitivity of an edge mask (the mask of an equivalence relation). -/
def IsTransMask (m : Fin 6 → Bool) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
    m (edgeOfPair i j) = true → m (edgeOfPair j k) = true → m (edgeOfPair i k) = true

instance (m : Fin 6 → Bool) : Decidable (IsTransMask m) := by
  unfold IsTransMask; infer_instance

/-- Class of `i` for the relation encoded by `m`. -/
def fiberOfMask (m : Fin 6 → Bool) (i : Fin 4) : Finset (Fin 4) :=
  univ.filter fun j => j = i ∨ m (edgeOfPair i j) = true

/-- Number of classes of the relation encoded by `m`. -/
def blocksOfMask (m : Fin 6 → Bool) : ℕ := (univ.image (fiberOfMask m)).card

/-- Block count of a transitive mask from its edge count (`0,1,2,3,6 ↦ 4,3,2,2,1`). -/
def popBlocks (n : ℕ) : ℕ := if n = 0 then 4 else if n = 1 then 3 else if n ≤ 3 then 2 else 1

lemma eqMask_edgeOfPair {α : Type*} [DecidableEq α] (P : Fin 4 → α) {i j : Fin 4}
    (hij : i ≠ j) : eqMask P (edgeOfPair i j) = decide (P i = P j) := by
  have hall : ∀ a b : Fin 4, edgeOfPair a b = sqDistEdgeIdx a b := by decide
  rw [hall]
  unfold eqMask
  rcases sqDistPair_sqDistEdgeIdx hij with h | h <;> rw [h]
  exact decide_eq_decide.mpr eq_comm

lemma isTransMask_eqMask {α : Type*} [DecidableEq α] (P : Fin 4 → α) :
    IsTransMask (eqMask P) := by
  intro i j k hij hjk hik h1 h2
  rw [eqMask_edgeOfPair P hij, decide_eq_true_iff] at h1
  rw [eqMask_edgeOfPair P hjk, decide_eq_true_iff] at h2
  rw [eqMask_edgeOfPair P hik, decide_eq_true_iff]
  exact h1.trans h2

lemma fiberOfMask_eqMask {α : Type*} [DecidableEq α] (P : Fin 4 → α) (i : Fin 4) :
    fiberOfMask (eqMask P) i = univ.filter fun j => P j = P i := by
  ext j
  simp only [fiberOfMask, mem_filter, mem_univ, true_and]
  by_cases hji : j = i
  · subst hji; simp
  · rw [eqMask_edgeOfPair P (Ne.symm hji), decide_eq_true_iff]
    simp [hji, eq_comm]

/-- The number of distinct values of `P` is the block count of its equality mask. -/
theorem card_image_eq_blocks {α : Type*} [DecidableEq α] (P : Fin 4 → α) :
    (univ.image P).card = blocksOfMask (eqMask P) := by
  let F : α → Finset (Fin 4) := fun x => univ.filter fun j => P j = x
  have hinj : Set.InjOn F (univ.image P : Finset α) := by
    intro x hx x' hx' hF
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have hi : i ∈ F (P i) := by simp [F]
    rw [hF] at hi
    simpa [F] using hi
  rw [blocksOfMask, ← card_image_of_injOn hinj, image_image]
  congr 1
  refine image_congr fun i _ => ?_
  simp only [Function.comp_apply, F]
  exact (fiberOfMask_eqMask P i).symm

private lemma blocks_pop_code :
    ∀ c : Fin 64, IsTransMask (maskOfCode c) →
      blocksOfMask (maskOfCode c) = popBlocks (maskCount (maskOfCode c)) := by
  decide

lemma blocks_eq_popBlocks {m : Fin 6 → Bool} (hm : IsTransMask m) :
    blocksOfMask m = popBlocks (maskCount m) := by
  have heq : maskOfCode (codeOfMask m) = m := funext (maskOfCode_codeOfMask m)
  have h := blocks_pop_code (codeOfMask m) (by rwa [heq])
  rwa [heq] at h

/-- The four surviving patterns (Section 4.11), for the masks of `P = q⁺`, `M = q⁻`. -/
def CensusPattern (mP mM : Fin 6 → Bool) : Prop :=
  -- `A`: nontrue triangle
  (maskCount mP = 3 ∧ IsTransMask mP ∧ maskCount mM = 0) ∨
  (maskCount mM = 3 ∧ IsTransMask mM ∧ maskCount mP = 0) ∨
  -- `B`: triangle with one true coincidence
  (maskCount mP = 3 ∧ IsTransMask mP ∧ maskCount mM = 1 ∧ ∀ e, mM e = true → mP e = true) ∨
  (maskCount mM = 3 ∧ IsTransMask mM ∧ maskCount mP = 1 ∧ ∀ e, mP e = true → mM e = true) ∨
  -- `C`: nontrue triangle with an attached nontrue edge
  (maskCount mP = 3 ∧ IsTransMask mP ∧ maskCount mM = 1 ∧ ∀ e, mM e = true → mP e = false) ∨
  (maskCount mM = 3 ∧ IsTransMask mM ∧ maskCount mP = 1 ∧ ∀ e, mP e = true → mM e = false) ∨
  -- `D`: path of three nontrue zeros, outer edges of one circular type
  (maskCount mP = 2 ∧ IsTransMask mP ∧ maskCount mM = 1 ∧ ∀ e, mM e = true → mP e = false) ∨
  (maskCount mM = 2 ∧ IsTransMask mM ∧ maskCount mP = 1 ∧ ∀ e, mP e = true → mM e = false)

instance (mP mM : Fin 6 → Bool) : Decidable (CensusPattern mP mM) := by
  unfold CensusPattern; infer_instance

private lemma census_code :
    ∀ cP cM : Fin 64, IsTransMask (maskOfCode cP) → IsTransMask (maskOfCode cM) →
      2 ≤ popBlocks (maskCount (maskOfCode cP)) → 2 ≤ popBlocks (maskCount (maskOfCode cM)) →
      5 ≤ popBlocks (maskCount (maskOfCode cP)) + popBlocks (maskCount (maskOfCode cM)) →
      3 ≤ maskCount (fun e => maskOfCode cP e || maskOfCode cM e) →
      CensusPattern (maskOfCode cP) (maskOfCode cM) := by
  decide +kernel

/-- **Finite collision-graph census (`saari_equal_mass.tex` Section 4.11, `0 sorry`).**
For limiting circular coordinates `P, M : Fin 4 → α` with at least two distinct values each,
`b₊ + b₋ ≥ 5` distinct values in total, and at least three vanishing edges, the equality masks
form one of the four patterns `A`–`D`. -/
theorem census {α : Type*} [DecidableEq α] (P M : Fin 4 → α)
    (hP : 2 ≤ (univ.image P).card) (hM : 2 ≤ (univ.image M).card)
    (h5 : 5 ≤ (univ.image P).card + (univ.image M).card)
    (h3 : 3 ≤ maskCount (fun e => eqMask P e || eqMask M e)) :
    CensusPattern (eqMask P) (eqMask M) := by
  have hPm : maskOfCode (codeOfMask (eqMask P)) = eqMask P :=
    funext (maskOfCode_codeOfMask _)
  have hMm : maskOfCode (codeOfMask (eqMask M)) = eqMask M :=
    funext (maskOfCode_codeOfMask _)
  have tP := isTransMask_eqMask P
  have tM := isTransMask_eqMask M
  rw [card_image_eq_blocks, blocks_eq_popBlocks tP] at hP h5
  rw [card_image_eq_blocks, blocks_eq_popBlocks tM] at hM h5
  have h := census_code (codeOfMask (eqMask P)) (codeOfMask (eqMask M))
  rw [hPm, hMm] at h
  exact h tP tM hP hM h5 h3

end DimTwoGraphs
end Saari.EqualMass
