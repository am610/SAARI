import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
Finite zero graphs for two circular-coordinate columns. Each column contributes
an edge when its two endpoint coordinates are equal. All computations are
checked by reduction in Lean's kernel.
-/
namespace SaariVerification

/-- Edge order 12, 13, 14, 23, 24, 34, with the endpoints numbered from 1. -/
structure EdgeMask where
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e23 : Bool
  e24 : Bool
  e34 : Bool

namespace EdgeMask

def ofCoordinates {K : Type*} [DecidableEq K] (a b c d : K) : EdgeMask :=
  ⟨decide (a = b), decide (a = c), decide (a = d), decide (b = c), decide (b = d), decide (c = d)⟩

private def validTriangle (a b c : Bool) : Bool :=
  !(a && b && !c || a && c && !b || b && c && !a)

/-- Equality is transitive on every triangle. -/
def isPartition (g : EdgeMask) : Bool :=
  validTriangle g.e12 g.e13 g.e23 && validTriangle g.e12 g.e14 g.e24 &&
    validTriangle g.e13 g.e14 g.e34 && validTriangle g.e23 g.e24 g.e34

private theorem coordinateTriangle {K : Type*} [DecidableEq K] (a b c : K) :
    validTriangle (decide (a = b)) (decide (a = c)) (decide (b = c)) = true := by
  by_cases h : a = b
  · subst b
    by_cases j : a = c <;> simp [validTriangle, j]
  by_cases j : a = c
  · subst c
    simp [validTriangle, h, Ne.symm h]
  simp [validTriangle, h, j]

theorem ofCoordinates_isPartition {K : Type*} [DecidableEq K] (a b c d : K) :
    (ofCoordinates a b c d).isPartition = true := by
  simp [isPartition, ofCoordinates, coordinateTriangle]

/-- Count each block by its least-numbered member. -/
def blocks (g : EdgeMask) : Nat :=
  1 + (!g.e12).toNat + (!(g.e13 || g.e23)).toNat + (!(g.e14 || g.e24 || g.e34)).toNat

theorem blocks_ofCoordinates_eq_card {K : Type*} [DecidableEq K] (a b c d : K) :
    (ofCoordinates a b c d).blocks = ({d, c, b, a} : Finset K).card := by
  have hInsert (s : Finset K) (x : K) :
      (insert x s).card = s.card + (!(decide (x ∈ s))).toNat := by
    by_cases hx : x ∈ s
    · simp [Finset.card_insert_of_mem hx, hx]
    · simp [Finset.card_insert_of_not_mem hx, hx]
  have hEq (x y : K) : decide (x = y) = decide (y = x) :=
    decide_eq_decide.mpr eq_comm
  simp only [blocks, ofCoordinates, hInsert, Finset.card_singleton,
    Finset.mem_insert, Finset.mem_singleton, Bool.decide_or]
  rw [hEq b a, hEq c b, hEq c a, hEq d c, hEq d b, hEq d a]
  simp only [Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

def edgeCount (g : EdgeMask) : Nat :=
  g.e12.toNat + g.e13.toNat + g.e14.toNat + g.e23.toNat + g.e24.toNat + g.e34.toNat

def zip (f : Bool → Bool → Bool) (g h : EdgeMask) : EdgeMask :=
  ⟨f g.e12 h.e12, f g.e13 h.e13, f g.e14 h.e14,
   f g.e23 h.e23, f g.e24 h.e24, f g.e34 h.e34⟩

def degrees (g : EdgeMask) : List Nat :=
  let ds := [g.e12.toNat + g.e13.toNat + g.e14.toNat,
   g.e12.toNat + g.e23.toNat + g.e24.toNat,
   g.e13.toNat + g.e23.toNat + g.e34.toNat,
   g.e14.toNat + g.e24.toNat + g.e34.toNat]
  [0, 1, 2, 3].flatMap fun d => List.replicate (ds.count d) d

/-- The signature keeps the signed edge counts, number of shared edges and
    the sorted vertex degrees of the union. -/
def signature (g h : EdgeMask) : Nat × Nat × Nat × List Nat :=
  (min g.edgeCount h.edgeCount, max g.edgeCount h.edgeCount,
   (zip (· && ·) g h).edgeCount, (zip (· || ·) g h).degrees)

private def allMasks : List EdgeMask := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  let d ← [false, true]
  let e ← [false, true]
  let f ← [false, true]
  return ⟨a, b, c, d, e, f⟩

private theorem mem_allMasks (g : EdgeMask) : g ∈ allMasks := by
  obtain ⟨a, b, c, d, e, f⟩ := g
  have any (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  simpa only [allMasks, List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
    List.mem_singleton] using
    (show ∃ a' ∈ [false, true], ∃ b' ∈ [false, true], ∃ c' ∈ [false, true],
      ∃ d' ∈ [false, true], ∃ e' ∈ [false, true], ∃ f' ∈ [false, true],
      EdgeMask.mk a b c d e f = ⟨a', b', c', d', e', f'⟩ from
      ⟨a, any a, b, any b, c, any c, d, any d, e, any e, f, any f, rfl⟩)

/-- The finite dimension-two candidates before applying the Newton equations.
    They are the nontrue triangle, triangle with a true edge, attached
    triangle and alternating path. -/
def divisorSignatures : List (Nat × Nat × Nat × List Nat) :=
  [(0, 3, 0, [0, 2, 2, 2]), (1, 3, 1, [0, 2, 2, 2]),
   (1, 3, 0, [1, 2, 2, 3]), (1, 2, 0, [1, 1, 2, 2])]

private def qualifies (g h : EdgeMask) : Bool :=
  g.isPartition && h.isPartition && decide (2 ≤ g.blocks) && decide (2 ≤ h.blocks) &&
    decide (5 ≤ g.blocks + h.blocks) && decide (3 ≤ (zip (· || ·) g h).edgeCount)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem divisorEnumeration :
    (allMasks.all fun g => allMasks.all fun h =>
      !qualifies g h || decide (signature g h ∈ divisorSignatures)) = true := by
  rfl

/-- For any two equality partitions with at least five total blocks and
    at least three zero edges, the union has one of the four signatures
    used in the finite tangential-divisor analysis. -/
theorem finiteDivisorGraph (g h : EdgeMask)
    (hg : g.isPartition = true) (hh : h.isPartition = true)
    (bg : 2 ≤ g.blocks) (bh : 2 ≤ h.blocks) (b : 5 ≤ g.blocks + h.blocks)
    (e : 3 ≤ (zip (· || ·) g h).edgeCount) :
    signature g h ∈ divisorSignatures := by
  have first := List.all_eq_true.mp divisorEnumeration g (mem_allMasks g)
  have second := List.all_eq_true.mp first h (mem_allMasks h)
  simpa [qualifies, hg, hh, bg, bh, b, e] using second

/-- The symmetric adjacency matrix, with reflexive diagonal, for a
    circular equality graph. -/
def equalEndpoints (g : EdgeMask) : Fin 4 → Fin 4 → Bool :=
  ![![true, g.e12, g.e13, g.e14], ![g.e12, true, g.e23, g.e24],
    ![g.e13, g.e23, true, g.e34], ![g.e14, g.e24, g.e34, true]]

/-- Read the graph in the indicated body order. -/
def relabel (g : EdgeMask) (p : Fin 4 → Fin 4) : EdgeMask :=
  ⟨g.equalEndpoints (p 0) (p 1), g.equalEndpoints (p 0) (p 2),
    g.equalEndpoints (p 0) (p 3), g.equalEndpoints (p 1) (p 2),
    g.equalEndpoints (p 1) (p 3), g.equalEndpoints (p 2) (p 3)⟩

theorem relabel_ofCoordinates {K : Type*} [DecidableEq K] (x : Fin 4 → K)
    (p : Fin 4 → Fin 4) :
    (ofCoordinates (x 0) (x 1) (x 2) (x 3)).relabel p =
      ofCoordinates (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) := by
  have h (a b : Fin 4) : (ofCoordinates (x 0) (x 1) (x 2) (x 3)).equalEndpoints a b =
      decide (x a = x b) := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact decide_eq_decide.mpr eq_comm
      | exact (decide_eq_true rfl).symm
  simp only [relabel, h]
  rfl

/-- Canonical pairs of circular equality graphs for the four finite
    collision patterns. For the first two patterns the outer body is 0.
    For the third the attached edge is 01. For the path the alternating
    edges are 01, 12 and 23. -/
def finiteDivisorPatterns : List (EdgeMask × EdgeMask) :=
  [(⟨false, false, false, true, true, true⟩, ⟨false, false, false, false, false, false⟩),
   (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩),
   (⟨false, false, false, true, true, true⟩, ⟨true, false, false, false, false, false⟩),
   (⟨true, false, false, false, false, true⟩, ⟨false, false, false, true, false, false⟩)]

private def bodyOrder (l : List (Fin 4)) (a : Fin 4) : Fin 4 := l.getD a.val 0

private def bodyOrders : List (List (Fin 4)) :=
  [[0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1],
   [1,0,2,3], [1,0,3,2], [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0],
   [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0], [2,3,0,1], [2,3,1,0],
   [3,0,1,2], [3,0,2,1], [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0]]

private theorem ordersWellFormed :
    (bodyOrders.all fun l => decide (l.length = 4) && decide l.Nodup) = true := by rfl

private theorem bodyOrder_injective {l : List (Fin 4)}
    (hl : l ∈ bodyOrders) : Function.Injective (bodyOrder l) := by
  have hv := List.all_eq_true.mp ordersWellFormed l hl
  have hValid : decide (l.length = 4) = true ∧ decide l.Nodup = true := by
    simpa only [Bool.and_eq_true] using hv
  have hLen : l.length = 4 := of_decide_eq_true hValid.1
  have hn : l.Nodup := of_decide_eq_true hValid.2
  intro a b hab
  have ha : a.val < l.length := hLen.symm ▸ a.isLt
  have hb : b.val < l.length := hLen.symm ▸ b.isLt
  change l.getD a.val 0 = l.getD b.val 0 at hab
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
  exact Fin.ext ((hn.getElem_inj_iff).mp hab)

private def sameEdges (g h : EdgeMask) : Bool :=
  (g.e12 == h.e12) && (g.e13 == h.e13) && (g.e14 == h.e14) &&
  (g.e23 == h.e23) && (g.e24 == h.e24) && (g.e34 == h.e34)

private theorem sameEdges_eq_true (g h : EdgeMask) : sameEdges g h = true ↔ g = h := by
  cases g
  cases h
  simp only [sameEdges, Bool.and_eq_true, beq_iff_eq, EdgeMask.mk.injEq, and_assoc]

private def recognized (g h : EdgeMask) : Bool :=
  finiteDivisorPatterns.any fun pat => sameEdges g pat.1 && sameEdges h pat.2

private theorem recognized_eq_true (g h : EdgeMask) : recognized g h = true ↔
    (g, h) ∈ finiteDivisorPatterns := by
  rw [recognized, List.any_eq_true]
  constructor
  · rintro ⟨⟨x, y⟩, hm, he⟩
    have ⟨hx, hy⟩ : g = x ∧ h = y := by
      simpa only [Bool.and_eq_true, sameEdges_eq_true] using he
    simpa only [hx, hy] using hm
  · intro hm
    refine ⟨(g, h), hm, ?_⟩
    simp only [Bool.and_eq_true, sameEdges_eq_true, and_self]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
private theorem labeledDivisorEnumeration :
    (allMasks.all fun g => allMasks.all fun h => !qualifies g h ||
      bodyOrders.any fun l =>
        recognized (g.relabel (bodyOrder l)) (h.relabel (bodyOrder l)) ||
        recognized (h.relabel (bodyOrder l)) (g.relabel (bodyOrder l))) = true := by
  rfl

/-- The four finite collision patterns are complete up to permutation of
    the four bodies and exchange of the circular columns. -/
theorem finiteDivisorGraph_relabel (g h : EdgeMask)
    (hg : g.isPartition = true) (hh : h.isPartition = true)
    (bg : 2 ≤ g.blocks) (bh : 2 ≤ h.blocks) (b : 5 ≤ g.blocks + h.blocks)
    (e : 3 ≤ (zip (· || ·) g h).edgeCount) :
    ∃ p : Equiv.Perm (Fin 4),
      (g.relabel p, h.relabel p) ∈ finiteDivisorPatterns ∨
      (h.relabel p, g.relabel p) ∈ finiteDivisorPatterns := by
  have first := List.all_eq_true.mp labeledDivisorEnumeration g (mem_allMasks g)
  have second := List.all_eq_true.mp first h (mem_allMasks h)
  have hAny : (bodyOrders.any fun l =>
      recognized (g.relabel (bodyOrder l)) (h.relabel (bodyOrder l)) ||
      recognized (h.relabel (bodyOrder l)) (g.relabel (bodyOrder l))) = true := by
    simpa only [qualifies, hg, hh, bg, bh, b, e, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or] using second
  obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hAny
  let p := Equiv.ofBijective (bodyOrder l)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨bodyOrder_injective hl, rfl⟩)
  refine ⟨p, ?_⟩
  simpa only [Bool.or_eq_true, recognized_eq_true, p, Equiv.ofBijective_apply] using hc

/-- The additional equality partitions at a closed finite point where
both circular columns have exactly two distinct values. -/
def twoBlockFinitePatterns : List (EdgeMask × EdgeMask) :=
  [(⟨true, true, false, true, false, false⟩, ⟨true, true, false, true, false, false⟩),
   (⟨true, true, false, true, false, false⟩, ⟨true, false, true, false, true, false⟩),
   (⟨true, true, false, true, false, false⟩, ⟨true, false, false, false, false, true⟩),
   (⟨true, false, false, false, false, true⟩, ⟨false, true, false, false, true, false⟩)]

private def qualifiesTwoBlocks (g h : EdgeMask) : Bool :=
  g.isPartition && h.isPartition && decide (g.blocks = 2) && decide (h.blocks = 2) &&
    decide (3 ≤ (zip (· || ·) g h).edgeCount)

private def recognizedTwoBlocks (g h : EdgeMask) : Bool :=
  twoBlockFinitePatterns.any fun pat => sameEdges g pat.1 && sameEdges h pat.2

private theorem recognizedTwoBlocks_eq_true (g h : EdgeMask) : recognizedTwoBlocks g h = true ↔
    (g, h) ∈ twoBlockFinitePatterns := by
  rw [recognizedTwoBlocks, List.any_eq_true]
  constructor
  · rintro ⟨⟨x, y⟩, hm, he⟩
    have ⟨hx, hy⟩ : g = x ∧ h = y := by
      simpa only [Bool.and_eq_true, sameEdges_eq_true] using he
    simpa only [hx, hy] using hm
  · intro hm
    refine ⟨(g, h), hm, ?_⟩
    simp only [Bool.and_eq_true, sameEdges_eq_true, and_self]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
private theorem twoBlockDivisorEnumeration :
    (allMasks.all fun g => allMasks.all fun h => !qualifiesTwoBlocks g h ||
      bodyOrders.any fun l =>
        recognizedTwoBlocks (g.relabel (bodyOrder l)) (h.relabel (bodyOrder l)) ||
        recognizedTwoBlocks (h.relabel (bodyOrder l)) (g.relabel (bodyOrder l))) = true := by
  rfl

/-- With two values in each circular coordinate, three or more zero
lengths give one of four closed-point patterns up to relabeling and
exchange of the columns. -/
theorem two_block_finite_graph_relabel (g h : EdgeMask)
    (hg : g.isPartition = true) (hh : h.isPartition = true)
    (bg : g.blocks = 2) (bh : h.blocks = 2)
    (e : 3 ≤ (zip (· || ·) g h).edgeCount) :
    ∃ p : Equiv.Perm (Fin 4),
      (g.relabel p, h.relabel p) ∈ twoBlockFinitePatterns ∨
      (h.relabel p, g.relabel p) ∈ twoBlockFinitePatterns := by
  have first := List.all_eq_true.mp twoBlockDivisorEnumeration g (mem_allMasks g)
  have second := List.all_eq_true.mp first h (mem_allMasks h)
  have hAny : (bodyOrders.any fun l =>
      recognizedTwoBlocks (g.relabel (bodyOrder l)) (h.relabel (bodyOrder l)) ||
      recognizedTwoBlocks (h.relabel (bodyOrder l)) (g.relabel (bodyOrder l))) = true := by
    simpa only [qualifiesTwoBlocks, hg, hh, bg, bh, e, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or] using second
  obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hAny
  let p := Equiv.ofBijective (bodyOrder l)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨bodyOrder_injective hl, rfl⟩)
  refine ⟨p, ?_⟩
  simpa only [Bool.or_eq_true, recognizedTwoBlocks_eq_true, p, Equiv.ofBijective_apply] using hc

end EdgeMask
end SaariVerification
