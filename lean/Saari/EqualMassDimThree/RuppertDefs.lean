import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Equal-Mass `d = 3`: Ruppert-Gao Irreducibility of the Slice-B Pencil `P_K(a, b)` (`0 sorry`)

Proves unconditionally in Lean `v4.35.0` (`0 sorry`, `0` custom axioms, `0` `native_decide`) that
for every `K : ℂ` with `K ≠ 0`, the bidegree-`(10, 10)` Slice-B linear pencil
`sliceBPencil K : Polynomial (Polynomial ℂ)` is irreducible in `Polynomial (Polynomial ℂ)`.
-/

open scoped BigOperators Polynomial Matrix

set_option maxRecDepth 16384

namespace Saari.EqualMass

/-! ## 1. Balanced Binary Lookup Trees & Pure-`Nat` Kronecker Row-Packing Verifiers -/

inductive BTree (α : Type) where
  | empty : BTree α
  | node : α → BTree α → BTree α → BTree α

def BTree.getD {α : Type} (d : α) : BTree α → ℕ → α
  | .empty, _ => d
  | .node v _ _, 0 => v
  | .node _ l r, n + 1 =>
    if n % 2 = 0 then l.getD d (n / 2) else r.getD d (n / 2)

/-- Structurally recursive balanced tree builder. -/
def BTree.ofFnFuel {α : Type} : ℕ → ℕ → (ℕ → α) → BTree α
  | 0, _, _ => .empty
  | _ + 1, 0, _ => .empty
  | fuel + 1, sz + 1, f =>
    .node (f 0)
      (BTree.ofFnFuel fuel ((sz + 1) / 2) (fun k => f (2 * k + 1)))
      (BTree.ofFnFuel fuel (sz / 2) (fun k => f (2 * k + 2)))

lemma BTree.getD_ofFnFuel {α : Type} (d : α) :
    ∀ (fuel sz : ℕ) (f : ℕ → α) (i : ℕ),
      sz < 2 ^ fuel → i < sz → (BTree.ofFnFuel fuel sz f).getD d i = f i
  | 0, sz, _, i, hsz, hi => by simp at hsz; omega
  | _ + 1, 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | fuel + 1, sz + 1, f, 0, _, _ => rfl
  | fuel + 1, sz + 1, f, n + 1, hsz, hi => by
    have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
    dsimp only [BTree.ofFnFuel, BTree.getD]
    split_ifs with hpar
    · rw [BTree.getD_ofFnFuel d fuel ((sz + 1) / 2) _ (n / 2) (by omega) (by omega)]
      congr 1; omega
    · rw [BTree.getD_ofFnFuel d fuel (sz / 2) _ (n / 2) (by omega) (by omega)]
      congr 1; omega

def listGetD {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD d xs n

def listEvens {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: listEvens rest

def listOdds {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: listOdds rest

lemma listEvens_length {α : Type} : ∀ (xs : List α), (listEvens xs).length = (xs.length + 1) / 2
  | [] => by simp [listEvens]
  | [_] => by simp [listEvens]
  | _ :: _ :: rest => by
    dsimp only [listEvens, List.length]
    rw [listEvens_length rest]; omega

lemma listOdds_length {α : Type} : ∀ (xs : List α), (listOdds xs).length = xs.length / 2
  | [] => by simp [listOdds]
  | [_] => by simp [listOdds]
  | _ :: _ :: rest => by
    dsimp only [listOdds, List.length]
    rw [listOdds_length rest]; omega

lemma listGetD_listEvens {α : Type} (d : α) :
    ∀ (xs : List α) (k : ℕ), listGetD d (listEvens xs) k = listGetD d xs (2 * k)
  | [], _ => by simp [listEvens, listGetD]
  | [_], 0 => rfl
  | [_], k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]; rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: rest, k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [h2]; exact listGetD_listEvens d rest k

lemma listGetD_listOdds {α : Type} (d : α) :
    ∀ (xs : List α) (k : ℕ), listGetD d (listOdds xs) k = listGetD d xs (2 * k + 1)
  | [], _ => by simp [listOdds, listGetD]
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: rest, k + 1 => by
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h2]; exact listGetD_listOdds d rest k

def BTree.ofListFuel {α : Type} : ℕ → List α → BTree α
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | fuel + 1, x :: rest =>
    .node x (BTree.ofListFuel fuel (listEvens rest)) (BTree.ofListFuel fuel (listOdds rest))

lemma BTree.getD_ofListFuel {α : Type} (d : α) :
    ∀ (fuel : ℕ) (xs : List α) (i : ℕ),
      xs.length < 2 ^ fuel → (BTree.ofListFuel fuel xs).getD d i = listGetD d xs i
  | 0, xs, _, hlen => by simp at hlen; subst hlen; rfl
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | fuel + 1, _ :: rest, n + 1, hlen => by
    have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
    have hrl : rest.length + 1 < 2 ^ (fuel + 1) := hlen
    dsimp only [BTree.ofListFuel, BTree.getD, listGetD]
    split_ifs with hpar
    · rw [BTree.getD_ofListFuel d fuel (listEvens rest) (n / 2)
          (by rw [listEvens_length]; omega), listGetD_listEvens]
      congr 1; omega
    · rw [BTree.getD_ofListFuel d fuel (listOdds rest) (n / 2)
          (by rw [listOdds_length]; omega), listGetD_listOdds]
      congr 1; omega

/-- Forces a `Nat` expression to a reduced GMP kernel literal once before binding. -/
def forceNat {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  match Nat.add v 1 with
  | 0 => k 0
  | Nat.succ n => k n

lemma forceNat_eq {α : Type} (v : ℕ) (k : ℕ → α) : forceNat v k = k v := by
  unfold forceNat
  change (match v + 1 with | 0 => k 0 | Nat.succ n => k n) = k v
  rfl

def forceBTree {α β : Type} (t : BTree α) (k : BTree α → β) : β :=
  match t with
  | .empty => k .empty
  | .node v l r => k (.node v l r)

lemma forceBTree_eq {α β : Type} (t : BTree α) (k : BTree α → β) :
    forceBTree t k = k t := by
  cases t <;> rfl

def strictNatNode (v : ℕ) (l r : BTree ℕ) : BTree ℕ :=
  match Nat.add v 1, l, r with
  | 0, .empty, .empty => .node 0 .empty .empty
  | 0, .empty, BTree.node rv rl rr => .node 0 .empty (.node rv rl rr)
  | 0, BTree.node lv ll lr, .empty => .node 0 (.node lv ll lr) .empty
  | 0, BTree.node lv ll lr, BTree.node rv rl rr => .node 0 (.node lv ll lr) (.node rv rl rr)
  | Nat.succ n, .empty, .empty => .node n .empty .empty
  | Nat.succ n, .empty, BTree.node rv rl rr => .node n .empty (.node rv rl rr)
  | Nat.succ n, BTree.node lv ll lr, .empty => .node n (.node lv ll lr) .empty
  | Nat.succ n, BTree.node lv ll lr, BTree.node rv rl rr => .node n (.node lv ll lr) (.node rv rl rr)

lemma strictNatNode_eq (v : ℕ) (l r : BTree ℕ) : strictNatNode v l r = .node v l r := by
  unfold strictNatNode
  cases l <;> cases r <;> rfl

def strictNatTree : ℕ → ℕ → (ℕ → ℕ) → BTree ℕ
  | 0, _, _ => .empty
  | _ + 1, 0, _ => .empty
  | fuel + 1, sz + 1, f =>
    strictNatNode (f 0)
      (strictNatTree fuel ((sz + 1) / 2) (fun k => f (2 * k + 1)))
      (strictNatTree fuel (sz / 2) (fun k => f (2 * k + 2)))

lemma strictNatTree_eq :
    ∀ (fuel sz : ℕ) (f : ℕ → ℕ),
      strictNatTree fuel sz f = BTree.ofFnFuel fuel sz f
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | fuel + 1, sz + 1, f => by
    dsimp only [strictNatTree, BTree.ofFnFuel]
    rw [strictNatNode_eq, strictNatTree_eq fuel ((sz + 1) / 2), strictNatTree_eq fuel (sz / 2)]

def withStrictNatTree {β : Type} (fuel sz : ℕ) (f : ℕ → ℕ) (k : BTree ℕ → β) : β :=
  forceBTree (strictNatTree fuel sz f) k

lemma withStrictNatTree_eq {β : Type} (fuel sz : ℕ) (f : ℕ → ℕ) (k : BTree ℕ → β) :
    withStrictNatTree fuel sz f k = k (BTree.ofFnFuel fuel sz f) := by
  unfold withStrictNatTree
  rw [forceBTree_eq, strictNatTree_eq]

def strictNatListTree : ℕ → List ℕ → BTree ℕ
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | fuel + 1, x :: rest =>
    strictNatNode x
      (strictNatListTree fuel (listEvens rest))
      (strictNatListTree fuel (listOdds rest))

lemma strictNatListTree_eq :
    ∀ (fuel : ℕ) (xs : List ℕ),
      strictNatListTree fuel xs = BTree.ofListFuel fuel xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, _ :: rest => by
    dsimp only [strictNatListTree, BTree.ofListFuel]
    rw [strictNatNode_eq, strictNatListTree_eq fuel (listEvens rest),
        strictNatListTree_eq fuel (listOdds rest)]

def strictBTreeNode {α : Type} (v : BTree α) (l r : BTree (BTree α)) : BTree (BTree α) :=
  match v, l, r with
  | .empty, .empty, .empty => .node .empty .empty .empty
  | .empty, .empty, BTree.node rv rl rr => .node .empty .empty (.node rv rl rr)
  | .empty, BTree.node lv ll lr, .empty => .node .empty (.node lv ll lr) .empty
  | .empty, BTree.node lv ll lr, BTree.node rv rl rr => .node .empty (.node lv ll lr) (.node rv rl rr)
  | BTree.node vv vl vr, .empty, .empty => .node (.node vv vl vr) .empty .empty
  | BTree.node vv vl vr, .empty, BTree.node rv rl rr => .node (.node vv vl vr) .empty (.node rv rl rr)
  | BTree.node vv vl vr, BTree.node lv ll lr, .empty => .node (.node vv vl vr) (.node lv ll lr) .empty
  | BTree.node vv vl vr, BTree.node lv ll lr, BTree.node rv rl rr =>
    .node (.node vv vl vr) (.node lv ll lr) (.node rv rl rr)

lemma strictBTreeNode_eq {α : Type} (v : BTree α) (l r : BTree (BTree α)) :
    strictBTreeNode v l r = .node v l r := by
  cases v <;> cases l <;> cases r <;> rfl

def strict2DTree {α : Type} : ℕ → ℕ → (ℕ → BTree α) → BTree (BTree α)
  | 0, _, _ => .empty
  | _ + 1, 0, _ => .empty
  | fuel + 1, sz + 1, f =>
    strictBTreeNode (f 0)
      (strict2DTree fuel ((sz + 1) / 2) (fun k => f (2 * k + 1)))
      (strict2DTree fuel (sz / 2) (fun k => f (2 * k + 2)))

lemma strict2DTree_eq {α : Type} :
    ∀ (fuel sz : ℕ) (f g : ℕ → BTree α),
      (∀ i, f i = g i) →
      strict2DTree fuel sz f = BTree.ofFnFuel fuel sz g
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, _, _ => rfl
  | fuel + 1, sz + 1, f, g, hfg => by
    dsimp only [strict2DTree, BTree.ofFnFuel]
    rw [strictBTreeNode_eq, hfg 0,
        strict2DTree_eq fuel ((sz + 1) / 2) _ _ (fun i => hfg (2 * i + 1)),
        strict2DTree_eq fuel (sz / 2) _ _ (fun i => hfg (2 * i + 2))]

def sbNode {α : Type} (v : α) (l r : BTree α) : BTree α :=
  match l, r with
  | .empty, .empty => .node v .empty .empty
  | .empty, BTree.node rv rl rr => .node v .empty (.node rv rl rr)
  | BTree.node lv ll lr, .empty => .node v (.node lv ll lr) .empty
  | BTree.node lv ll lr, BTree.node rv rl rr => .node v (.node lv ll lr) (.node rv rl rr)

def sbOfList {α : Type} : ℕ → List α → BTree α
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | fuel + 1, x :: rest => sbNode x (sbOfList fuel (listEvens rest)) (sbOfList fuel (listOdds rest))

/-- Monomorphic `Nat` pair constructor avoiding `OfNat` metavariable overhead in sparse tables. -/
def pNN (a b : ℕ) : ℕ × ℕ := (a, b)

/-- Unsigned `Nat` Kronecker row-packing in base `B` (runs 100% in C++ GMP `reduce_nat`). -/
def packRowNat (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, g => g 0 + B * packRowNat B m (fun j => g (j + 1))

lemma packRowNat_zero (B : ℕ) : ∀ m : ℕ, packRowNat B m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp [packRowNat, packRowNat_zero B m]

lemma packRowNat_add (B : ℕ) :
    ∀ (m : ℕ) (g₁ g₂ : ℕ → ℕ),
      packRowNat B m g₁ + packRowNat B m g₂ = packRowNat B m (fun j => g₁ j + g₂ j)
  | 0, _, _ => rfl
  | m + 1, g₁, g₂ => by
    dsimp only [packRowNat]
    rw [← packRowNat_add B m (fun j => g₁ (j + 1)) (fun j => g₂ (j + 1))]
    ring

lemma packRowNat_mul (B c : ℕ) :
    ∀ (m : ℕ) (g : ℕ → ℕ),
      c * packRowNat B m g = packRowNat B m (fun j => c * g j)
  | 0, _ => by simp [packRowNat]
  | m + 1, g => by
    dsimp only [packRowNat]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c B, Nat.mul_assoc,
        packRowNat_mul B c m (fun j => g (j + 1))]

lemma packRowNat_inj {B : ℕ} :
    ∀ (m : ℕ) (f g : ℕ → ℕ),
      (∀ j < m, f j < B) → (∀ j < m, g j < B) →
      packRowNat B m f = packRowNat B m g →
      ∀ j < m, f j = g j
  | 0, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, f, g, hf, hg, heq, j, hj => by
    dsimp only [packRowNat] at heq
    have hf0 : f 0 < B := hf 0 (Nat.zero_lt_succ m)
    have hg0 : g 0 < B := hg 0 (Nat.zero_lt_succ m)
    have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hf0
    have hmod : (f 0 + B * packRowNat B m (fun k => f (k + 1))) % B =
        (g 0 + B * packRowNat B m (fun k => g (k + 1))) % B := congrArg (· % B) heq
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg0] at hmod
    have hdiv : (f 0 + B * packRowNat B m (fun k => f (k + 1))) / B =
        (g 0 + B * packRowNat B m (fun k => g (k + 1))) / B := congrArg (· / B) heq
    rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hf0, zero_add,
        Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hg0, zero_add] at hdiv
    cases j with
    | zero => exact hmod
    | succ k =>
      exact packRowNat_inj m (fun x => f (x + 1)) (fun x => g (x + 1))
        (fun x hx => hf (x + 1) (Nat.succ_lt_succ hx))
        (fun x hx => hg (x + 1) (Nat.succ_lt_succ hx))
        hdiv k (Nat.lt_of_succ_lt_succ hj)

abbrev packRow65536 : ℕ → (ℕ → ℕ) → ℕ := packRowNat 65536

def checkPackedMod11 : ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _ => true
  | m + 1, S, target =>
    ((S % 65536) % 11 == target 0 % 11) &&
      checkPackedMod11 m (S / 65536) (fun j => target (j + 1))

lemma checkPackedMod11_sound :
    ∀ (m : ℕ) (g target : ℕ → ℕ),
      (∀ j < m, g j < 65536) →
      checkPackedMod11 m (packRow65536 m g) target = true →
      ∀ j < m, g j % 11 = target j % 11
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, g, target, hbnd, hchk, j, hj => by
    dsimp only [checkPackedMod11, packRow65536, packRowNat] at hchk
    rw [Bool.and_eq_true, beq_iff_eq] at hchk
    have hg0_lt : g 0 < 65536 := hbnd 0 (Nat.zero_lt_succ m)
    let P := packRowNat 65536 m (fun k => g (k + 1))
    have hmod : (g 0 + 65536 * P) % 65536 = g 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg0_lt]
    have hdiv : (g 0 + 65536 * P) / 65536 = P := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 65536), Nat.div_eq_of_lt hg0_lt, zero_add]
    cases j with
    | zero =>
      have h1 := hchk.1
      rwa [hmod] at h1
    | succ k =>
      have h2 := hchk.2
      rw [hdiv] at h2
      exact checkPackedMod11_sound m (fun x => g (x + 1)) (fun x => target (x + 1))
        (fun x hx => hbnd (x + 1) (Nat.succ_lt_succ hx)) h2 k (Nat.lt_of_succ_lt_succ hj)

/-! ## 2. Slice-B Coefficient Tables & Closed-Form Pure-`Nat` Shifted Ruppert Matrices -/

def sliceBF0FnTree : BTree (BTree ℤ) :=
  (BTree.node (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (36 : ℤ) (BTree.node (-36 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (96 : ℤ) (BTree.node (-96 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-27 : ℤ) (BTree.node (-30 : ℤ) (BTree.node (-148 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (61 : ℤ) (BTree.node (-32 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (0 : ℤ) (BTree.node (-90 : ℤ) (BTree.node (-96 : ℤ) (BTree.node (-644 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (566 : ℤ) (BTree.node (104 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (60 : ℤ) (BTree.node (244 : ℤ) (BTree.node (-244 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-156 : ℤ) (BTree.node (96 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (-60 : ℤ) (BTree.node (-160 : ℤ) (BTree.node (1916 : ℤ) (BTree.node (2884 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-3676 : ℤ) (BTree.node (-324 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-84 : ℤ) (BTree.node (-320 : ℤ) (BTree.node (1500 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-688 : ℤ) (BTree.node (-348 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (60 : ℤ) (BTree.node (-1220 : ℤ) (BTree.node (4164 : ℤ) (BTree.node (2556 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-4764 : ℤ) (BTree.node (-96 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (484 : ℤ) (BTree.node (-1600 : ℤ) (BTree.node (420 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (528 : ℤ) (BTree.node (108 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node (-160 : ℤ) (BTree.node (950 : ℤ) (BTree.node (-4444 : ℤ) (BTree.node (-3996 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (6284 : ℤ) (BTree.node (246 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (416 : ℤ) (BTree.node (288 : ℤ) (BTree.node (-1568 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (880 : ℤ) (BTree.node (144 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (160 : ℤ) (BTree.node (360 : ℤ) (BTree.node (-900 : ℤ) (BTree.node (-160 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (630 : ℤ) (BTree.node (-90 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-876 : ℤ) (BTree.node (1388 : ℤ) (BTree.node (-108 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-564 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)) (BTree.node (BTree.node (-75 : ℤ) (BTree.node (-36 : ℤ) (BTree.node (140 : ℤ) (BTree.node (-380 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-352 : ℤ) (BTree.node (628 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-164 : ℤ) (BTree.node (1407 : ℤ) (BTree.node (1102 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-1850 : ℤ) (BTree.node (108 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (-62 : ℤ) (BTree.node (-236 : ℤ) (BTree.node (192 : ℤ) (BTree.node (1728 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-480 : ℤ) (BTree.node (-1204 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (1743 : ℤ) (BTree.node (-4868 : ℤ) (BTree.node (-1946 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (4880 : ℤ) (BTree.node (-99 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (-276 : ℤ) (BTree.node (236 : ℤ) (BTree.node (-1668 : ℤ) (BTree.node (-252 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (1504 : ℤ) (BTree.node (180 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (1838 : ℤ) (BTree.node (-2938 : ℤ) (BTree.node (28 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (1903 : ℤ) (BTree.node (-27 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node (269 : ℤ) (BTree.node (196 : ℤ) (BTree.node (720 : ℤ) (BTree.node (-880 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-528 : ℤ) (BTree.node (492 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-2842 : ℤ) (BTree.node (5968 : ℤ) (BTree.node (1567 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-5188 : ℤ) (BTree.node (-126 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (-32 : ℤ) (BTree.node (-160 : ℤ) (BTree.node (580 : ℤ) (BTree.node (-180 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-240 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-20 : ℤ) (BTree.node (109 : ℤ) (BTree.node (-75 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-158 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)))

def sliceBF0Fn (ia jb : ℕ) : ℤ :=
  if ia < 11 ∧ jb < 11 then (sliceBF0FnTree.getD BTree.empty ia).getD 0 jb else 0

def sliceBF1FnTree : BTree (BTree ℤ) :=
  (BTree.node (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (0 : ℤ) (BTree.node (4 : ℤ) (BTree.node (4 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-8 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (16 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-8 : ℤ) (BTree.node (-8 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (16 : ℤ) (BTree.node (-16 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-16 : ℤ) (BTree.node (16 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (0 : ℤ) (BTree.node (16 : ℤ) (BTree.node (-16 : ℤ) (BTree.node (16 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-16 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node (0 : ℤ) (BTree.node (-8 : ℤ) (BTree.node (-16 : ℤ) (BTree.node (-16 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (48 : ℤ) (BTree.node (-8 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (0 : ℤ) (BTree.node (-8 : ℤ) (BTree.node (16 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-8 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)) (BTree.node (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-8 : ℤ) (BTree.node (8 : ℤ) (BTree.node (-16 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (12 : ℤ) (BTree.node (4 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (4 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (8 : ℤ) (BTree.node (-32 : ℤ) (BTree.node (12 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (16 : ℤ) (BTree.node (-8 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (4 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (-16 : ℤ) (BTree.node (12 : ℤ) (BTree.node (-8 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (8 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node (-8 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (12 : ℤ) (BTree.node (16 : ℤ) (BTree.node (8 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (-32 : ℤ) (BTree.node (4 : ℤ) BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (0 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty)) (BTree.node (4 : ℤ) (BTree.node (-8 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty) (BTree.node (4 : ℤ) (BTree.node (0 : ℤ) BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)))

def sliceBF1Fn (ia jb : ℕ) : ℤ :=
  if ia < 11 ∧ jb < 11 then (sliceBF1FnTree.getD BTree.empty ia).getD 0 jb else 0

def sliceBF0PosTree : BTree (BTree ℕ) :=
  (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 36 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 96 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 61 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 566 (BTree.node 104 BTree.empty BTree.empty) BTree.empty)) (BTree.node 60 (BTree.node 244 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 96 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 1916 (BTree.node 2884 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 1500 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 60 (BTree.node 0 (BTree.node 4164 (BTree.node 2556 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 484 (BTree.node 0 (BTree.node 420 BTree.empty BTree.empty) BTree.empty) (BTree.node 528 (BTree.node 108 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 0 (BTree.node 950 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 6284 (BTree.node 246 BTree.empty BTree.empty) BTree.empty)) (BTree.node 416 (BTree.node 288 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 880 (BTree.node 144 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 160 (BTree.node 360 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 630 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 1388 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 140 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 628 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 1407 (BTree.node 1102 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 108 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 192 (BTree.node 1728 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 1743 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 4880 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 236 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 1504 (BTree.node 180 BTree.empty BTree.empty) BTree.empty)) (BTree.node 1838 (BTree.node 0 (BTree.node 28 BTree.empty BTree.empty) BTree.empty) (BTree.node 1903 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 269 (BTree.node 196 (BTree.node 720 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 492 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 5968 (BTree.node 1567 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 580 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 109 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)))

def sliceBF0PosFn (ia jb : ℕ) : ℕ :=
  if ia < 11 ∧ jb < 11 then (sliceBF0PosTree.getD BTree.empty ia).getD 0 jb else 0

def sliceBF0NegTree : BTree (BTree ℕ) :=
  (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 36 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 96 BTree.empty BTree.empty) BTree.empty)) (BTree.node 27 (BTree.node 30 (BTree.node 148 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 32 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 90 (BTree.node 96 (BTree.node 644 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 244 BTree.empty BTree.empty) BTree.empty) (BTree.node 156 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 60 (BTree.node 160 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 3676 (BTree.node 324 BTree.empty BTree.empty) BTree.empty)) (BTree.node 84 (BTree.node 320 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 688 (BTree.node 348 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 1220 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 4764 (BTree.node 96 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 1600 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 160 (BTree.node 0 (BTree.node 4444 (BTree.node 3996 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 1568 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 900 (BTree.node 160 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 90 BTree.empty BTree.empty) BTree.empty)) (BTree.node 876 (BTree.node 0 (BTree.node 108 BTree.empty BTree.empty) BTree.empty) (BTree.node 564 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)) (BTree.node (BTree.node 75 (BTree.node 36 (BTree.node 0 (BTree.node 380 BTree.empty BTree.empty) BTree.empty) (BTree.node 352 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 164 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 1850 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 62 (BTree.node 236 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 480 (BTree.node 1204 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 4868 (BTree.node 1946 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 99 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 276 (BTree.node 0 (BTree.node 1668 (BTree.node 252 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 2938 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 27 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 880 BTree.empty BTree.empty) BTree.empty) (BTree.node 528 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 2842 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 5188 (BTree.node 126 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 32 (BTree.node 160 (BTree.node 0 (BTree.node 180 BTree.empty BTree.empty) BTree.empty) (BTree.node 240 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 20 (BTree.node 0 (BTree.node 75 BTree.empty BTree.empty) BTree.empty) (BTree.node 158 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)))

def sliceBF0NegFn (ia jb : ℕ) : ℕ :=
  if ia < 11 ∧ jb < 11 then (sliceBF0NegTree.getD BTree.empty ia).getD 0 jb else 0

def sliceBF1PosTree : BTree (BTree ℕ) :=
  (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 4 (BTree.node 4 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 16 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 16 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 16 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 16 (BTree.node 0 (BTree.node 16 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 48 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 16 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 8 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 12 (BTree.node 4 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 4 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 8 (BTree.node 0 (BTree.node 12 BTree.empty BTree.empty) BTree.empty) (BTree.node 16 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 4 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 12 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 8 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 12 (BTree.node 16 (BTree.node 8 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 4 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 4 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 4 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)))

def sliceBF1PosFn (ia jb : ℕ) : ℕ :=
  if ia < 11 ∧ jb < 11 then (sliceBF1PosTree.getD BTree.empty ia).getD 0 jb else 0

def sliceBF1NegTree : BTree (BTree ℕ) :=
  (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 8 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 8 (BTree.node 8 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 16 BTree.empty BTree.empty) BTree.empty) (BTree.node 16 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 16 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 16 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 0 (BTree.node 8 (BTree.node 16 (BTree.node 16 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 8 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 8 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 8 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 8 (BTree.node 0 (BTree.node 16 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 32 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 8 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 16 (BTree.node 0 (BTree.node 8 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty) (BTree.node (BTree.node 8 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 32 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) (BTree.node (BTree.node 0 (BTree.node 0 (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty)) (BTree.node 0 (BTree.node 8 (BTree.node 0 BTree.empty BTree.empty) BTree.empty) (BTree.node 0 (BTree.node 0 BTree.empty BTree.empty) BTree.empty))) BTree.empty BTree.empty) BTree.empty)))

def sliceBF1NegFn (ia jb : ℕ) : ℕ :=
  if ia < 11 ∧ jb < 11 then (sliceBF1NegTree.getD BTree.empty ia).getD 0 jb else 0

lemma sliceBF0Fn_eq_zero_of_ge {ia jb : ℕ} (h : 11 ≤ ia ∨ 11 ≤ jb) :
    sliceBF0Fn ia jb = 0 := by
  unfold sliceBF0Fn
  have hnot : ¬(ia < 11 ∧ jb < 11) := by omega
  exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

lemma sliceBF1Fn_eq_zero_of_ge {ia jb : ℕ} (h : 11 ≤ ia ∨ 11 ≤ jb) :
    sliceBF1Fn ia jb = 0 := by
  unfold sliceBF1Fn
  have hnot : ¬(ia < 11 ∧ jb < 11) := by omega
  exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

lemma sliceBF0PosFn_eq_zero_of_ge {ia jb : ℕ} (h : 11 ≤ ia ∨ 11 ≤ jb) :
    sliceBF0PosFn ia jb = 0 := by
  unfold sliceBF0PosFn
  have hnot : ¬(ia < 11 ∧ jb < 11) := by omega
  exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

lemma sliceBF0NegFn_eq_zero_of_ge {ia jb : ℕ} (h : 11 ≤ ia ∨ 11 ≤ jb) :
    sliceBF0NegFn ia jb = 0 := by
  unfold sliceBF0NegFn
  have hnot : ¬(ia < 11 ∧ jb < 11) := by omega
  exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

lemma sliceBF1PosFn_eq_zero_of_ge {ia jb : ℕ} (h : 11 ≤ ia ∨ 11 ≤ jb) :
    sliceBF1PosFn ia jb = 0 := by
  unfold sliceBF1PosFn
  have hnot : ¬(ia < 11 ∧ jb < 11) := by omega
  exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

lemma sliceBF1NegFn_eq_zero_of_ge {ia jb : ℕ} (h : 11 ≤ ia ∨ 11 ≤ jb) :
    sliceBF1NegFn ia jb = 0 := by
  unfold sliceBF1NegFn
  have hnot : ¬(ia < 11 ∧ jb < 11) := by omega
  exact ite_eq_right_iff.mpr fun hc => absurd hc hnot

def checkTableSplit (F : ℕ → ℕ → ℤ) (Fpos Fneg : ℕ → ℕ → ℕ) (M : ℕ) : Bool :=
  (List.range 11).all fun ia =>
    (List.range 11).all fun jb =>
      decide (Fpos ia jb ≤ M) && decide (Fneg ia jb ≤ M) &&
        decide ((Fpos ia jb : ℤ) - (Fneg ia jb : ℤ) = F ia jb)

lemma checkTableSplit_sound (F : ℕ → ℕ → ℤ) (Fpos Fneg : ℕ → ℕ → ℕ) (M : ℕ)
    (hzF : ∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → F ia jb = 0)
    (hzP : ∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → Fpos ia jb = 0)
    (hzN : ∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → Fneg ia jb = 0)
    (hchk : checkTableSplit F Fpos Fneg M = true) (ia jb : ℕ) :
    Fpos ia jb ≤ M ∧ Fneg ia jb ≤ M ∧ (Fpos ia jb : ℤ) - (Fneg ia jb : ℤ) = F ia jb := by
  by_cases hlt : ia < 11 ∧ jb < 11
  · unfold checkTableSplit at hchk
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h := hchk ia (List.mem_range.mpr hlt.1) jb (List.mem_range.mpr hlt.2)
    exact ⟨h.1.1, h.1.2, h.2⟩
  · have hge : 11 ≤ ia ∨ 11 ≤ jb := by omega
    rw [hzF hge, hzP hge, hzN hge]
    exact ⟨Nat.zero_le M, Nat.zero_le M, by norm_num⟩

lemma sliceBF0_split_cert :
    checkTableSplit sliceBF0Fn sliceBF0PosFn sliceBF0NegFn 6284 = true := by decide +kernel
lemma sliceBF1_split_cert :
    checkTableSplit sliceBF1Fn sliceBF1PosFn sliceBF1NegFn 48 = true := by decide +kernel

lemma sliceBF0_split_spec (ia jb : ℕ) :
    sliceBF0PosFn ia jb ≤ 6284 ∧ sliceBF0NegFn ia jb ≤ 6284 ∧
      (sliceBF0PosFn ia jb : ℤ) - (sliceBF0NegFn ia jb : ℤ) = sliceBF0Fn ia jb :=
  checkTableSplit_sound sliceBF0Fn sliceBF0PosFn sliceBF0NegFn 6284
    sliceBF0Fn_eq_zero_of_ge sliceBF0PosFn_eq_zero_of_ge sliceBF0NegFn_eq_zero_of_ge
    sliceBF0_split_cert ia jb

lemma sliceBF1_split_spec (ia jb : ℕ) :
    sliceBF1PosFn ia jb ≤ 48 ∧ sliceBF1NegFn ia jb ≤ 48 ∧
      (sliceBF1PosFn ia jb : ℤ) - (sliceBF1NegFn ia jb : ℤ) = sliceBF1Fn ia jb :=
  checkTableSplit_sound sliceBF1Fn sliceBF1PosFn sliceBF1NegFn 48
    sliceBF1Fn_eq_zero_of_ge sliceBF1PosFn_eq_zero_of_ge sliceBF1NegFn_eq_zero_of_ge
    sliceBF1_split_cert ia jb

/-- Closed-form Ruppert `400 x 220` matrix entry over `ℤ` for an `11 x 11` table `F`. -/
def ruppertEntry400x220 (F : ℕ → ℕ → ℤ) (r400 c220 : ℕ) : ℤ :=
  let ra := r400 / 20
  let rb := r400 % 20
  if c220 < 110 then
    let ia := c220 / 11
    let jb := c220 % 11
    if ia ≤ ra ∧ jb ≤ rb + 1 then
      (2 * (jb : ℤ) - (rb : ℤ) - 1) * F (ra - ia) (rb + 1 - jb)
    else 0
  else
    let c2 := c220 - 110
    let ia := c2 / 10
    let jb := c2 % 10
    if jb ≤ rb ∧ ia ≤ ra + 1 then
      ((ra : ℤ) + 1 - 2 * (ia : ℤ)) * F (ra + 1 - ia) (rb - jb)
    else 0

/-- Pure-`Nat` shifted Ruppert `400 x 220` entry (`= O + ruppertEntry400x220 F r400 c220`). -/
def ruppertShiftNat (O : ℕ) (Fpos Fneg : ℕ → ℕ → ℕ) (r400 c220 : ℕ) : ℕ :=
  let ra := r400 / 20
  let rb := r400 % 20
  if c220 < 110 then
    let ia := c220 / 11
    let jb := c220 % 11
    if ia ≤ ra ∧ jb ≤ rb + 1 then
      let fp := Fpos (ra - ia) (rb + 1 - jb)
      let fn := Fneg (ra - ia) (rb + 1 - jb)
      if rb + 1 ≤ 2 * jb then
        let m := 2 * jb - (rb + 1)
        (O + m * fp) - m * fn
      else
        let m := (rb + 1) - 2 * jb
        (O + m * fn) - m * fp
    else O
  else
    let c2 := c220 - 110
    let ia := c2 / 10
    let jb := c2 % 10
    if jb ≤ rb ∧ ia ≤ ra + 1 then
      let fp := Fpos (ra + 1 - ia) (rb - jb)
      let fn := Fneg (ra + 1 - ia) (rb - jb)
      if 2 * ia ≤ ra + 1 then
        let m := (ra + 1) - 2 * ia
        (O + m * fp) - m * fn
      else
        let m := 2 * ia - (ra + 1)
        (O + m * fn) - m * fp
    else O

lemma ruppertShiftNat_spec {O M : ℕ} {F : ℕ → ℕ → ℤ} {Fpos Fneg : ℕ → ℕ → ℕ}
    (hOM : 20 * M ≤ O)
    (hspec : ∀ ia jb, Fpos ia jb ≤ M ∧ Fneg ia jb ≤ M ∧ (Fpos ia jb : ℤ) - (Fneg ia jb : ℤ) = F ia jb)
    (r400 : ℕ) (hr : r400 < 400) (c220 : ℕ) (hc : c220 < 220) :
    ruppertShiftNat O Fpos Fneg r400 c220 ≤ O + 20 * M ∧
      (ruppertShiftNat O Fpos Fneg r400 c220 : ℤ) = (O : ℤ) + ruppertEntry400x220 F r400 c220 := by
  have hra : r400 / 20 < 20 := by omega
  have hrb : r400 % 20 < 20 := by omega
  dsimp only [ruppertShiftNat, ruppertEntry400x220]
  split_ifs with h1 h2 h2s h3 h3s
  · have hjb : c220 % 11 < 11 := Nat.mod_lt _ (by decide)
    obtain ⟨hfp, hfn, hdiff⟩ := hspec (r400 / 20 - c220 / 11) (r400 % 20 + 1 - c220 % 11)
    have hm : 2 * (c220 % 11) - (r400 % 20 + 1) ≤ 20 := by omega
    have hm_fp : (2 * (c220 % 11) - (r400 % 20 + 1)) * Fpos (r400 / 20 - c220 / 11)
        (r400 % 20 + 1 - c220 % 11) ≤ 20 * M := Nat.mul_le_mul hm hfp
    have hm_fn : (2 * (c220 % 11) - (r400 % 20 + 1)) * Fneg (r400 / 20 - c220 / 11)
        (r400 % 20 + 1 - c220 % 11) ≤ 20 * M := Nat.mul_le_mul hm hfn
    constructor
    · omega
    · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2s]
      push_cast; rw [← hdiff]; ring
  · have hjb : c220 % 11 < 11 := Nat.mod_lt _ (by decide)
    obtain ⟨hfp, hfn, hdiff⟩ := hspec (r400 / 20 - c220 / 11) (r400 % 20 + 1 - c220 % 11)
    have hm : (r400 % 20 + 1) - 2 * (c220 % 11) ≤ 20 := by omega
    have hm_fp : ((r400 % 20 + 1) - 2 * (c220 % 11)) * Fpos (r400 / 20 - c220 / 11)
        (r400 % 20 + 1 - c220 % 11) ≤ 20 * M := Nat.mul_le_mul hm hfp
    have hm_fn : ((r400 % 20 + 1) - 2 * (c220 % 11)) * Fneg (r400 / 20 - c220 / 11)
        (r400 % 20 + 1 - c220 % 11) ≤ 20 * M := Nat.mul_le_mul hm hfn
    have hle' : 2 * (c220 % 11) ≤ r400 % 20 + 1 := by omega
    constructor
    · omega
    · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle']
      push_cast; rw [← hdiff]; ring
  · exact ⟨by omega, by simp⟩
  · have hia : (c220 - 110) / 10 < 11 := by omega
    obtain ⟨hfp, hfn, hdiff⟩ :=
      hspec (r400 / 20 + 1 - (c220 - 110) / 10) (r400 % 20 - (c220 - 110) % 10)
    have hm : (r400 / 20 + 1) - 2 * ((c220 - 110) / 10) ≤ 20 := by omega
    have hm_fp : ((r400 / 20 + 1) - 2 * ((c220 - 110) / 10)) *
        Fpos (r400 / 20 + 1 - (c220 - 110) / 10) (r400 % 20 - (c220 - 110) % 10) ≤ 20 * M :=
      Nat.mul_le_mul hm hfp
    have hm_fn : ((r400 / 20 + 1) - 2 * ((c220 - 110) / 10)) *
        Fneg (r400 / 20 + 1 - (c220 - 110) / 10) (r400 % 20 - (c220 - 110) % 10) ≤ 20 * M :=
      Nat.mul_le_mul hm hfn
    constructor
    · omega
    · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3s]
      push_cast; rw [← hdiff]; ring
  · have hia : (c220 - 110) / 10 < 11 := by omega
    obtain ⟨hfp, hfn, hdiff⟩ :=
      hspec (r400 / 20 + 1 - (c220 - 110) / 10) (r400 % 20 - (c220 - 110) % 10)
    have hm : 2 * ((c220 - 110) / 10) - (r400 / 20 + 1) ≤ 20 := by omega
    have hm_fp : (2 * ((c220 - 110) / 10) - (r400 / 20 + 1)) *
        Fpos (r400 / 20 + 1 - (c220 - 110) / 10) (r400 % 20 - (c220 - 110) % 10) ≤ 20 * M :=
      Nat.mul_le_mul hm hfp
    have hm_fn : (2 * ((c220 - 110) / 10) - (r400 / 20 + 1)) *
        Fneg (r400 / 20 + 1 - (c220 - 110) / 10) (r400 % 20 - (c220 - 110) % 10) ≤ 20 * M :=
      Nat.mul_le_mul hm hfn
    have hle' : r400 / 20 + 1 ≤ 2 * ((c220 - 110) / 10) := by omega
    constructor
    · omega
    · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle']
      push_cast; rw [← hdiff]; ring
  · exact ⟨by omega, by simp⟩

def colIdx219To220 (c : ℕ) : ℕ :=
  if c < 107 then c else c + 1

def nzRowTo400 (r : ℕ) : ℕ :=
  if r < 378 then r + 1
  else r + 2

def n0Entry (r c : ℕ) : ℤ :=
  ruppertEntry400x220 sliceBF0Fn (nzRowTo400 r) (colIdx219To220 c)

def n1Entry (r c : ℕ) : ℤ :=
  ruppertEntry400x220 sliceBF1Fn (nzRowTo400 r) (colIdx219To220 c)

def n0ShiftNat (r c : ℕ) : ℕ :=
  ruppertShiftNat 131072 sliceBF0PosFn sliceBF0NegFn (nzRowTo400 r) (colIdx219To220 c)

def n1ShiftNat (r c : ℕ) : ℕ :=
  ruppertShiftNat 1024 sliceBF1PosFn sliceBF1NegFn (nzRowTo400 r) (colIdx219To220 c)

lemma nzRowTo400_lt (r : ℕ) (hr : r < 396) : nzRowTo400 r < 400 := by
  unfold nzRowTo400; split_ifs <;> omega

lemma colIdx219To220_lt (c : ℕ) (hc : c < 219) : colIdx219To220 c < 220 := by
  unfold colIdx219To220; split_ifs <;> omega

lemma n0ShiftNat_spec (r : ℕ) (hr : r < 396) (c : ℕ) (hc : c < 219) :
    n0ShiftNat r c ≤ 256752 ∧ (n0ShiftNat r c : ℤ) = 131072 + n0Entry r c := by
  have h := ruppertShiftNat_spec (by decide : 20 * 6284 ≤ 131072) sliceBF0_split_spec
    (nzRowTo400 r) (nzRowTo400_lt r hr) (colIdx219To220 c) (colIdx219To220_lt c hc)
  exact ⟨h.1, h.2⟩

lemma n1ShiftNat_spec (r : ℕ) (hr : r < 396) (c : ℕ) (hc : c < 219) :
    n1ShiftNat r c ≤ 1984 ∧ (n1ShiftNat r c : ℤ) = 1024 + n1Entry r c := by
  have h := ruppertShiftNat_spec (by decide : 20 * 48 ≤ 1024) sliceBF1_split_spec
    (nzRowTo400 r) (nzRowTo400_lt r hr) (colIdx219To220 c) (colIdx219To220_lt c hc)
  exact ⟨h.1, h.2⟩

lemma n0Entry_abs_le (r : ℕ) (hr : r < 396) (c : ℕ) (hc : c < 219) :
    |n0Entry r c| ≤ 131072 := by
  obtain ⟨hle, heq⟩ := n0ShiftNat_spec r hr c hc
  have hnn : (0 : ℤ) ≤ (n0ShiftNat r c : ℤ) := Nat.cast_nonneg _
  have hup : (n0ShiftNat r c : ℤ) ≤ 256752 := by exact_mod_cast hle
  rw [abs_le]; constructor <;> linarith

private def k0PosRow_0 : List (ℕ × ℕ) := [pNN 0 640, pNN 1 960, pNN 2 1125, pNN 40 405]
private def k0PosRow_1 : List (ℕ × ℕ) := [pNN 0 43360, pNN 1 26880, pNN 2 24000, pNN 3 28125, pNN 41 10125, pNN 59 2592, pNN 79 3645]
private def k0PosRow_2 : List (ℕ × ℕ) := [pNN 317 0x39387, pNN 355 0x14997, pNN 356 0x2bf20, pNN 357 0x69780, pNN 358 0x5795e0, pNN 392 30375, pNN 393 0x2e950, pNN 395 0x859e0]
private def k0PosRow_3 : List (ℕ × ℕ) := [pNN 379 0xaa7fbf8c20, pNN 381 0xeeae02420, pNN 384 0x99a30e00, pNN 391 0x33365a000, pNN 395 0x98a4546000]
private def k0PosRow_4 : List (ℕ × ℕ) := [pNN 379 0x67f3339338, pNN 381 0x627209310, pNN 390 0x733a4a800, pNN 393 0x4fdfbc500, pNN 395 0x1895aa51c00]
private def k0PosRow_5 : List (ℕ × ℕ) := [pNN 238 0x4ec00, pNN 318 0x245400]
private def k0PosRow_6 : List (ℕ × ℕ) := [pNN 297 0x324a9a7, pNN 317 0x80befc0, pNN 335 0x121adb7, pNN 356 0x9a7ec80, pNN 357 0x14b34160, pNN 358 0x15b093f60, pNN 373 0x6848c7, pNN 374 0xde7920, pNN 393 0x7a3d3cc, pNN 395 0x202e47d0]
private def k0PosRow_7 : List (ℕ × ℕ) := [pNN 0 0x125fbba0, pNN 1 0x1221ae00, pNN 2 0x9ef9440, pNN 3 0x4260300, pNN 4 0x405f7e0, pNN 5 0x324a9a7, pNN 42 0x7b98a0, pNN 43 0x121adb7, pNN 59 0xb5e4e0, pNN 60 0x433c80, pNN 81 0x6848c7, pNN 99 0x3564c0, pNN 119 0x258ad7]
private def k0PosRow_8 : List (ℕ × ℕ) := [pNN 0 0xe60140, pNN 1 0x924c30, pNN 2 0x5cf400, pNN 3 0x3b47b0, pNN 4 0x2592c0, pNN 5 0x17ca30, pNN 6 0xfa980, pNN 7 0x913b0, pNN 8 0x66840, pNN 9 0x4ce30, pNN 11 0x4ce30, pNN 14 0xe6a90, pNN 16 0x39aa4, pNN 17 0x21098a]
private def k0PosRow_9 : List (ℕ × ℕ) := [pNN 20 0x1a848890, pNN 79 0x8a54b70, pNN 119 0x4b087f0, pNN 159 0x2a7c770, pNN 199 0x202fbf0, pNN 239 0x202fbf0]
private def k0PosRow_10 : List (ℕ × ℕ) := [pNN 20 0xd18579e0, pNN 21 0x976e4500, pNN 22 0x6e3d2160, pNN 23 0x32360100, pNN 24 0x2435b6e0, pNN 25 0x54dde49d, pNN 63 0x1e8d524d, pNN 79 0x232a2740, pNN 80 0x6ac980, pNN 81 0xfa48440, pNN 99 0x1806f00, pNN 101 0xaffacfd, pNN 119 0xb434080, pNN 139 0x3f5a4ad]
private def k0PosRow_11 : List (ℕ × ℕ) := [pNN 0 0x50bd500, pNN 1 0x3364f80, pNN 2 0x20a1b00, pNN 3 0x14c4780, pNN 4 0xd4f100, pNN 5 0x837780, pNN 6 0x584700, pNN 7 0x378780, pNN 8 0x19a100, pNN 9 0x267180, pNN 12 0x39aa40, pNN 14 0x4814d0, pNN 15 0x40df88, pNN 17 0x1ebf472]
private def k0PosRow_12 : List (ℕ × ℕ) := [pNN 0 0xbe76740, pNN 1 0x791bf80, pNN 2 0x4d17740, pNN 3 0x30f2880, pNN 4 0x1f26b40, pNN 5 0x13f6980, pNN 6 0xc53340, pNN 7 0x846a80, pNN 8 0x534b40, pNN 9 0x267180, pNN 10 0x39aa40, pNN 13 0x567f60, pNN 15 0x6c1f38, pNN 16 0x614f4c, pNN 18 0x2e1eeab]
private def k0PosRow_13 : List (ℕ × ℕ) := [pNN 0 0x259da100, pNN 1 0x1e510180, pNN 59 0x8127900, pNN 99 0x4654b00, pNN 139 0x2429d00, pNN 179 0xb71b00, pNN 259 0x47868c0, pNN 279 0xb2d05e0, pNN 299 0x177825f0, pNN 319 0x24525318, pNN 339 0x27651b1c, pNN 359 0x37e11d6]
private def k0PosRow_14 : List (ℕ × ℕ) := [pNN 0 0x47b5f5440, pNN 1 0x39d86fd80, pNN 59 0xf59025c0, pNN 99 0x855a41c0, pNN 139 0x497319c0, pNN 179 0x2eaba1c0, pNN 219 0x283baec0]
private def k0PosRow_15 : List (ℕ × ℕ) := [pNN 318 0x3dcb7b9900, pNN 357 0x1289d847800, pNN 358 0x5029331fc00, pNN 360 0xb9416304b4d90, pNN 362 0x1231009687440, pNN 364 0x1cda468b9100, pNN 366 0x3062fa48c00, pNN 368 0x6c06a5d800, pNN 370 0x2402374800, pNN 372 0x2402374800, pNN 374 0x4693b40800, pNN 379 0x4373d0bcdb31cc, pNN 381 0x28476b7e6a618, pNN 389 0x9e88bd9a800, pNN 392 0x514b1fe36000, pNN 393 0x479803aaf900]
private def k0PosRow_16 : List (ℕ × ℕ) := [pNN 318 0x28383c2e800, pNN 357 0xc10dedac000, pNN 358 0x33d10e2fe000, pNN 359 0x4292c928b70da88, pNN 361 0x686a3d84dc7d20, pNN 363 0xa3e199ca0e080, pNN 365 0x10248e5063200, pNN 367 0x1a0599f30800, pNN 369 0x2d02c51a000, pNN 372 0x12011ba4000, pNN 374 0x2bee3934000, pNN 378 0x1ff6efb37a939ad9, pNN 380 0x1a15ca6a9e67d88, pNN 382 0x7f80bc33f2a40, pNN 391 0x36b3137f5d800, pNN 395 0x75c39fc9f35800]
private def k0PosRow_17 : List (ℕ × ℕ) := [pNN 360 0x1050999cc2738d0, pNN 362 0x199b4007923140, pNN 364 0x285b63c8f7d00, pNN 366 0x410e00df9400, pNN 368 0x7086ecc1000, pNN 371 0x2d02c51a000, pNN 373 0x6dd38f02000, pNN 375 0x12194e482000, pNN 379 0x5f47c481c6d0abc, pNN 381 0x390f17f386e1f8, pNN 389 0xd8282f4f0800, pNN 392 0x712e07b22e000, pNN 393 0x60abb38495800]
private def k0PosRow_18 : List (ℕ × ℕ) := [pNN 0 0x3582025f6720, pNN 1 0x2c7a45af9100, pNN 2 0x17c7c9196740, pNN 3 0x102caf02c600, pNN 4 0xa375bac5660, pNN 5 0x33460f74300, pNN 6 0x31ba03f3fe0, pNN 7 0x26d953169e7, pNN 42 0xea2e6de020, pNN 44 0x5f79a130a0, pNN 45 0xdfc511c9f7, pNN 59 0x921f540f60, pNN 60 0xd0d6cca900, pNN 62 0x33f03f1c80, pNN 83 0x508ea00107, pNN 99 0x445119bdc0, pNN 100 0x1db2531180, pNN 101 0x293ec8b4c0, pNN 121 0x1d00251f17, pNN 139 0x1db2531180, pNN 159 0xa70b13427]
private def k0PosRow_19 : List (ℕ × ℕ) := [pNN 18 0x3db3171f3693, pNN 38 0x144f7e74ec26, pNN 58 0x6294c087b10, pNN 78 0x1ae03c29aa4, pNN 98 0x60e4047dc0, pNN 118 0xeecdc4240, pNN 257 0x120642000, pNN 277 0x240c84000, pNN 297 0x5a1f4a000, pNN 317 0xcc46ec000, pNN 356 0x11cc946000, pNN 357 0x1e5f064000, pNN 358 0x1ab66d35000, pNN 393 0x9416be000, pNN 395 0x45f22e6000]
private def k0PosRow_20 : List (ℕ × ℕ) := [pNN 17 0x14bf0d328a08, pNN 37 0x87d6541df30, pNN 57 0x3605e386d20, pNN 77 0x1696e3bb2c0, pNN 97 0x8a4c83e880, pNN 117 0x3dc8733b00, pNN 137 0x14e9429200, pNN 157 0xb67f5c400, pNN 177 0x288e14800, pNN 197 0x288e14800, pNN 237 0xd84b1800, pNN 277 0xd84b1800, pNN 278 0x1741377000, pNN 297 0x120642000, pNN 298 0x37332a2000, pNN 317 0x319135800, pNN 318 0x23cd1d8800, pNN 356 0x40e354000, pNN 357 0x736aa1800, pNN 358 0x108a30a3000, pNN 393 0x21bde4000, pNN 395 0x1036b5a000]
private def k0PosRow_21 : List (ℕ × ℕ) := [pNN 17 0x5611a1f5d378, pNN 37 0x22bd5df439d0, pNN 57 0xe27ee0c58e0, pNN 77 0x5ac23690940, pNN 97 0x2574b90ef80, pNN 117 0xeac682ad00, pNN 137 0x64c0faee00, pNN 157 0x24c0c29400, pNN 177 0x11be28f800, pNN 197 0x511c29000, pNN 217 0x3612c6000, pNN 278 0x78d5615000, pNN 298 0x14f546be000, pNN 318 0x10ea66c3800, pNN 358 0x97bb3b3000, pNN 375 0x931458000]
private def k0PosRow_22 : List (ℕ × ℕ) := [pNN 14 0x2b3fb0, pNN 17 0x121d3af, pNN 20 0xe60140, pNN 21 0x924c30, pNN 22 0x5cf400, pNN 23 0x3b47b0, pNN 24 0x2592c0, pNN 25 0x17ca30, pNN 26 0xfa980, pNN 27 0x913b0, pNN 28 0x66840, pNN 29 0x4ce30, pNN 31 0x4ce30, pNN 34 0xe6a90, pNN 36 0x39aa4, pNN 37 0x21098a]
private def k0PosRow_23 : List (ℕ × ℕ) := [pNN 20 0x13df66400, pNN 21 0x7c4d40230, pNN 59 0xf681b430, pNN 79 0x13fc1db40, pNN 80 0x2886d19d0, pNN 119 0x87c33fc0, pNN 120 0x15fb7d350, pNN 159 0x3ae6bc40, pNN 160 0xc7276dd0, pNN 199 0x486b6dc0, pNN 200 0x96dfcf50, pNN 240 0x96dfcf50, pNN 279 0x2f25f0c90, pNN 299 0xebbdb3ed0, pNN 319 0x2f9718a47c, pNN 339 0x7465aa7038, pNN 359 0xdf410df491, pNN 378 0x136b305bc8f]
private def k0PosRow_24 : List (ℕ × ℕ) := [pNN 15 0x2490f54, pNN 17 0x6ce43db, pNN 18 0x2418d29, pNN 20 0x50bd500, pNN 21 0x3364f80, pNN 22 0x20a1b00, pNN 23 0x14c4780, pNN 24 0xd4f100, pNN 25 0x837780, pNN 26 0x584700, pNN 27 0x378780, pNN 28 0x19a100, pNN 29 0x267180, pNN 32 0x39aa40, pNN 34 0x4814d0, pNN 35 0x40df88, pNN 37 0x1ebf472]
private def k0PosRow_25 : List (ℕ × ℕ) := [pNN 9 0xef340, pNN 13 0xe1dad0, pNN 15 0xae324c, pNN 16 0x46bad28, pNN 18 0x11bc3887, pNN 20 0xbe76740, pNN 21 0x791bf80, pNN 22 0x4d17740, pNN 23 0x30f2880, pNN 24 0x1f26b40, pNN 25 0x13f6980, pNN 26 0xc53340, pNN 27 0x846a80, pNN 28 0x534b40, pNN 29 0x267180, pNN 30 0x39aa40, pNN 33 0x567f60, pNN 35 0x6c1f38, pNN 36 0x614f4c, pNN 38 0x2e1eeab]
private def k0PosRow_26 : List (ℕ × ℕ) := [pNN 0 0x49c7d8d680, pNN 1 0x53b4f00ac0, pNN 2 0x1aa5325180, pNN 59 0xa8e612280, pNN 60 0x7183c5900, pNN 99 0x8edc47200, pNN 100 0x3dd06eb00, pNN 139 0x43edfbf00, pNN 140 0x1fc8bfd00, pNN 179 0x4d3f6400, pNN 180 0xa0eebb00, pNN 260 0x3edd410c0, pNN 280 0x9d29229e0, pNN 300 0x14a09957f0, pNN 320 0x1fec5b0818, pNN 340 0x229fdcd39c, pNN 360 0x311cdad16]
private def k0PosRow_27 : List (ℕ × ℕ) := [pNN 1 0x747e1915c0, pNN 2 0x10f268c4480, pNN 20 0x83ca7f8f00, pNN 60 0x47f13b0f40, pNN 79 0x177575cc40, pNN 100 0x2711714340, pNN 119 0xc6d400640, pNN 140 0x1584b88b40, pNN 159 0x8fb151040, pNN 180 0xdac486340, pNN 199 0xaa7ce7b40, pNN 220 0xbc97c3240, pNN 279 0x50bdc5f1d0, pNN 299 0x17058692250, pNN 319 0x45503a21e4c, pNN 339 0x9ca38c73c68, pNN 359 0x10d6444f10ed, pNN 378 0x126344faf3cf]
private def k0PosRow_28 : List (ℕ × ℕ) := [pNN 16 0xce90b7e79520, pNN 18 0xa2b168d82bf99, pNN 36 0x536014b08ac0, pNN 38 0x304348210f1b8, pNN 56 0x21f96e840880, pNN 58 0xd5b5004f9f58, pNN 76 0xd9d21c8e300, pNN 78 0x35870aef6430, pNN 96 0x59e4ef57200, pNN 98 0xb2d7066a140, pNN 116 0x23376066c00, pNN 118 0x19de63e0f00, pNN 136 0xf1cf270800, pNN 156 0x5835063000, pNN 176 0x2a952f2000, pNN 196 0xc2a9fc000, pNN 216 0x81c6a8000, pNN 277 0x9e9d78000, pNN 297 0x3277ec0000, pNN 317 0xb826558000, pNN 356 0xcf47f70000, pNN 357 0x1a181978000, pNN 358 0x113b16962000, pNN 393 0x8cd3324000, pNN 395 0x2a297cc0000]
private def k0PosRow_29 : List (ℕ × ℕ) := [pNN 17 0x9f02b8fef98e0, pNN 37 0x3516bd5167020, pNN 57 0x111250eea2a00, pNN 77 0x50262315a380, pNN 97 0x1568a0ca6200, pNN 117 0x3428bbdda00, pNN 118 0x23fbc75500, pNN 256 0x288e148000, pNN 276 0x511c290000, pNN 278 0x2476f218000, pNN 296 0xcac6668000, pNN 298 0x1c24e56e2000, pNN 316 0x1cb9f930000, pNN 318 0x24111386b800, pNN 336 0x42bf2c68000, pNN 375 0xf48bf160000]
private def k0PosRow_30 : List (ℕ × ℕ) := [pNN 16 0xf8f49e5e7860, pNN 18 0x1051aedb3b13e3, pNN 36 0x65e0bf167640, pNN 38 0x4f63abd7fc108, pNN 56 0x28846aa51d80, pNN 58 0x16782210571c8, pNN 76 0x10f12acc6100, pNN 78 0x5b4028cdcad0, pNN 96 0x67b962ee600, pNN 98 0x135b57f0f1c0, pNN 116 0x2e56566c400, pNN 118 0x2ad0b689100, pNN 136 0xfaef1ed800, pNN 156 0x88df853000, pNN 176 0x1e6a8f6000, pNN 196 0x1e6a8f6000, pNN 236 0xa23852000, pNN 276 0xa23852000, pNN 296 0xd84b18000, pNN 316 0x252ce82000, pNN 336 0x511c290000, pNN 375 0x1469a5a0000]
private def k0PosRow_31 : List (ℕ × ℕ) := [pNN 0 0x2f7239fea800, pNN 21 0x27c55b944100, pNN 22 0xae1d1561900, pNN 23 0x8cef7762400, pNN 59 0x20ef4ab02800, pNN 80 0xa95a5dfcb00, pNN 81 0x25186349700, pNN 99 0xb978b012b00, pNN 120 0x6f3c20c3700, pNN 121 0x15012894f00, pNN 139 0x722af98f700, pNN 160 0x57335ae6700, pNN 161 0xfe99add700, pNN 179 0x5012614bf00, pNN 200 0x4f900653300, pNN 201 0xfe99add700, pNN 280 0x171f7509c6c0, pNN 300 0x5ac04736e2c0, pNN 320 0xe7e99c094750, pNN 340 0x19addc0a995e0, pNN 360 0x196f73df3ceac, pNN 361 0x1914b3980608, pNN 380 0x9dcde88b7e74]
private def k0PosRow_32 : List (ℕ × ℕ) := [pNN 0 0x7b04f1085c200, pNN 1 0x6a8be351c62c0, pNN 2 0x3af7735f62200, pNN 3 0x24c0024f888c0, pNN 4 0x16c3363310700, pNN 5 0x95beca93aac0, pNN 6 0x73189c60d100, pNN 7 0x35f1854ff400, pNN 8 0x116269d47b00, pNN 9 0x9c9445caa00, pNN 14 0x4ebe9daf1590, pNN 17 0x2d3bf3f99717a, pNN 34 0x15c01bd75140, pNN 37 0x91c20fe84244, pNN 42 0x2206ff2eb800, pNN 44 0x12e567e6f500, pNN 45 0xbf6d77aa740, pNN 46 0x7e06f37da00, pNN 47 0x4909d8c0140, pNN 48 0x338e7ae1f00, pNN 49 0x26aadc29740, pNN 51 0x26aadc29740, pNN 54 0x7400947c5c0, pNN 56 0x1d00251f170, pNN 57 0x109d6a99cfd8, pNN 59 0x1fd9347e8d00, pNN 60 0x2539b01c32c0, pNN 62 0x11e33dbc50c0, pNN 80 0x4944925f800, pNN 100 0x67086dd64c0]
private def k0PosRow_33 : List (ℕ × ℕ) := [pNN 0 0x39f1aadf04000, pNN 1 0x14438126da800, pNN 3 0xa9f570abf800, pNN 4 0x65bd6c49cc00, pNN 21 0x105f2a3d53300, pNN 42 0x24a05a2f0c00, pNN 59 0xd0c810c2f000, pNN 80 0x63ae3d6f7d00, pNN 99 0x31340d709500, pNN 101 0xc1aa7ce5400, pNN 120 0x327a275ff900, pNN 139 0x2e639e173100, pNN 141 0x7b0e8b7d400, pNN 160 0x2a2e72a0c100, pNN 179 0x21453a9fa100, pNN 180 0x32eb892b000, pNN 181 0x6a155dc4400, pNN 200 0x2575f1e94d00, pNN 280 0x974076b0cf40, pNN 300 0x225109650bf40, pNN 320 0x4ef5df46eed30, pNN 340 0x6fb0cee107820, pNN 360 0xfbdedab08334, pNN 361 0x1c26376789338, pNN 380 0x5e019d0e7762c]
private def k0PosRow_34 : List (ℕ × ℕ) := [pNN 2 0x3d268c8686300, pNN 3 0x96853eba1800, pNN 4 0x5a8c5223d000, pNN 20 0x3290a0aef3000, pNN 42 0x2098ea5ed000, pNN 60 0xd877fcd6cc00, pNN 79 0xf0d84f178400, pNN 100 0x75e5d3ed8800, pNN 101 0xa0e84b0d000, pNN 119 0x7a05b4cc6800, pNN 140 0x292657a61c00, pNN 141 0x32eb892b000, pNN 159 0x29e019489400, pNN 199 0x374bc6f4b200, pNN 221 0x13e40194cc00, pNN 241 0x31ba03f3fe00, pNN 261 0x686d084d2f00, pNN 279 0x3006690490260, pNN 281 0xa19c8cd8f980, pNN 299 0xd6318c0713c90, pNN 301 0xaf494def45c0, pNN 319 0x211224ddd443d0, pNN 321 0xf8a213c3f60, pNN 339 0x24acda42619cc8, pNN 340 0x5113e472058a0, pNN 360 0x25b4cacb5d13c4, pNN 379 0x7d6f0b5cb7894c]
private def k0PosRow_35 : List (ℕ × ℕ) := [pNN 0 0x2d558f9f800000, pNN 1 0x284a1301674e00, pNN 2 0x16424ccffe7d00, pNN 3 0xd90909b6ada00, pNN 4 0x8633515922100, pNN 5 0x371265d692600, pNN 6 0x2757eae0f7900, pNN 7 0x1432eea968400, pNN 8 0x54eeddcab900, pNN 9 0x20b342166a00, pNN 14 0x647eb98666d0, pNN 15 0x277e74ec73490, pNN 17 0xbfb41303c7332, pNN 18 0x91103b7668f53, pNN 35 0x1263c234b6eb0, pNN 37 0x36c35b6e75594, pNN 38 0x1227573cb625c, pNN 42 0xbf465c5fd400, pNN 44 0x6b175c7b3c00, pNN 45 0x421dd41aa200, pNN 46 0x2c655b97e400, pNN 47 0x1bed2d3a6200, pNN 48 0xce39eb87c00, pNN 49 0x13556e14ba00, pNN 52 0x1d00251f1700, pNN 54 0x24402e66dcc0, pNN 55 0x20a029c2f9e0, pNN 57 0xf7693cb13c38, pNN 59 0xb3025f9cb400, pNN 60 0xd15817a88e00, pNN 62 0x6443c8e46e00, pNN 80 0x19aaf3f0c000, pNN 100 0x2418670a8e00]
private def k0PosRow_36 : List (ℕ × ℕ) := [pNN 0 0x48f90c517a9000, pNN 1 0x3ae54a44998a00, pNN 2 0x20b3aed889fc00, pNN 3 0x15baa5128b1a00, pNN 4 0xe035eb3111700, pNN 5 0x5a55ad142aa00, pNN 6 0x4d991e4dcbf00, pNN 7 0x21cddd4fb2400, pNN 8 0x10fd35b3dbf00, pNN 9 0x7254d9fc2600, pNN 13 0xdf024cdd4c20, pNN 15 0x11f8595f60370, pNN 16 0x92f2916e08b58, pNN 18 0x26cf3fc9cf5815, pNN 29 0x784c740f300, pNN 33 0x7195e6b9c4c0, pNN 35 0x579b1acdead0, pNN 36 0x23922d8822360, pNN 38 0x8eb576abbd6e4, pNN 42 0x1c447aa77a300, pNN 44 0xfaa9763b1300, pNN 45 0xa0a30ab8da00, pNN 46 0x632cbe27f300, pNN 47 0x42980963d600, pNN 48 0x29e3c3d79300, pNN 49 0x13556e14ba00, pNN 50 0x1d00251f1700, pNN 53 0x2b8037aea280, pNN 55 0x3660459a4b20, pNN 56 0x30f03ea476d0, pNN 58 0x1731ddb09da54, pNN 59 0x1a6c287501500, pNN 60 0x1ed4b744e4e00, pNN 62 0xec511b635200, pNN 80 0x3c7f42674000, pNN 100 0x5512f5613200]
private def k0PosRow_37 : List (ℕ × ℕ) := [pNN 0 0x5b641528f800, pNN 1 0x54cf4fbf42300, pNN 2 0x6643b1047d8c0, pNN 20 0x9a57baa36a00, pNN 23 0x1aa0ae137400, pNN 42 0xe5d5c2098ac0, pNN 60 0x13dea744b1700, pNN 81 0x1c0e948a200, pNN 82 0x8592595d34c0, pNN 99 0x1698d84bb400, pNN 100 0x89cf9e589100, pNN 122 0x4873a1eb6ec0, pNN 139 0xd9a71822800, pNN 140 0x40397a165f00, pNN 159 0x49cf0258500, pNN 162 0x29064342e4c0, pNN 180 0x255ac9a02500, pNN 202 0x1f1442787ec0, pNN 242 0x1f1442787ec0, pNN 279 0x6cb7fda48c070, pNN 281 0xaa504d8a12c0, pNN 299 0x3ad6d0cd711560, pNN 301 0x3539183b25dc0, pNN 319 0x12707202c252be8, pNN 321 0xa793285255a90, pNN 339 0x43f7aa73b696c98, pNN 341 0x19372321293c60, pNN 359 0xc74444babc825dd, pNN 361 0x2fafa71e77569c, pNN 378 0x1d99b343faa4fb5c, pNN 380 0x4154d9ad915754]
private def k0PosRow_38 : List (ℕ × ℕ) := [pNN 2 0x3b08b91feb700, pNN 3 0x218c8d1065400, pNN 4 0x129a14f712800, pNN 20 0xb2274b0683000, pNN 22 0x2112766f8cf00, pNN 60 0x1aaea4c8ef700, pNN 62 0x1a589760d5b00, pNN 79 0x39c83d9b5a700, pNN 100 0x13915b0611700, pNN 101 0x1217f5dc4000, pNN 102 0xe4ea33a60b00, pNN 119 0x1f2d0e8412f00, pNN 140 0xc199555e4b00, pNN 142 0x7e15a94feb00, pNN 159 0xc070c6686300, pNN 180 0x3bfa1890b700, pNN 182 0x501d78258b00, pNN 199 0x7580db545200, pNN 222 0x451093b66f00, pNN 241 0x147173672700, pNN 261 0xcf31bb234d00, pNN 279 0x211a7cae230850, pNN 281 0x3caa2d445f840, pNN 299 0xeea70fa8d89390, pNN 301 0xc47d3dd7a9e00, pNN 319 0x418acee7b0c7398, pNN 321 0x1f0a7cab461670, pNN 339 0xd78e4520e921dd0, pNN 341 0x3ecc601c3d0b30, pNN 359 0x234bafb0a09e475f, pNN 361 0x60f5eed85e70f4, pNN 378 0x496247e2ebdc3031, pNN 380 0x53ed70cce836f8]
private def k0PosRow_39_c0 : List (ℕ × ℕ) := [pNN 0 0xde9694fc205522c5abe423dbed31ad89668be495be1c705752d7bb2ba65998d82b8ee8584a253ab6e8ca9ef6f452ab922ff20cdfb82d8cfd54bf800, pNN 1 0xcfd9e752529efd20960c628ff6d56e5cc18983ce95ad590867be2e09e5ef3e2f1c60074c5dee1ae8a86b0ae5ae13d8017781526864305a606cfc000, pNN 2 0x3deaf0661dab58d3ae47d763b81d78a9db740dd4239ca968058d0dddfde47ec94d0d8bcbfd6318be4cfe8a0098cb14ef124d7db186ade8979424a00, pNN 3 0x18db0de74dda59042c2a0066f2b3ef4166f426afd6a4dcb5ac836534965a3ff1a3c781d3a37db5a9619af6fcc25a674a3e2a2ea2054e223ff742400, pNN 4 0x2f7bf9889e983dfc089ea1fc72025cea5c06e9e13e0a7d8db0a5f70edeedb081267ef0029766f2aadfc1aa15a8d0a98690f1949d3696efb0c530000, pNN 5 0x249828202781552d16f4c9bf54c2bf589ca11fdfb79f734cfc3184959f88b760c4c346848252030733b3576d5dea3e57f79d02704cafccd25b34400, pNN 6 0x308975c61c1406314b4a228098b8d9fdc21bef3b217ae6bbeaa333e013c106c513ec10b1ef351b0d73736a67c4e9d0a7c4dc6505a2cadca5f71000, pNN 8 0x4845a94a61a376eca787dccb6f63834746a536cc5f3f83d4ef6d6cf490efb29615df56ff3d73d214f81d765f2fae2bcea3e2c1d7ad5e4a4b024000, pNN 9 0x6bd8c75a04aac0f4e6a01962690a4d85661962be940a74cbd6a963be52be072821f828448d76fb9b2f60d69bf949fb60080dc18a5cafd62820fc00, pNN 15 0xbc0999232a5b1812d889c5c0e5df6f10c02670645a6b23c509f4684152d898d4be0f362a56577a670a527bd7af4c5b7a22613a53f29cecf72b1cf610, pNN 17 0x4e2e8ad38a14912591d120353d5aa07e750697fdfae14d581cdde9e23a0c33b80ecb8a711894f7946998a4c389d1d1139e460a0981c11d6ccac25b2d6c, pNN 26 0x18b7518f1230aa29553f2be4f207ab67569d06a56574a1e422eff1963ec1a72b5b206a0205c6e89513085c2d58f2ecc30d76c28e70405808194800, pNN 35 0x4b07c42a2527657086b4d630db36a4381bed87484a446369b51754af8e20ec9744f011764a5758da635e5678e4d4967d90e4742d99c8b670bb87b360, pNN 37 0x1cc9a2b1e71051f52a7a6cc5bc0d32c224ac37ef15e6a03f43603cb058e27793d71fa6f01ffdf3ac416df5336f761dc91a9be1a5942b2bb8f25d147d38, pNN 42 0x9493928e16ae1ff79e15c7f5253c2259eee123ba176513982a16a6ba6d4cda1de4c6ff4adaf373d8adefca3695f26eade5f9ed8bd28e8b47ad000, pNN 55 0x1d98fa88e360cf9c98924c6d2690d0e517562c5cfe03a2d58d1012cb5252ca34ec8b3a84778e553033a9ee51bad1630ad435a04979be31f9c64590c0, pNN 57 0xa825370bda71fdec1fbb229d9dbbd685b5ba739d770350a1e05f1498649c72f284f2638324e6326aa0ea169c9c89b18d1b0883c7a12c995f8aa383f00, pNN 62 0xf1155e72e7ba958e74ebb7c469db9ba870726a6eff6f993430701c3a525ecf4615c220ead5e0cb396834e1a8baaf44cf83227be0e910d64af1000, pNN 64 0x1a8baef4eb048961e338c1012ab783d0958ffd038e0e0150efcaea1bd5cd5932fa46a6f9955648cb52f8685a59bc8f0179b3b26db3672df1e0000, pNN 75 0xbc6abcd9a01e6015bba4a29fab2362690f0060cd161fac48ae48b18fb1d579ffbeea0ad00954815adda31e13adcb4af3f794b9367e4a707866d2280, pNN 77 0x3d72c71d86f982d354e197f46cfaf61eb528252b65ec019e4781aadb31e67ac2ae01af60d89c4b20ee12e797071fab5d67c473544ad816213b396ba80, pNN 79 0x7f1570ffc93a45917972d850998105cc46d55febd0a78de2a186623895fc8f8559ab573cb87f6eab928a79dc837886d4e2dbeedc26d64aff174c00, pNN 82 0xed94ec1dfdff05d639fe4e8dbf090f4eb33a03de2a2a1affcf4333116c039086290df19506a1e74f60da2bde16e3f1e63464e51c4bc978e2b000, pNN 95 0x48d40b49641f749e20585e8e0f22ffa210a4a828033940170b84156dc49f0d81ee387c55d96794b6444b34a5c46ec12d61a5b44917fb41de2a06900, pNN 97 0x1600aa192b81648f95ab34935e83e57458119ada5a20c805b96562fc08af80eb1efcd243e527f6633c85ae42cae243bafb8a930b5e603ab5c74cbbcc0, pNN 100 0x2e5a267222e564da4d59940f57cd617bdbd2445b74b1db7cc93e2e6af3d2dc91d7cc596c60b455f2c0087314eabc389fdbbfb612c412617db55000, pNN 101 0xabe852ffb1308c1142edcfac310dc6baf103efb18086618a8faff12e4946209949be5fa38541ca1410ae289dad230f62799af9fd43ca5454c000, pNN 115 0x1d89f908110aa9bd4baaf46ca3e659afd2bc839cfa3a990f03be3444b7eb62e19f4e9834ddfa868f7befcef777b30466ba140ef36118e49baaba200, pNN 117 0x805d1479c5abc76595020257d1fa9c7c629d12e317195518d747a31d610a3da3952efc7c45bf8d29b8a6088a15136e32546b9cc97ec1c4ac848d7d80, pNN 121 0x83126e6dbc6315e3ca0e2692761291e1286564f29b14d05ddaecdc78cb4a3ae6ba5f3c5e80aeb2de25723f978eec0ba5d706db86b0fc8390a000, pNN 122 0x3121e697b6bc56fc5d5303f0d6687fb06765ab43a8ae662b39e69b26948b7dfcbe57f54dbb798014679151d17eeb15305057fcec64ccfdb4b000, pNN 135 0xaef0a5ce27864196e6e3efac4104bc860f7e7ccaa7e96461555116cb6f383d7d77e647a7d645e1800ba01f2328226ab12268274dfb088855a39c00, pNN 137 0x2bf994bbda4abcfe6a95db31549d7d05acf8c9e1c215e3f8cf2b0314c9671487118d16052048230ad6d15204f816099aa3e2fe24b40888d66c6af000, pNN 140 0x2d58f66d136cfd5e41b06a79cb057a9664f35cc13e590f49ea1ddcc7cf68e3bd6160140333f100b4ee7c90b7e429059dcfa15d4ef9442693f7800, pNN 141 0x1bad2bf7cd4865652a2d5719e1f9dac6cf4447cfaaf502949daf6e6c050f48fb7dfb4e034715c3b475a974fb65419014fe2d54985aaa7c24a4000, pNN 142 0x5761103589ba9defcbfd97f8c849b8ea8682cdfe786d5defa7bd3bef1e28ecb1a82227de824e2df9bc774dba6c300a28d47e9c8fb418ae96000, pNN 155 0x4c7afae4b81a748b2dac3169e3674e30b4186f13cb60cbbbbb333519f23db8c7d2f4b47bd389d36a4cd18caba170a69d48f0b3b7781c7206be8800, pNN 157 0x1089ccca5f4839dfe5ff444d2914f8975f315999130630a1f5b6bb245a614c3e71b1eccbe7e538a02a38d7ed0d59b0be4019cc08702a7c7ddb5cfc00, pNN 159 0x14549e67a3b2bdc510316f3d7ff3ab0877c9aaa3f4650efd59021a7de754cdd01a97e72fed58944e2e30ce856cc4dd7f081ec09397b90734d7cc00, pNN 162 0x2bd0368f590eea7e3940ea0e08358dd4e500bae7e3b324210d3461548ee18a7aa2a9abb0f248dab2958194772127bca67255e2ab3f3c70f43000]
private def k0PosRow_39_c1 : List (ℕ × ℕ) := [pNN 175 0x1821e84cebc48f9b85c107e0d5cbb7993314e389afb5351331836755add57663888e0d416742bb8e8e64597f629a1076b6ac99fc870654c68c3000, pNN 177 0x50d5b5d2b5712820a14c64bd7f5b3fdefb9dc10af7cab8151209164915619e3067e34286586b5fb57f8320c4e2f33045693430f5a6d8ffc8a9b1400, pNN 179 0x2ecba468d403907c21326c0c7f9a15ae449c23ab0fa770786749382b7afe9f465959ba89790da82b85d30a711f11225aa618827c63a3b33b5b200, pNN 180 0x4dd5e96f38a5e1a6f36ca6d933c8bf4577d36a24176a957c0ab282369da8e84bb3ba9fb374e12ab23c1ae06cd8c76d7b37c5e36072b33cce67000, pNN 195 0xc8b57b7e664b00272f5edd18e0de0e0a62b8413b4aa9ca83c67ddce01ea2f569ef3bb81cd76eba0cb6225370a48643d38987227bf8202d77c2000, pNN 197 0x235a55d06a049ee7dfbf1e43b7588f802795bbbbb5182bc5f7fb90c86e09e357c15bd02f1d91e7d3ed4a03537d2e2cfd36189bb57aee293114d8800, pNN 202 0x1f6d28fadd0db1933a5590b423378fe60ad616e01c0a1a784ab2e816f010823a2c66b6dd57332989068331154e2487ec724971f06ac7f6efb000, pNN 214 0x11545def2546cf2743db938ac3b9f401c2943bda04b7ef7ffc826264c455be01a47f9ee83787e3aa8978f017214ac3bf70f36ef66e46f8b97c000, pNN 241 0x13f149bb7a37c905c68ad4d94f5aa69f8d11b190a48e586b5fc77d193cf2d551d0c8f452127e55b1d12ee9cb871fb0b17f98de39033fae3ea0800, pNN 261 0x531f1e32cc6e32adbf2bbfdf62903ce37dcbadd57f7d2ec4a70b82731b8f6d374dd437d3cc18a1b4fe2ff3e98476830eb6d3996a03041faea8e00, pNN 275 0x219e797df88559823f10b6b7bb560fe02ce57940fd104c34f4f206e3e9fe4af9836050e114be1a5882c22105760391711aca1bd0361eb05c63c000, pNN 277 0x13d65e944d9ecc2a5a71f8a71061bbc03a9d7de5236b8b3d220c2a59764575ac872b234b982059c368b28a34db97d6ea1bedbda44bdc55d70f0c000, pNN 278 0x2805d3ecb376840a46f2a3680841850649ef0aa36f45313318623103fdfa458476aa59f3b82afe377f86d3f01d1740d461ad3b7469cf6baaed772800, pNN 279 0x66cda92f2e4b15d49c46ee034ea4f8d091006c4ea0d7010e29e33d67b1f479a9d79b5802e2fe1e0919763f4777020416b7be19bb64b2cb32ea9700, pNN 281 0xb65dc2597ed01f126f91a1a03209a308f97b6f6baeb80956b914070f864b2e543e5f5814fb7701aa7b6912f4a1a6279f56c6a7996c8d87f55b800, pNN 282 0x8f006e452b2f33f0f775a371d54a2c51eaaa1fc81d6d942e44ca3e8197ae0811dfa220cc6fd59271935bed26ec9340b24764d401b96c3cb05200, pNN 297 0x1228a5d99d074695af7a4cedd767a36cd0539913d9d907b91951aed9116514017d59686b88a1f6fe6e890448145d6fcbdb3e62f01c69e46482c4000, pNN 298 0x554860b6b1b22686c201538b6f97768b16b9760c1a3b82b87de59d1118bbd4947bfbe3a9924b0c619c16060eafbbbb94e4fb1817182e464a20e74000, pNN 300 0x3d83fd5b5b86bd8973876061ba6b6b5e96aa589d2ef39596d4f0b584c9e46da03da11cf7d98c2aaca875baa8740887cd4f7346219016a9e61826fe60, pNN 302 0x611a37a2f650184eb73270c0c6125ba02e07eb50462573ae36374f0e32961ccdfd5bf876ef6ece54e34664c14fd362423d9568973faf527d2cf1d80, pNN 304 0x97c0069c6d4ac7f6bf98e8ee6bf1a379bbe4dfe57a7da4659ca4b0590c52bbe9980c1429d0905135e8d460229dca17d8fa96b1297b221f0e354e00, pNN 306 0xed0552a9e5e5d5c40fed4f979fd43fe68efaf9054c0b27c9a79621dbd918c3b6e62a329cfb735df156468e2b4500ba5e73a6e0c6b04e4e0a21800, pNN 308 0x13859bfdf9f10d1b28792b1f5ed5375a9b608206722535dda546c76ce9f28430aa9e9c5e03658e0e5f23107da4bf0d7a29ad36f6cc2cf47dea000, pNN 314 0x2679452067dffc606a716f3aae4e5f29d7cd6224ad6bac5ad2d5522840eccf503a8f0884ea91d2edec3628cf88061900deadbb016f93f6b3104000, pNN 316 0x2d6365acc6fc1735d3e4d224d5dcb7b8f18ecea2de8d8d4eee05035d11f826f12c5cfad81b9bdde09b69db4082d02de6ea044354ad71f6e2e00000, pNN 318 0x203ebef0fd81937fe4c32c7eef00ed65da483b7b878890379259d8dae094fa79ada7d1ddb6de97a73444de59e887fe1c5b4f80c4ae1196ee98f92800, pNN 320 0x393a2b616a4bd3d06b0f0b5a0dff8b6f3f61fc49906b4a686c5458a84c2bf42a07a2d5d58ee213bfe7328d4be6d0f5c677574629ad257beca5b3ca310, pNN 322 0x433c0c80daa69e2e50cc9b6fe7358f85c2ce0a341ed16446ce627b570deed4ee5a7285546619c33047b88be9bf805e58696062dcd9475d58461ea0c0, pNN 324 0x460d5cd72b2478b63d65be025cc429aa1ef3ec0306f4d646943d43be4e9b5de1b38e868745224caccebff6fd058b78ce805e3237b0d4425cccbdf00, pNN 326 0x36ff674d5fcccc3ee45f5d8d44162ef1baf2162d4a052ad7ff9862b7a50ad813388b9d96e877271bbbe92c866871b2429bcd877c3be91ee920cc00, pNN 328 0xc0b2dfb0b1b0f43cb94e2f37014b455a22aab01857485dfcc46910232a0bfbaeb8cdc083371993605733d9b40f965da4210bee5ff36f2fe9d000, pNN 332 0x55f9513e67660abcde8e0946ae42ea9d78ce5073de55f4fbf4af6c5bde161304057c214fd433ac6a5bcb4d6da17e8a977c3931290637ad8750000, pNN 334 0xb34d0db3e20a5ae4870b179fe48177898ad32aa3769317a085f3478401b18d766c2eef73e0cdef3b06469b3886406f89b385a231f50d601e4000, pNN 336 0x13a3357d9cd9bc4701c704e2bf44fbc7ab5aa7948d4b76fed4116c8a0846fce40d2cdc2e1f7f0229c9cb38c61814f106bb2f2389ef22cec3fdd8000, pNN 340 0x1f62fa125cde270ab056180fe661e1a18b18759489005a233e70bd9e46e98b0425e6a12007952ed9a2f8daf866a7464a61b3f4cbd5e89c02cedb3bad08, pNN 342 0x1e0a5d2c5a0f62b7ea21d773b514a99258f8ddaa9bafe6d4972314c27c96519180c34b3a1c85459ecf2c1022b4e3ed37141034a7611d5fc250510fb40, pNN 344 0x194dfaa375150e37426e346e293ef5f0aa6acd3ffb3ee84cdd49bab91eed4376c7ad5e703c29cf8eb61999823d37b85d47524bb30dcc1b7ee0fd0780, pNN 346 0x12c3cba7995315afdfad79eda3f06140ec2c71d4023320411065246b768ba94117479505910c9a739cd7e6baf43d45508a206c8f79e1dcde2db1000, pNN 348 0x173445ab9712c2bcf40ac9a1797995d15d067098ff9fa9f60c014719eb8eb94c17f95f94a62e100cae08c7d4fec51b42a3388942b015296952c800, pNN 352 0x165943f56a2494e188d5dea9040b590539be8ebb33c683226f69fa27ab45c17497533441ead0dbc0c86c7f6504773c0ff21d5f1eddc35a54c94000]
private def k0PosRow_39_c2 : List (ℕ × ℕ) := [pNN 353 0x2ba9d081a1072743d315477b7a85d7dbc5804f57549d32426aff80f03f74c29e769ed37b81418c17d0f92e99f36492090936e22376f27cb232c000, pNN 357 0x2c9682b3eafad3883ed3dd32ae4d52ce318827e700ddb18e763cf6ff4f4f0747a2ab24aeceb19bf13061bd5e05a0447ac4449caec8d36547fc68000, pNN 358 0x156aa143ba1c7cadd5b977e4528c8d135a2b6ab19d6b7484c9a8a141c74a2e501c6e14527385824603d622f38a860a4bf0e37d4f45e0117bddccc2800, pNN 360 0xd65d95c47b68c4e03f10e155007aecc9de17269cd6be06d4b62a1ad31802bb48c744d9198892dc2c03f4712758401ab505d344d293b5ce4f2ab8b3fa24, pNN 362 0xb257041ade5cd9645f2aa22a8386204f64ab0af845f1f699e09e8864c77f34ec2dcb559663c55e3412224d8050415359610c8694bd44cff1823e93a80, pNN 364 0x864ea80f619b84761ec6dc99d889b1f9435769239a1ce95ea5869983e06ed139bfe9e1acf0c8be2bb8eca4703fbab169785123faca3940625e391fc0, pNN 366 0x5f77c3980dcfbbde4420ca2294fa07f7a68d415e8a1f008d46883d376ee30219730d5aa0a79af9bf1e38bc6d41c42aaff917de3c469610d412bb800, pNN 368 0x488f6f7480e7923d3a720d63d935ec8cf285d99c5532fe78e1a3dfb9791c71f178474433f42d3857ca1498d34663398348543b8cdd135a44a4b400, pNN 373 0x775466d71cda1164c20831e21794e06debd26943cb350977c141a4f7291d1bbe56a725acd78344f132890841c2bfb3f9854ea80c41fa8ee9864000, pNN 375 0xe74003a5bf6ee0ef476bd90886e155c694dc385a3a3b510052e3b3305efa7b92ea49e7e2ddb1dad273d753253cef196c67e133dde6aba9a5af0000, pNN 379 0x390271e0e557912240ff4caa6fea6154bc4898405df3f9bf631760466a2350b20dee9301587e23f56c7032014521a20ff43c65628e07d0326cbc6dd4ddd, pNN 381 0x19bb1c27405d9cc356d96c7b7e7688f8da7fd50720d34ea6490c0007bb9ce58b97230ee624f7664cf50f2210c8f66173a425064c2ce1157089bd782e96, pNN 389 0x44acf52c4c12da5f03d69f5b0f36da742ca74323db8eb20523de0b036495d436c148a943e5713b7ba0fef6233c80fb617c321049fffc0f2257f3c400, pNN 392 0x212ebe2779d8972a966963191b26633626d2c4b8a366ab5d58dd8f005e8ba8dd4a097b8c291d79c5c9186093e51f16a29f0a155b81b4ed0cd7e2f4400, pNN 393 0x1f54a03b21e6256482330ac4f566defec6eba64c183f93abe2e0ddedc54d7d290248a39d53a53da58b0beffe5a83e69fdde7fe970e81ac82df5a5a700]
private def k0PosRow_39 : List (ℕ × ℕ) := k0PosRow_39_c0 ++ k0PosRow_39_c1 ++ k0PosRow_39_c2
private def k0PosRow_40_c0 : List (ℕ × ℕ) := [pNN 0 0x48dec3c2aebb9f42391966f76be832ec5119c74302a3881a53b3961ea4078b27fca2715980b450f57e57a8996cbefb8fae1b05076e3fea07005c37c978000, pNN 1 0x484bf2bb7b599990f6de63f07f2bf28959d70970741560c8a549bf9a537712c5a4b2b7e245cb28e9d9e9b84aead2d8aa080787c53822d507235d1add64000, pNN 2 0x163ec2ab88636e380e09d842904baabb233dfa2aad5acf4248b1d3eee01cbacc5db522b41ae6f8920dbdaf05c2ddd846a52c9907720af6dacfadcb7707800, pNN 3 0x47fff882751fd6a0eea982d4be5dee50414953ddb777049b8056838d9b415c8943e95a9606768e4cad3171c8f22ce15724313b2bc9f00f075ddf9d44f000, pNN 4 0xf52e6318de7f383779f05e4857361a0a49aa4ac54d70617990022c85bf7f9a932736dba383cfd8b96a58b736f4c8dde8ba882aa78599c5ce0321d207e000, pNN 5 0xf6c67fd43509df26f523d94a8b914bf64a2699758f4bf0a59e98a337694fdc02588add26f24adf7ef094ef35f2033164388ad45eb4ac4b37b31dd8e37000, pNN 6 0x35696843b48696260153ce001d02539257c0187c96c4fc63e33113b1a9d732637165a63e07c6ecc4a971843233dca8f5b885f9dff37df1765e26b04a000, pNN 8 0x2d4107c0ff47244d8279548f83acfd4cd6cd5193fbd8f94181d621bf67c9ec6f2e66227de3b2465588e85099af1bf744667177b525a2715fca5c3783e000, pNN 9 0x3b7ce4c8917079bcf7368f8c9fa0c39d4e26821bcbbd7f0479c93e919f6f74002af3baef6bff1c4f9791de3ec4ce3d61f9b5ff0a563197634dec5fd6b000, pNN 14 0xb125f28bc2794b4cc39ccb12ef07f634776d84d5869aae3c2601da4f5558d56146c1af0013be8cb24ca3598219103fde7cb9efde1f44249419194de75400, pNN 15 0x1ac4d3d036cf8015dbb5dea8ed500de690b110947e3debf5200949c755d254e9dfa1d42fbfee9194cce7c0b8035aaae7970ab9a8eeada5e20076f90feee340, pNN 17 0x1979adaf44e1f700c4d8f830033b0f06c1576d85ba8ba2e20632b877dd5ae02ddd0e0e328cba0f11ba35af7f5b3be2a2a30fd0e46ba683f6f8c28264aebc0430, pNN 22 0x1939fb23c00250ad35cefbbb9d04e253f2a3705ea568da8a8e7d2ad60306a404555a59967f35f4244716e11790a3a6bf2b00a0640644843cd98010a94000, pNN 25 0x7aec2234032ab02fe1f03f214cf9d48c41104573b248c1d43b6c2487cc88bc713fd397d8c38891e4f62d3908398e36fb08b11d3dda431f4e7b032220000, pNN 26 0x1cc8f0b66cf1463976e022f6a89c7a5aa8090a413e8580ae5028e435798ee3c1738f93ff5cf8fa0dd235e601783265bfd079507cf8b01d891272055b8000, pNN 34 0x2be22e5b8e1eca8b850a8e320052ac9aedb60d7a0e584119fed51072f72a08e2fb75e6cd9a443b4a56815d4278b7edfd5638d130220973adcd23d6e77000, pNN 35 0xb200c1fb6dafd1baa17fb7e99be4a24c0e0a6bcb395cd6f01d9a47926202fe93cd48af1ae50bdfdb00cf567a72bd90c90940388bb1999519057d518117f80, pNN 37 0x95ca3eb9d2ec1963b98fbfe5ef4c38d2d2f8988afa85fe8fd97c7956d7811bfd107c9003b1c59f7d3a1ea2641029d4f3fa327899ae4f3ac1d0dc8b014c10d60, pNN 47 0x1624367d0c8471c45f1f3053db1fb418ac41f9f3de9488c1f9819e3267819709203a8b1cfc77a019f7eb92efbcaaa63dbdca04410cbf39635994264000, pNN 54 0x5f2e6ec88574a26bd0b198e0feb029f4e3e4eab3e1bdd94fd342af69c54e28abc00dcde66978883f38c4ae25ca868bb6f558b7759a2e7b10ebec241000, pNN 55 0x47db7d485b696a8bc0556881ec5e8c85c7ba4f3bc7f8d07fb7f678e2dd7e93fcc7028e083e647b6be0dd8e54a5b5252ffd610d8d69293e8b0630b94b4cd00, pNN 57 0x368242185bb03748a78e7b33b64ddae2cbb58137f0e66ff318e12a92aec92ec02cfd0785660aa6186d50722fe39ad6180918711ea61620b127a65bc64728300, pNN 62 0x2a55f4a5c3fbd423a8cfc46017607d1af9c62ad8669dfd23edc475934b53904eaef6cbd0f39e218bb238dc65babc98b8591758777983c27bc8020d94000, pNN 64 0x2bbf79779225ff073ba8e8bb00279a5cbe73f8b23ecb1d948ce26ab638b6ced3011dae5cf2f0a18bbb6d0a4238fcdb011feb322cfb30392b92a214d0000, pNN 65 0x7d0a9ae42d1d2379162d9b5ff2717fb4af272ab805a9dbd9a1501dcb8b739844c41b64ed19a6bf66a37ca387351501d919144e779906926e04cbd40000, pNN 68 0x3844c5b37ab38329b06152b7f9e646448204d33935bfa2eebbca73cecb8d9e1ef1d9209de524a2ee2ff816633e4974081815f01c380fc1e4b55bb90000, pNN 73 0x3f4d5e69ea09f38ee66d7d0ef9230f0d12456da05c77974c9343c248a4ff51e2d01444b1a1c9374bf5f7192fa612a2891b18ae1fbf11ba214c07302000, pNN 74 0x89ed900ef43e026fd05c4027adb66387477b99c48c9ddc2da28292d63ba4b8ba9331ba28d1bd71c7cdd750d056b9984c375cb9f2ee4cce59b3fe5de000, pNN 75 0x1dd1ce6fb08e9a359ac19f934b5f437786e0f1c3e6903f5e02b4711a35fd551af601b1e520b95182b7f94f3c2590cf763140d2b06f90df8f9fb656e23fe00, pNN 77 0x13b9f1fa152e593cff54ec4ad60a8ddf681dc5ad1df724dbf87d9bc4647cb482947dfb847435a777b49a86f10c5107eca0257b46416224e09aca9ea3242f600, pNN 79 0x3d5152be99a26c637467e0389b97c89d5fb4472008d1dcb7355cb02af247a95d3fb20fecb72476cde30a990f9f2b0dbee197e8bd692b03b0a2c7dfbad000, pNN 82 0x17d328df8edc4e1fea5b8e760661ef6bd6212d8d29a1ae16fe92ffa173f9495fae8d25a3b6dc0420690b73709dbb5b167ff85a2db5bb04582651a05c000, pNN 94 0x635e5c4ae5d4284caa3cf9cbe2da12eda428f15eee96ca5037e830f6ac45905b39c4f679edac9d3ff1c75d8fee7f4c99fdc2cdb5f08f0060ca1248e000, pNN 95 0xb7a08418567b0722bcb230faf5e477ee3c2fa89ad43720e63464ab05a96d337e64d6b2651032a9da2ecc72aac1032932828f776d10d3169227e510b7c400, pNN 97 0x701175199d27e43620750c8f0a9afc468b409bafd282184951e00ec3475fcb7c6735cb923f562446ca7bfe59b0ad65c63df4d901a36e0fb1f071876d39a100, pNN 100 0x12966d94c539c0cc8915384e762e18e8b94d2d2c4b50488b78337e831c9575edebb57c50cdf0128f6a44fd8532cefe697e245af0ee3108d882d3ecb5a000, pNN 114 0x520d4b50f30ff12a046b12bcb72f61a5f14f3e4e9ca420ada653bda034032eef5828e7191c1dbe25623ed13bfe32d51cbb5e80047e34a656bd79328000, pNN 115 0x510f2869af07eb5f785d30c46d1f31407233a04815a6df88f1789ad9378cd8f4816b4a5dee9f84e8b36d23d691961afa7f32953bf849281a441335f23800, pNN 117 0x27c8fcebb36d6933579331b4e357b5f1e39c7064744284c8823ef9193ccab374f697f7957c51264bec7c60eaa1ea6d9eb1577ab35423329871159d500c0200, pNN 121 0xeffba33d25dacc3b8c4594e494f03af17ef7a36f627153c40038e7ba9157c6f030b2f637d384d4ab8218cbc8f63f4c5e35aa4d86bda6d496e2bfe78000]
private def k0PosRow_40_c1 : List (ℕ × ℕ) := [pNN 122 0x1e9813dae7c68be370143411199284116538ed984df79053dc3ea9e87ddbefa9aada9f5cd26af047ba274ee2896290d1ae529bd827073339080973c000, pNN 134 0xc1647e660fd5f4072e87df3e3920d6871cbc6e935e8fb47016040f6423603279628a94d35a288a72b9b8485d441253b53f9405e54cc8beb07c2cf0000, pNN 135 0x1c0600b06561990e6906477b89310bbc3edadce99ccc095b98d8b75bc4132339e8b56b193b879530f86ccc60c1297c95e120758eb02cc5496a73936d1000, pNN 137 0xd76f48f0c9fbace2be9ee05564e05f6828f4c1f00d19a5de09090d0803719df620f970cc3d609e02ba2c67c5283cbc25c2c8e230599b7a57309e6a0147800, pNN 140 0x10387778e4147d6ac862660c2dc3d7bc639c3227b40e8246648a977bec610ea88057afb102a7b915f456d61d5e9aaa92d5f9d8028d658ba4548d8968000, pNN 141 0x68bbae03ad1987a976fbd2bc8744a357294bef34c0c70e5459d2f704a53d216bec45ed3ff4f797437d225fef807391f2db40bcc24f69e7afa712650000, pNN 154 0x1c0dab824682f039a0fa63d281d8232ae0e0cd5ecd44b6a7cc9ccdff315769fe90fc377e39ef3dc09eb173e60925ef6aa50d0aa3768a79829a62ea0000, pNN 155 0xeb95ffcfe2b062e657a23231f4976a87fb28f858c6c0a07f57a65ce91fc997b1d21de28ace2e11a0356aaee6cdc2ffb71aa9cf8efa1782e43cc81406000, pNN 157 0x4b7857ae14f6e265eb2856fdeda5370c80e1f597fd9d7220e708e6550318423789f598d204624124e869c24750f0183cd9e294864e586c1a3ab3c02d77000, pNN 159 0x655cdbd9f206a9a2c7d72e66aecd6efe5524172881865c2211f9849d8c1628fb15e4d481e13b1e388147ec5de5ade778306945ace081353ebb1beae5000, pNN 162 0x73aca06554926294c70f9fc67a1a93c93bc72cf9c8efd3cbe61908756d5b9d47d74a193843bbef48503f420017d37b65d2d28e4229fcb4255d27dc000, pNN 175 0x327963a2fc5bab098b6b5759316740d480f97a15d8a8e2ad4b16998bf89f59b6586840bb2939a207124e02de413c2166e22eb5b1130160412b4c2f44000, pNN 177 0x173415eaed130d3875685b840062337f8eeab3eb32aa75e0c677e522d9da436c6de664f856cf4eeae706768a483feb8c8d951fb788052587226db64e9f000, pNN 179 0x71f07566142b7f8cc8290e2517322f8292213606805e5170189cd9542e6d1f346f436acf10ebd1150c5a58c1bc9a2e786fd283458830bd8fc4416bc800, pNN 180 0x2471f84e3e33bab901f3c0fc5be403bd3e2f6fe1b5f15a30092eb5197e057dcda34b8eede6817507a779d975f06cb728bb39df9bfeb7c412473687c2000, pNN 194 0x1a1c6e68b9cd970ff54a3dcaa3d8552694d399018d1d3093a76e8674ecbf305aaa7e320fb7a1e8424bec68aa343a8d2b67d0de3f0e6acde70889170000, pNN 195 0x329c72abf3b6afa02fa6a0bff5a2c71a6dc88b8c58e8bc79fc9e16dd383d1ddf2bf234235f81f76aa32baac61a91491d74853ce0d635f793c6bd3478000, pNN 197 0x882c09bceb1cd0c244edc6a7a8b0007a6a852f83b3193d24ed294abd5b50f8aecd7b326276fcf018d115f37857ae049532e6d90d35b3d7654f3051ab6000, pNN 202 0x2f0d3ebc65b7200ec49a87a112683d7db407ba32ffe659a0d9ffbbbb6fed75fc569b203a6a2674a96c9a8a91682b0913c3ed31bb855363b045ee3c000, pNN 241 0x6f0254374a67527afb86b05ffdf8cae7dd65a344df1408f91d1502c5c1f98f77cf4285e0e3be63c9115b45ad8083d5fc4f1db080b90f519da163b4a000, pNN 261 0x23416a0d726e07555a2df798e2ceaf05be0cc47c893f7700ad131246d2c900c1c5746e9383736edfc30af5132513a906691151112ff61390779aa3a5800, pNN 275 0x1363f87df2ee7d0ca04c81af4a59e769b91e7da2fcce4267aeddb03d5b54d26f0500724dce4e2b2357b7184dceaab1912d0935a4f8f611cc69b09cc40000, pNN 277 0x69a5be281754aef2451a1e8fd21e77120790b68555eea36819c38aa698ea84182a30ef57f5c5ef6cd78ffce563a32f8c5f5917dc15a12adeb122c9ca0000, pNN 278 0xbd40909d3a0aaf2f54b45d805547d1bc711e9bc29f966448029d7ac333d846f54514e492feaaaaf29840d6eb8ca219dbcdf638ecd794f12bde61576ece000, pNN 279 0x2e08802daa48775ec4914f98bc11a1280e0a227b8f38fb11773b4fa009dd8463bdc7b3a06dad531b6a62689b72c23f35141abb1e422293ce85ed7aed2600, pNN 281 0x518450650a4e8e04bc2a1c4e9bbfc7570af816e01742f625536909cc84b235797520c2e124062782e4ae5ab29054efefff124bd0713c5e67a400f956800, pNN 282 0x2da86aa9a1dcfd57904439efb32f5c9c0fb5c94c34002dac5e442f59b8771930b441dae31005e4b54d909cab206b30799287762dafa076ddcdccca0800, pNN 297 0xcf72567a5bf89beea671578afe75f81f0e42a9fdce0b8d04e553aebd0cceb2a2973b080072f416e72313b959dd684d2744527552fe0ead824e3b214b0000, pNN 298 0x1858a6af34fb8a8096b278d9c9e11afa7e848a7e381fcab1c54c54674158ca392feecc0c8f3f02c23c3e895aaa43b13071c66a491092b6a900b61d86db0000, pNN 300 0xd7c397eae71fbed7a971dacd515697097a193ec48daefd11669ce34eecbca44b2ca0301de166e1e0e5921d58c3600a92ca74c17b4adbc5a0524ec26bdb00, pNN 302 0x19ebf9c067a361e7d3d0cf39d4b0698ee4027201e08adeaf9222a27ba40fdb43a9dad3f5a8cc2dc10e06ae37bdb01296c799f5241360de82ff542f9bfc00, pNN 304 0x265917fac6c9002caa8c9c307f327363a835cee67677cfb12dc032d212cb70a9bbc8b456e1577edf252768b2643f130a83196464e99ec2b6c2fdc3bf000, pNN 306 0x3a3e03b0f5a5b2b95ebed61f132a05755b19ae257827bda457f90a6b248de30a05ef9ac11e053279edce1c03cdb41b60deac78a13390537afb6b594000, pNN 308 0x4bcae3bf3c4b83d40f2a6c4f12259c2195aaa88cde87bcf747c2380e3f21e187027c7b46aa27dd48214c4d01aeb0ef972681eeebd93bc52606a810000, pNN 312 0x44c3e6b7127f6ffb22ed3563b25861994e9158e1ecdc70217d44db1d769194d13f36908eb3aea76af3238b74c7e34c1210979c3b5432b981e3d77e0000, pNN 314 0x18a38e7c6fda27aae82906cd7a599b6ae516f01c43fc1bf93c161d0961cec429c98c853c766b2e7a5dee17146ba1396b073099554ca713a5177f56910000, pNN 317 0x11f77b8e73bff9133b0e35e159261eb0cc25405d97c1006b7a09130f0a4061002da80e9a7b2f2855bfbaa8eb2f6ed2a08612477da0114a086a4dfe4a20000, pNN 318 0x80464d64a0056b9557f5c115c166468c0194b45d3c784400bb65e07bf6505fde6798a37eee4316dda63ecdb72fb03e06041d8b8d81c249385155d70848000, pNN 319 0x20c93d4780c99d3dcb73e7160d6ffd8665b442ec49ef60a3600f98db19da0b18f1fb1f8800786c79d2a464290bbc7d2d9f07651899e2fd7f891d3e45fdfdc0, pNN 321 0x426b839fdc673fc36483eaf0df58e09fd8f69a8569d0693d80d0dca2ea7ffb208e35978debbd0894cd8105f13443cd289c0d0cac7c0b7a6904bc9dbb53700]
private def k0PosRow_40_c2 : List (ℕ × ℕ) := [pNN 323 0x86661c9128d24b6e91093a623bf7901dc24d10d647484910e800695e36ffdf25590121f280be5d321570d9fb64f4dfdd9aa2e4134ad6aecce4ee769bec00, pNN 325 0x104325e0dbf69c96cd66aad55fdcf21d078224f4fad886538dc39985d41e0a657a7992f809007f4de749a54574bf05cfa81d6e778582c37ee8528ee61000, pNN 327 0x1ee8ca3b98b0d936bddf5d2cfb30a28c240b45db444feba9e40022774509e9977670145d1f622b34e20d842a99ff67cd8774c1f59deb690aafd9323c000, pNN 332 0x1eef9323b8508d8c50180a9b93b5af666443542aea9d6474c8164f5a4c6bddb205821f8126cc942096673da4d6505bb98143b46f5985d88c62bec2a0000, pNN 334 0x123febffc4212e180f9f03a09760c414d8c82fcdc74a0d0010ac0e4a70441045e4e67b9a9c2ae4145ace134a90ae54ad07b78e0bb701b4f2e40df1720000, pNN 336 0x34af9cd20f2f002f4aa7d79b82391877379060fc83ff08269888fc579f0a004cc1da9cbcdd9bd1285744d48c2994aa9b3e9e744b26185e4e9454f0f80000, pNN 339 0x22ed8a6aa0c03866612f50ff060df07260dc9508e273457cab9680ab83d6c5e407bce11fc2cd2ccbc6ddfa0663e88c82743000cd0430522d7f99b1f4536f820, pNN 341 0x29db93ac85f2c5e390510efabfa5175acfe5ad3199ae6ec7a97f68ed619731e2b9cd35c355c6235eaa15acf86fa80f2d37af3c4d023aea6472778876f44900, pNN 343 0x27a06680bf90e6e463bc9c63388f6807274b5ad6fefa7dfab6cf11ff02a796f1564d3dfacf16381cba31d259b700493cead0a3c5cd229865ffe1602f9e600, pNN 345 0xbf66fc24474445d87d258110a92ada50e98ff98a8d1407cb741e6d495457170f787a805ee6c1029f5581e43b4ac9b8f37cb6dc3a04452178c99f6a71800, pNN 346 0x8f89422213f7a2a7100ab29ee833d35ee65c8991fd4d3bd17ba2fe7ab1480e016f52cd37e0ee9f9ab2e61ceef2539139673920906cea2036d9be076f000, pNN 348 0x53213a6fcfd7e0c32e8d41098c2b1a96510323247e05ca876e4635f81a4670e08adaa79574b307dd4d26f513e3a9d0708786bfd5e6439fe0fa5faf28000, pNN 352 0xede90beda330e640ef60fbedd9fc50db57f337084031ad6f79eafe8a765b55b62db80975e74d617be3da40f642515857cd1d2ad428203acedf353c30000, pNN 353 0x81de34c3e6e4a91dfe3376c2758338f9f49fbf6ccf5dcfe8fbf1b5c3ab9e185f988a4fd23d578d17857fc68394901b6444c2c475f881a85c56d1b840000, pNN 356 0x18caf2d77d480db663ed2d71ab4a9476be8689415d08d067a86cf2834fbca7e853dc8c542bc9929666369a299ec44c84e5a191910233f81a5fa0d14930000, pNN 357 0x2c0ff300b17f32b97dd019974f2a8af8563d88932d0598523d48d1f4b5ab8f69beeae780fb4546761208f0ce54a6b55e85b95abc6509cd8b440f84dfc0000, pNN 358 0x9e9e4eefe9c215027deff0b27ba776128fd4cfe1c2521ad091c46b98489ab7c4645be82b8fdffadb7c19b293a5d426e75ee20c20694778e319b9e10f9e6000, pNN 359 0x113be8a4a10444ddc25c176b4dbc3223afd72aa6d624d0c691455b20df25fdd8de2bba8f65d2ea0895c1df6ace7dbec2d2b42ca8c6871ef0081b7c25dd55fd0, pNN 360 0xeadf762d2f3b1897c9f1bd1ea81b343ead9ee03c045b1784831a1b220b3c7f3b597bf4c3bd7e216b2445a10f4bc8bdaecc93c5fcf22a4f3cd58ff138235300, pNN 362 0x4abc2fb714897551700805d66fcaff5e6a200a003bf4e6913d592f495e38c73b20c044c755ea71cdec28e373cfd4853bc2ee0df719f94360d2802c056b1200, pNN 364 0xa9a6d443b3893c9fa8243d4dc81950bb30e1002ec54c03382b68e3fad062f0640ec2864e53740232a3fb96a59afb44e7013a7c62d32e8a3d7a7092ccb6400, pNN 366 0x1279213f1c09f6e1eb47301a6234f25319d469c38f77f30a006883859c60409bd831f9075ff10ecfbb98a5e442b827e6a516f8c11bd0ef11c4bdb39606800, pNN 368 0x1a284cac55766398c5a21cd9e60df058d5e19a014ec75369ed5caab99299c2b186b350f19eaaf176ab21b7b842a2725722449867ec78831ab40f7c3ac000, pNN 373 0x4b5a6ad74095a09e324f3fb08a909c9f5b24fb2e90890adff15e3af0fe5c46cbc6f22533fa76db33d53751d14c59eea9bd3043b2c0dbbf8fc7d5080f0000, pNN 379 0xc24483b14ee4dc8b58cb69a32f83c8eb852a4e43f9aab6a6660737e815c54115776a5eff3d91e42b7b108d785c9d89460963d41488a9253d9466442a2959ad8, pNN 381 0xa22833dd7afe45d08d203cdc91a921473e4c2ae2f2ee596cdedd8f0f1d8626d92a918519261a6a600a4f65041f5cf6afa1831ab84c0a8c6067203feab29170, pNN 389 0x34add268eca70beaf5b74c7fd4a7e1ed3c2a2be45a666b69c59bda75c7d9d3fb7fc285e97d1d30c2794fe13d067777c655c886a545e5f1da2c2476b5ee000, pNN 392 0x1c8e7bc5f9f20065e3598a56e9bffb056e934eac17cc5d46b1670bac6ab9d945e070f1249c1ad0af2c850992f5d10261d358f4afa907448762b52b1f774000, pNN 393 0x1679cb0134baf6fca618abd1948eb0ef514d2aa7c982fc8ddd1e36cb5d0e8cfb848ec32605fe9fff26990ea9bfa1ec82e34175c31078fcc28206024ff87000]
private def k0PosRow_40 : List (ℕ × ℕ) := k0PosRow_40_c0 ++ k0PosRow_40_c1 ++ k0PosRow_40_c2
def k0PosTree : BTree (List (ℕ × ℕ)) :=
  sbOfList 6 [k0PosRow_0, k0PosRow_1, k0PosRow_2, k0PosRow_3, k0PosRow_4, k0PosRow_5, k0PosRow_6, k0PosRow_7, k0PosRow_8,
k0PosRow_9, k0PosRow_10, k0PosRow_11, k0PosRow_12, k0PosRow_13, k0PosRow_14, k0PosRow_15, k0PosRow_16,
k0PosRow_17, k0PosRow_18, k0PosRow_19, k0PosRow_20, k0PosRow_21, k0PosRow_22, k0PosRow_23, k0PosRow_24,
k0PosRow_25, k0PosRow_26, k0PosRow_27, k0PosRow_28, k0PosRow_29, k0PosRow_30, k0PosRow_31, k0PosRow_32,
k0PosRow_33, k0PosRow_34, k0PosRow_35, k0PosRow_36, k0PosRow_37, k0PosRow_38, k0PosRow_39, k0PosRow_40]

private def k0NegRow_0 : List (ℕ × ℕ) := [pNN 20 288, pNN 21 675, pNN 59 243]
private def k0NegRow_1 : List (ℕ × ℕ) := [pNN 20 6528, pNN 21 7200, pNN 22 16875, pNN 60 6075]
private def k0NegRow_2 : List (ℕ × ℕ) := [pNN 298 0x5f5e1, pNN 318 0x3a980, pNN 336 0x22551, pNN 374 50625, pNN 375 0x34bc0]
private def k0NegRow_3 : List (ℕ × ℕ) := [pNN 378 0x1ffbb51dee5, pNN 380 0x317c6f6e38, pNN 382 0x46ad73d40, pNN 389 0x1dcfd6000, pNN 392 0xa21df4000, pNN 393 0xd34b1d000]
private def k0NegRow_4 : List (ℕ × ℕ) := [pNN 378 0xac097a6321, pNN 380 0x133984ad18, pNN 382 0x62abf8bc0, pNN 389 0x73df16000, pNN 391 0x8a45f3000, pNN 392 0x1f2d4af000]
private def k0NegRow_5 : List (ℕ × ℕ) := [pNN 18 0x4254930, pNN 38 0x1b04113, pNN 58 0xac90a4, pNN 78 0x4710ba, pNN 98 0x1b0d80, pNN 118 0x880e0, pNN 278 0x1e3c00, pNN 298 0x348000, pNN 358 0x273bc00]
private def k0NegRow_6 : List (ℕ × ℕ) := [pNN 278 0x53d1ac1, pNN 298 0x141dd760, pNN 316 0x1e2cc31, pNN 318 0x1391fe98, pNN 336 0x269fb20, pNN 354 0xadcea1, pNN 375 0x9bbb300, pNN 391 0x3e9211, pNN 392 0x10af7c0]
private def k0NegRow_7 : List (ℕ × ℕ) := [pNN 20 0x430cd00, pNN 21 0x298a2e0, pNN 22 0x112a880, pNN 23 0x19bfcc0, pNN 24 0x1e2cc31, pNN 62 0xadcea1, pNN 79 0x3db300, pNN 80 0x2c7ea0, pNN 100 0x3e9211]
private def k0NegRow_8 : List (ℕ × ℕ) := [pNN 13 0x4ce30, pNN 15 0x10d1a8, pNN 18 0x4e636f]
private def k0NegRow_9 : List (ℕ × ℕ) := [pNN 0 0x36ceec40, pNN 1 0x2c3238f0, pNN 59 0xbbf8c00, pNN 99 0x66a0440, pNN 139 0x379e480, pNN 179 0x19bfcc0, pNN 279 0x202fbf0, pNN 299 0xa0eebb0, pNN 319 0x17225148, pNN 339 0x2abf69ac, pNN 359 0x3a96e9ae, pNN 378 0x2de41353]
private def k0NegRow_10 : List (ℕ × ℕ) := [pNN 0 0x514540880, pNN 1 0x4165c7640, pNN 2 0x2a5725e00, pNN 3 0x19e278f40, pNN 4 0xa426b480, pNN 5 0x78b30c40, pNN 6 0x8d71d25b, pNN 42 0xa6dad80, pNN 44 0x32eb892b, pNN 59 0x16a8ad00, pNN 60 0x1ff93b60, pNN 62 0xd0918e0, pNN 82 0x1254cafb, pNN 100 0xe1410a0, pNN 120 0x69967cb]
private def k0NegRow_11 : List (ℕ × ℕ) := [pNN 13 0x567f60, pNN 16 0x12b232c, pNN 18 0x1557c33]
private def k0NegRow_12 : List (ℕ × ℕ) := [pNN 14 0x81bf10, pNN 17 0x1c0b4c2]
private def k0NegRow_13 : List (ℕ × ℕ) := [pNN 20 0x12309a80, pNN 79 0x5ed4180, pNN 119 0x343b180, pNN 159 0x2130180, pNN 199 0x1c9c380, pNN 378 0x7977be41]
private def k0NegRow_14 : List (ℕ × ℕ) := [pNN 20 0x22b50fe80, pNN 79 0xb59fa280, pNN 119 0x62e71780, pNN 159 0x32dacc80, pNN 199 0x1017df80, pNN 279 0x649534e0, pNN 299 0xfb750430, pNN 319 0x2100f5598, pNN 339 0x3313c4d9c, pNN 359 0x37662e1f6, pNN 378 0x4e94914f]
private def k0NegRow_15 : List (ℕ × ℕ) := [pNN 359 0x24f6e3ea9b1628, pNN 361 0x39ec6d876a7a0, pNN 363 0x5a6ad06f7a80, pNN 365 0x89d87b9fa00, pNN 367 0xb40b146800, pNN 373 0x1cce92a000, pNN 375 0x631887c000, pNN 378 0x11b0ed3e07c2c2d, pNN 380 0xe63cb28f85b28, pNN 382 0x4422f5faef40, pNN 391 0x1f18cb2e3800, pNN 395 0x44849f6ff1c00]
private def k0NegRow_16 : List (ℕ × ℕ) := [pNN 360 0x14d7122b56c5150, pNN 362 0x20ab985047c340, pNN 364 0x33204d7170500, pNN 366 0x4f1ede77b400, pNN 368 0x7086ecc1000, pNN 373 0x159aedf8000, pNN 375 0x431ec128000, pNN 379 0x7a0737b9c606e1c, pNN 381 0x494a204381ecb8, pNN 389 0x1081ca7cc4800, pNN 392 0x8c76e8b19e000, pNN 393 0x779f4fee48800]
private def k0NegRow_17 : List (ℕ × ℕ) := [pNN 318 0xa3ab5a21800, pNN 357 0x3119ce3d4000, pNN 358 0xd0b11c00c000, pNN 359 0x3419ad6c58ecb48, pNN 361 0x51acfcc8b36820, pNN 363 0x7fd0c19b98c80, pNN 365 0xc5cd2c2b4200, pNN 367 0x119514fe2800, pNN 372 0x360352ec000, pNN 374 0xa7cce2e4000, pNN 378 0x18f987b6105e5b31, pNN 380 0x1458cc44875da48, pNN 382 0x61ce0f0b66040, pNN 391 0x2b864ef7e1800, pNN 395 0x5efc4640ef7800]
private def k0NegRow_18 : List (ℕ × ℕ) := [pNN 20 0x8f002f46580, pNN 21 0x4e285097560, pNN 22 0x3e33df62100, pNN 23 0x387b7caf5c0, pNN 24 0xd42abb8880, pNN 25 0x13e40194cc0, pNN 26 0x174f31da5f1, pNN 64 0x86430aac61, pNN 79 0xaf499ca600, pNN 80 0x3ff8486e20, pNN 81 0x2fa942f300, pNN 82 0x225efc96a0, pNN 102 0x30559333d1, pNN 119 0xd32cf9600, pNN 120 0x251ee7d5e0, pNN 140 0x11667cac41]
private def k0NegRow_19 : List (ℕ × ℕ) := [pNN 17 0x115eaefa1ce8, pNN 37 0x713f7062c70, pNN 57 0x2d611b484a0, pNN 77 0x12ba5c877c0, pNN 97 0x7563415680, pNN 117 0x32607d7700, pNN 137 0x1260614a00, pNN 157 0x8df147c00, pNN 177 0x288e14800, pNN 197 0x1b0963000, pNN 278 0x1ec3d2f000, pNN 298 0x6ac511a000, pNN 318 0x698bbac800, pNN 375 0xaadf2a000]
private def k0NegRow_20 : List (ℕ × ℕ) := [pNN 18 0x493fabefafef, pNN 38 0x18189a1f5e4e, pNN 58 0x747e0075790, pNN 78 0x1f9d86cc914, pNN 98 0x708ada00c0, pNN 118 0x1190c6ed40, pNN 375 0x26eecc000]
private def k0NegRow_21 : List (ℕ × ℕ) := [pNN 18 0x12d7a7b2bad21, pNN 38 0x63077cfa5442, pNN 58 0x1df05db5c4b0, pNN 78 0x8117dfab0cc, pNN 98 0x1cda3024b40, pNN 118 0x43cc9314c0, pNN 277 0x240c84000, pNN 297 0x481908000, pNN 317 0xb43e94000, pNN 356 0xf521e8000, pNN 357 0x1aa5694000, pNN 393 0x7f7808000, pNN 395 0x3cb3778000]
private def k0NegRow_22 : List (ℕ × ℕ) := [pNN 0 0x4bff830, pNN 1 0x4223ac0, pNN 2 0x2610500, pNN 3 0x15c7740, pNN 4 0xc41100, pNN 5 0x6aa7c0, pNN 6 0x3d1100, pNN 7 0x1d3040, pNN 8 0xe3d00, pNN 9 0xaadc0, pNN 13 0xe6a90, pNN 15 0x2c733c, pNN 16 0x3274f8, pNN 18 0x222eab7, pNN 33 0x4ce30, pNN 35 0x10d1a8, pNN 38 0x4e636f]
private def k0NegRow_23 : List (ℕ × ℕ) := [pNN 0 0x7c3ea5b30, pNN 1 0x12208f32c0, pNN 2 0xcf2b6ae50, pNN 60 0x3711e0400, pNN 99 0x1010c9700, pNN 100 0x1e10f3ec0, pNN 139 0x99b90700, pNN 140 0x104b5f180, pNN 179 0x39ef8b00, pNN 180 0x78b30c40, pNN 280 0x96dfcf50, pNN 300 0x2f25f0c90, pNN 320 0x6c70dd018, pNN 340 0xc8613f564, pNN 360 0x112a3675fa, pNN 379 0xd71d1a951]
private def k0NegRow_24 : List (ℕ × ℕ) := [pNN 0 0x1d101380, pNN 1 0x18c22440, pNN 2 0xe573900, pNN 3 0x839f640, pNN 4 0x4c07a00, pNN 5 0x28c4c40, pNN 6 0x17a1b00, pNN 7 0xd92240, pNN 8 0x38f400, pNN 9 0x646140, pNN 13 0x21a350, pNN 14 0x4814d0, pNN 16 0x5a8d588, pNN 33 0x567f60, pNN 36 0x12b232c, pNN 38 0x1557c33]
private def k0NegRow_25 : List (ℕ × ℕ) := [pNN 0 0x2d8f3c80, pNN 1 0x2bab71c0, pNN 2 0x188e7f00, pNN 3 0xd85ebc0, pNN 4 0x7418400, pNN 5 0x3deb1c0, pNN 6 0x1cf8900, pNN 7 0xdd67c0, pNN 8 0x6c3600, pNN 14 0x1853d30, pNN 17 0xd10df63, pNN 34 0x81bf10, pNN 37 0x1c0b4c2]
private def k0NegRow_26 : List (ℕ × ℕ) := [pNN 20 0x1e633cec40, pNN 21 0xffcb7ca80, pNN 79 0xb8825a4c0, pNN 80 0x535869180, pNN 119 0x6333ed6c0, pNN 120 0x2de7f0180, pNN 159 0x49cec48c0, pNN 160 0x1d2b45180, pNN 199 0x44e634dc0, pNN 200 0x19254d380, pNN 279 0x1632ee2b70, pNN 299 0x5b59828570, pNN 319 0xf6b1730ee4, pNN 339 0x1dfd4ca7d98, pNN 359 0x26b39b22ca7, pNN 378 0x4d0baa7875, pNN 379 0x6ac23e3721]
private def k0NegRow_27 : List (ℕ × ℕ) := [pNN 0 0xa3c5ca2380, pNN 21 0xa2b0ba8f80, pNN 59 0x5b12a8de80, pNN 80 0x3535c49b80, pNN 99 0x148ed97400, pNN 120 0x1cf9b3e280, pNN 139 0xc758de100, pNN 160 0xee619e980, pNN 179 0x2ddda3600, pNN 200 0x4b6fe7a80, pNN 280 0x1d77b67da0, pNN 300 0x49ab483a10, pNN 320 0x9ab47e1388, pNN 340 0xef6caabcb4, pNN 360 0x103aef83312, pNN 379 0x1705869225]
private def k0NegRow_28 : List (ℕ × ℕ) := [pNN 17 0x550ac56daf360, pNN 37 0x1ec13d2b8f0a0, pNN 57 0xaf8ade7d9600, pNN 77 0x3d60bfed6180, pNN 97 0x14fca6809a00, pNN 117 0x6e3c326c200, pNN 137 0x22a96f1f000, pNN 157 0x9ba13b7800, pNN 177 0x2686f9e000, pNN 197 0x4bb3e2000, pNN 276 0x568470000, pNN 278 0x22679a18000, pNN 296 0xad08e0000, pNN 298 0x6ab23e4a000, pNN 316 0x1b09630000, pNN 318 0x598a19dc800, pNN 336 0x3d487a0000, pNN 375 0xd1cdf60000]
private def k0NegRow_29 : List (ℕ × ℕ) := [pNN 16 0x271509b2c10a0, pNN 18 0x929bdbe73f155, pNN 36 0xfecebcde3fc0, pNN 38 0x205b6a3317318, pNN 56 0x661a7d62a680, pNN 58 0x627452b447f8, pNN 76 0x2a235030d700, pNN 78 0xdbfbe09d4f0, pNN 96 0x1081f5302a00, pNN 98 0x13a129b0440, pNN 116 0x71591a4bc00, pNN 136 0x2958dae6800, pNN 137 0x2d9fd71000, pNN 156 0x13f5ee17000, pNN 157 0x1288ef5e800, pNN 176 0x5b3fae2000, pNN 177 0x83cdc2a000, pNN 196 0x3cd51ec000, pNN 197 0x6f86b86000, pNN 277 0xe5cfc98000, pNN 297 0x3f15e700000, pNN 317 0xdc848f78000, pNN 356 0xfdce8490000, pNN 357 0x1f63c72e0000, pNN 358 0x232272693e000, pNN 393 0xa78c5693000, pNN 395 0x34d61ea84000]
private def k0NegRow_30 : List (ℕ × ℕ) := [pNN 17 0x79997ae85f2a0, pNN 37 0x2cd66dd0b87e0, pNN 57 0x1052e85a61800, pNN 77 0x5e6af0481480, pNN 97 0x21467379f600, pNN 117 0xbb5e6d36600, pNN 137 0x3dc8733b000, pNN 157 0x1511d0a6800, pNN 177 0x5b3fae2000, pNN 197 0x1e6a8f6000, pNN 277 0x1687d28000, pNN 278 0x3ca87cf8000, pNN 297 0x5a1f4a0000, pNN 298 0x79a83cce000, pNN 317 0x12de8d18000, pNN 318 0x3eb1ec84800, pNN 356 0x161f47ce000, pNN 357 0x2b442430000, pNN 358 0x483b9006e000, pNN 393 0xe46b55f000, pNN 395 0x4b9222a2000]
private def k0NegRow_31 : List (ℕ × ℕ) := [pNN 1 0x10fa1dcd1900, pNN 2 0x5961f773f700, pNN 3 0x18668fb5ff00, pNN 4 0xeae471a3c00, pNN 20 0x338efb4b0000, pNN 42 0x548fae07c00, pNN 60 0x10568ab53b00, pNN 79 0x10c762669b00, pNN 100 0x99b27617800, pNN 101 0x1b7f3078800, pNN 119 0x8bc3f04e800, pNN 140 0x45c2af1ec00, pNN 141 0xcbae24ac00, pNN 159 0x27d1c9fc400, pNN 199 0x2c8e1805a00, pNN 241 0xfe99add700, pNN 261 0x4f900653300, pNN 279 0x4eb13fdb13e0, pNN 281 0xb6fe74f2880, pNN 299 0x1bd3d6031ecd0, pNN 301 0x152241ae18c0, pNN 319 0x608f1aad15510, pNN 321 0x1cf73be715e0, pNN 339 0xf2f78d370c968, pNN 341 0x16b011cdb8b0, pNN 359 0x1bcb105b9f7aa2, pNN 378 0x1c3b693df44513, pNN 379 0x1aacb55edbd3c]
private def k0NegRow_32 : List (ℕ × ℕ) := [pNN 13 0x1d22841bada0, pNN 15 0x5778bbd15430, pNN 16 0x8708acd8c318, pNN 18 0x54537f7ec1629, pNN 20 0x1736d1680ef40, pNN 21 0xdab040581800, pNN 22 0x9b6474b42d40, pNN 23 0x84d918275300, pNN 24 0x30eaa85abf40, pNN 25 0x35a3717da100, pNN 26 0x1eb60ebabc00, pNN 27 0xeade68aff00, pNN 28 0x7291f4a0c00, pNN 29 0x55ed7778900, pNN 33 0x7400947c5c0, pNN 35 0x165ac747f710, pNN 36 0x1960207b3420, pNN 38 0x1130d6012de24, pNN 53 0x26aadc29740, pNN 55 0x87560291160, pNN 58 0x276c32764344, pNN 79 0x14231d984b40, pNN 81 0xabb8b70fd40, pNN 99 0x57ebe2d9000, pNN 119 0x3dd1db80940]
private def k0NegRow_33 : List (ℕ × ℕ) := [pNN 2 0x113c81da20900, pNN 20 0x1b4464367b000, pNN 22 0x4bee09294800, pNN 23 0x3d0b40f91400, pNN 60 0x810a4fc42400, pNN 79 0x5d7175712c00, pNN 81 0x104c752f6800, pNN 100 0x41ee31cb7800, pNN 119 0x3397633b7800, pNN 121 0x8616e935800, pNN 140 0x1be3abed9400, pNN 159 0xf1cd6a15c00, pNN 161 0x2a6ef24e800, pNN 199 0x16769282d600, pNN 241 0x109356a6aa00, pNN 261 0x297058a0a900, pNN 279 0x211a145d64b20, pNN 281 0x570586eafc80, pNN 299 0xb02fb456ebfb0, pNN 301 0x86ad200a2540, pNN 319 0x23c1136be78f70, pNN 321 0x92126b9cba20, pNN 339 0x5177162c92eb58, pNN 341 0xcf31bb234d0, pNN 359 0x78f3090ddaac6e, pNN 378 0x15a2da5ca729e5, pNN 379 0x1ef5d3f768c3e4]
private def k0NegRow_34 : List (ℕ × ℕ) := [pNN 0 0x44e3d1d378000, pNN 1 0xb369ce282800, pNN 21 0x1f57811584500, pNN 22 0x4321c8eda800, pNN 23 0x36543148b000, pNN 59 0x1c2f04ce45000, pNN 80 0x95c8a1a90b00, pNN 81 0xe8662f79800, pNN 99 0x9d9a7252f300, pNN 120 0x6312abf63300, pNN 121 0x93ab0dc9800, pNN 139 0x6b1334c81b00, pNN 160 0x580938268b00, pNN 161 0x7f4cd6eb800, pNN 179 0x3ccb352a6b00, pNN 180 0xfe99add7000, pNN 200 0x4899d2924f00, pNN 280 0xcd1f504e77c0, pNN 300 0x233276cc4cfc0, pNN 320 0x29dc1653e4510, pNN 341 0x21c775af71710, pNN 359 0x57b736d7e96ec6, pNN 361 0x70cebc77c2768, pNN 378 0x2868715008ef529, pNN 380 0xfaaaf6ad5e9e4]
private def k0NegRow_35 : List (ℕ × ℕ) := [pNN 13 0x92bf8c6f1920, pNN 16 0x91e3e568e6898, pNN 20 0x95a38739bb200, pNN 21 0x5933f745a3b00, pNN 22 0x3e69d36b1ae00, pNN 23 0x3357415c76700, pNN 24 0x14d452117ca00, pNN 25 0x1480cc2b28f00, pNN 26 0xbe27943c9400, pNN 27 0x6d331d293700, pNN 28 0x1ca47d283000, pNN 29 0x327b82fd3b00, pNN 33 0x10eac05222c0, pNN 34 0x24402e66dcc0, pNN 36 0x2d8a3a4ad21e0, pNN 53 0x2b8037aea280, pNN 56 0x9670c0914750, pNN 58 0xabbcdbd41c34, pNN 79 0x714932b42200, pNN 81 0x3c28abbc4200, pNN 99 0x1ecd24ba8000, pNN 119 0x15a83dd32200]
private def k0NegRow_36 : List (ℕ × ℕ) := [pNN 14 0x26ce4e1def550, pNN 17 0x1d580fb58d0722, pNN 20 0xa80d2f82bae00, pNN 21 0x5bf55055b9400, pNN 22 0x48bed7158d600, pNN 23 0x49ce408071100, pNN 24 0x115bc3f7e7e00, pNN 25 0x1f23bf7237900, pNN 26 0xe91e4ff8dc00, pNN 27 0x6f590cf2a100, pNN 28 0x366bba992800, pNN 34 0xc3c0fa91db40, pNN 37 0x6922f13e75f74, pNN 54 0x41405385f3c0, pNN 57 0xe1a920d9eaf8, pNN 79 0x10af030266200, pNN 81 0x8dca43a1fe00, pNN 99 0x4898b6158000, pNN 119 0x330b60071e00]
private def k0NegRow_37 : List (ℕ × ℕ) := [pNN 3 0x53620828ec00, pNN 4 0x2c6122206c00, pNN 21 0x2fda6f19acc00, pNN 22 0x12696d82ba700, pNN 59 0xcb07122a5400, pNN 62 0xb5812adaf000, pNN 79 0x3c1a2cb76b00, pNN 80 0xd7bbb841cc00, pNN 101 0x56282068800, pNN 102 0x63185ff11500, pNN 119 0xdba5d39a100, pNN 120 0x5cef7b77fc00, pNN 121 0x6cf80bf0800, pNN 141 0x5e33bdc2c00, pNN 142 0x35b46aab5a00, pNN 160 0x1aec8a20a800, pNN 161 0x78ef65c6200, pNN 179 0x954c30e5800, pNN 182 0x18dd01f9ff00, pNN 199 0xd7645105400, pNN 200 0x9f200ca6600, pNN 241 0xeeb012f9900, pNN 280 0x2239d4b889060, pNN 282 0x1f1442787ec0, pNN 300 0xe8382d75eca90, pNN 302 0x9b654c5a79c0, pNN 320 0x3b3817e52ccb10, pNN 322 0x16568fc69b1a0, pNN 340 0xb48f3a12962ce8, pNN 342 0x2946e84808570, pNN 360 0x1b50d7bec8247fa, pNN 362 0x3892e0ff56b98, pNN 379 0x33fd67975d37527, pNN 381 0x2c4fe2c5ccb7c]
private def k0NegRow_38 : List (ℕ × ℕ) := [pNN 0 0x11ebaa8307c800, pNN 1 0xa8be5814d5b00, pNN 21 0x36753ddd14700, pNN 23 0xb293fc771800, pNN 42 0x1d0cfb865d600, pNN 59 0x5e9054daab000, pNN 80 0x1570fb2b37d00, pNN 81 0x31621db8b400, pNN 82 0x137c70bff2200, pNN 99 0x284a5dfd43d00, pNN 120 0x109a0307c9900, pNN 121 0x1ed4d5fc9400, pNN 122 0xa9c71a032600, pNN 139 0x158b1fc966100, pNN 141 0x3924c499800, pNN 160 0xcb5c71e0fd00, pNN 161 0x108805dd8400, pNN 162 0x574c3fd42a00, pNN 179 0x10a33be929d00, pNN 200 0xdb5983371f00, pNN 202 0x1ba03b15c600, pNN 280 0xa362b85269b20, pNN 282 0xaca971481580, pNN 300 0x37157802cbb710, pNN 302 0x1afa79b3435c0, pNN 320 0xc1eea555673bc0, pNN 322 0x38a7992ba70e0, pNN 340 0x206478592ac9088, pNN 342 0x57ae0b869aeb0, pNN 360 0x4434fd7dfdb8316, pNN 362 0x5f195364b3d78, pNN 379 0x69fdf365170613f, pNN 381 0x86e4608050cc]
private def k0NegRow_39_c0 : List (ℕ × ℕ) := [pNN 7 0x693e96c86de2affeee6cb8f3637fc58ce96190e77acc0d563e9d0eee887323ef714966eb8ce4fd7a9589add271fcee2761f6b8b4cd59fe58c58c00, pNN 13 0x94b6a4d881d1fdda54492d525aec145af3a5a955ae15e8cfd0c6f8b07a298a9c0084edd8e23bc7be8c3460d0e4707c64f516d36590b2e460fd8580, pNN 14 0x4c2b437fb8b20ab8b7e4f0c525667becda5fb0e88f27ee908866aee7714936090184b4f97ae08b682cbdd0546515978872e9402b82c80f2b6632e00, pNN 16 0xb85b33874fb4c08e3933e924ab2421df812d6798f824de249db6ed146ade8649477a95ae6fd6df53998811005f63028145afdfc8d8cb39d5fbb5f2bf0, pNN 18 0xa055a7ebe1b503959b26c38d44822249fecef86433305082743dd900d2cf6ef2e37e1330a7b00662f866e25213cc0297627251e4eb9886e5aed99b26cd, pNN 20 0x2d7327f6a4591dc379f0dab39bdc29e398bedef0dd4305631588ac4c142d7c44f1271e5b4a0758ee6ba84f98c786195ef7ddfe8459a762e5e3c6c00, pNN 21 0x9fd5d5937705333e0b4ff24e824d291090bec75881bcee268c10d801bb936bba7d31deb82e09e177111c8ec2e767fa0bb2dc11149bc79ffc085a00, pNN 22 0x16b4362cc5c38087e28984c5d7fdc7503004328b079698ef161dd0078f79410fdbc1eb4657a532f88280a5ac82dfc75493fc972d171e78f0076800, pNN 23 0xd4c014164a0c5b0217cfe68ade33d660f1a7900a5d19fd11f3804e97a689153111016aa5ad16cedc35ae9c48b619cbeef81d8bc9b51dcc2cbcb400, pNN 24 0xa3a02f8866a67aed9420a15289c72d1beed9963f0da4b3dc2fac874b6502f1943339b47a5a3065e38ae66fd979e888fce26fc28fc99d7c311db800, pNN 25 0x177e4894c84054fd2d319d0356e82bff23d4f606fe58504ccdfb2f1e6a7a0cadc37915e94a20c8e9105f57c42f4d13460ac0082758e6dcd3207400, pNN 27 0xdca5f496ee40453a9364804e5379f72f427f115bbf246cf789074eca286da259a2e334a675c96d60a13782bc09b429ae8ab49ad18a41439737400, pNN 28 0x23926f46ba8d6c78ae6b40f50593cc660c2f39cbc7714f85bb2b96f61cae4463f2b1fcaad1ad131a4ee9dd0b99862a3ea2c2af0fb3984127506800, pNN 29 0x9a2574ed4f3f3e4d6f862955d909361e7df4572d0aaa3768ff8af491300cc373a1c20e5829681eb4b9c8af35860051fa2c947d9a18013704da400, pNN 33 0x370dffc773a318e23ee8bcb70659197b6940758352a162486cf47447663d531f3f67affa287e640e83188cd18159d56ab1e241d2eeba3ab40ee100, pNN 34 0x255392fe360fd312661ee56f09d723fb7d7f4c7a31845f70c9a368bd5461314be1389c73453bf0c33e0f3943c9e0c83a4831f34145502835cceef80, pNN 36 0x47bb08d2193f1687f19550c59d47c379cd4439fef90fd96788fa16ef9ca0f1cbf406d55205dae50a0d2847adba0f6a9edf892906c9a2b5352e9f8f250, pNN 38 0x31426ca5bc473eac545f2edf62edd4e5a108505b688c02d3b0c39f925ae44a7a34408f967abed000716fa6d24f92fa2000a0bb1ecd87ccc8aa4cd972a9, pNN 44 0xec9f308f229d9f36312430a23fdf82b45c3d9a0481b5040a104fd0e471a58d0288ec254717bcb40b4e3637fe25ff00db4ceaaa1b6358018b86000, pNN 45 0x1273a825194633a544153ec6550de3e56ddb1bd6ba436ced71638b49bbb7c58a09c7fa0ef32cbf9126d83bcd125a2ea67745674f59451d9ebb7000, pNN 46 0x7ae9d7d85ed21fced9cd7a8c457dae4cc99e983ec5c220d5b3c4ffa8fb367f531da2678e595b12131b2a922a63aa20ba0a5afadc3077b12f5a000, pNN 47 0x1b965ea5cc34fac5a09068e083c57577b7898d77f4413bbe2697b899551cc3ab25f9e2e482379c5fbe252eea02fac5168d5d6d182bc65360ab000, pNN 48 0x6508f44bc5b75577d5885d599e57f4a4c6ce03b2d36260df020c5678533a9f8ed6723bbf5d31d7679223a23f1f278f93dbe88f7e151f96efe000, pNN 49 0x46881dbcf7fee6d82698f37327a7098f8b4682d3266c770a82971a0b8c5d998e8dda3673eb921cbeaa4e77fee57f86f455dacd3eccd0c3158f000, pNN 53 0x427bcaaccc7fc9226308838c57c7c09c7ae6834e0a2a75f6463e5afbb8afdee7a5929c14ea1fdf404b83e7f6f926e6951e0b71f6e31cff9f59200, pNN 54 0x10ec58848ff249c629ac8ee96a52f8872251b6570db14291e02537c7a5ba363f117948948a494440a1cc3ab907ad199c9496f0ed73a1f5a6ea9fa00, pNN 56 0x1b9827bedef0cd04b8837c0d6e36c59dd6c7063b97daa761203190076cffb9743189f7c74d05dbec404f9d353b298dbe63cac59736963b9cab2726a00, pNN 58 0xe16a7f3a366214321021d2cab040379d7476a5d9452ae3a9825c217bbad0a6622b87164e2dac7ca1081c427c257dd307578364ba4e31cba112445db54, pNN 59 0x65b88c5464a4b55384a4ef708330f27527bbc8246952983723e9a336496a5f801def7ac21935e2de10f4f8702deab5db6835cd0aee76fae448f400, pNN 60 0x564e46c3eb23f08c78ae730b11e207843021869de0848da18b757e925d168f283a196a53377dd363b19c1f0487e7abecf1c026ef44ab9a92b16800, pNN 74 0x798c63d11605a1c20c11a9fb7a9bdd1103acda2c7ac79aded7a88f547567457276d1ef9313ea07c6f0316a8994a0f270828b695ae036b8f649da00, pNN 76 0xad0c0172559ba3def8ecda219f274d259e827b22379740865e5eabe554f9951ce80b299c72694dc30e5c51c2eb5314919145ba9aec44d4d646766440, pNN 78 0x3a2d5bcb9925ba44351bfbcb927468b5c3174ea9cf5b6fe6e57b8f466a15da7b9442a290752dc6a9f1b5687129ae735515426e3278341006a22b8c336, pNN 80 0x17f54f8005f3dd32a1e56fb3e7f5341c8beb8447a1d357a103fcef41d4a37751ea9ed41abe0402b833e09afdeca8b9095d6e80e106f2029a699a00, pNN 81 0x1d09a8943634e2b9e377993441b9057202643786e8388dfd324bc654db58b29be27c309ee8254d80874d1fd1f6ae131ef26f8834234e53b2f67000, pNN 94 0x2999fd836c9a5f1f42c7c8538f519594ad0b1cd287f6e8c409510ecea35bd8c9a394b3acf6bce883dc88c6689dabc883a3ee09f47d93cf97e9a000, pNN 96 0x416513a3e9aa7820ea9b5439e560b7f0fff9d98550cff13d404baad118b5df377a98e643271228af1679883adbbe1a7767529969a7742a45eecf4500, pNN 98 0xc8e36bf4ae0efef5f012ab7138aee46dff07a4b0f2b82d8b4d0499b60a13d61f8c0468508d13a4d7e9fb84a6a042f9b96ea10eebad626f1d4c4e4c40, pNN 99 0xa12a1b1a81069e736b7ca87e679fbf83749d9873c22651be8d6f071c4c36bd445fa4bc0378d36461a41138eb6c4e8fccd1776256562a8d6128e00, pNN 102 0xfc848a7a2df12ebfcf16db22186dbee1501add21aff98b5dff308a639571bb41465b69fc8f7f03e65827a6517958d6ae97eb5622989c3efaa000]
private def k0NegRow_39_c1 : List (ℕ × ℕ) := [pNN 114 0x15bef926bedd1d7e7eaaed4f6196e50994c7dd3a2850642508438460fc964a80eb9a1a609015865e9c015bf25461937f9a333100568b4737e79000, pNN 116 0x1a5c683a7711446afeb35c70281bec4cd798031deeae1057310494ca423fa6a9b006fdfc7ad9e0df8e30e71c38411e96c2b0291747918fc0922e3500, pNN 118 0x1debab846a38eba790f37d729df5b5b7102eb42c0277181a5ace0af12a4a0257b113e88c5107b82eb6776b8644daed132bf8b081aded2c19d41d8360, pNN 119 0x1bd79101a1a7ff306094e8e3f9dc7ad650a7f458421dc9f9d4fbb15ed3f0c63675d969530c311e29da4991f675c087fe04b898dbfaafdd0eb6fc00, pNN 120 0xa12fbb88f8729f82a78b5a44bd672ba0d201126e6ef46843deb9ecaf020f8477a07de9fc0bcb6ab27ea74b87b73df8697a005c47b3fcca292aa00, pNN 134 0x50434c2936096c324795144d8dd024b2251f007966b99ab7ab1cc30e20d4ad7c71907b15424bd792899d44f8f0a561cbfc4896696488726b72000, pNN 136 0x9677301f43be429d45a67ea5abd197040bf7f0a1d8c3c794bf67c02f57b7cd4b98e3c98cae819a5ef11521883a068c89b6413a4c00d2a8ea6f3d800, pNN 139 0xe165e2745906a3c040f7521023409d0d17a884bf412a5e6ddb2de968a1d2242e9ab59ebce8f2a0585640c2de64ce16a35398b84aedca12348ce00, pNN 154 0x492c8b46a8bba1b29a44cac2b96b3b6106713f668d1650d3d0b731d2f92a7a35d80e874e276f4ee558c024b11416fde292d56db1c480db1bb0000, pNN 156 0x42c473221621bdc80accbacf15f6ff41405c25a1f346adcb8e0daf20d006ebd253d688223ed6904e08fedae89fa348ca6ab487eaeeb9998f44a3400, pNN 160 0xb5805c35a4bf4af3cce5d719cdcef56fcb6acb22f303f73b3205bc1cbce38b17af25b2ad4616b55314ef5ee07f99c8f2d636f0e3a894ed6d71a00, pNN 161 0x152742b5c9d81f4efe610be23ffb4f6e4c31343828aba2584a358f3f29e8582baa152a1cb2b6aa47d64504fe0730265ec573960c0e3a52cffa000, pNN 176 0x1384f229abed203d7ff1e46ba03a723108c43d39390bec745a098c442c5830179c869251a86f74594af309949c9b4e3543bd1d0823d3a600ff4d000, pNN 182 0x11d235919662db2eb1bae1e9456daf484eac4b07f9ab75a07ff5b0f29c07fe88baac50c4fa2e1d515c388bd04c69f3b0a1e160e714558bc32000, pNN 194 0x116f9ad09955d7f88a12c232b38b15786bf704fe39338277b5df87bd7ef878d840ac08ad624581e3b1b69bff39b330fee78837051259fe49a0000, pNN 196 0xbd1946e78b3755b3b43721695685659d742854aac8707422a6db25d4e4e0fdc6007ef2c57c6e5ca2160b129b4a842e2256bb93591fb2cc3459f000, pNN 199 0xc9705bf329286082ecffc7999cfa7c4df6c71347c1e3c4cca98d569ee0f58d23af8297854e6216d940c4a36ec563c83690d5713a78a93c259c00, pNN 200 0x5eef5fc67bcebe6f7c057aeea09963575bda83be8cf66e62d4af4160ab32e7f4ee53c231a7ad6daecbfc5078a91da8fefb5b7474a0e5e0b990a00, pNN 274 0x7324a798c22b3e9da700ed33ff37d2aa5b17161d2c1e83a02ad463488ff5f57036937337bcef08cd8b7963b598fd08ee035d1a513686ae20000, pNN 276 0x4178a29f671f10d54698eaced18fbe8725946be54f9d7797d1b88a8cb6777635fb95b1f9246d44dd513e9794682188b444f4288488abbbc7384000, pNN 280 0x1d4895d5d54f5728fae8a1ee60a7b694f43f6295eaf9929927a2cfc44b431588b6ab79f6644c133e7bb367f33c3c05148c5c6a743844478cf0a600, pNN 294 0x5418ef6f99692d14bd60eedefea0c4006fca2aa8c07189f91aa0451fae043b739864e0b1490c9829be4e0749e6f25eb3449c218af47adfc318000, pNN 296 0x44e31fcb65fe5e9a4a2ca6af4b7bca7a600bf2dd76aa55e55066d3c6989d129b1be9e187a59a0c2dab8dc5e791a394ed90df73a6ceb6bbf3228000, pNN 299 0xc3a3e0f1ba652bbefa1a535b88b5cf45fb0d37c620d88fbdfc3fecebf2c96f1957eb050f7dd8ba6c0d1f631a79dbb397c215ff8749f5386483a687f0, pNN 301 0x134fbb2c4f48ec9968f994f8aa640680b7317aed5cb7cd8d4bd7f266a1776ab1dc83e0ebe6a8fa6813f96f32d6ea76723b9f9d508e005b0f719f47c0, pNN 303 0x1e4e489bf7fab57b266e4bd4d591b9f96e29a0d77f83089aa176cefd37e42aca7ccff133b2b0f607b1029d2df652ea66f1e4d06bf97715843944100, pNN 305 0x2f3942ba50e3feb23ab27381f8f95c5a40f5e46c38c38594621aab42eb5edd1d5ccefbea1e38c42e9c5e6167cd60553b28dcd4d5ab0a2169d8bc00, pNN 307 0x467cef2dab9ec5a40c825cf20c374f40f856911f726156d98a130bbe91b348f6e3eadc4c01cdff6666cbf876e3fe689aaf8c9a2f891d21ac23000, pNN 312 0xc9ea786f3e8ed5021b06cb3036aa31fb5fcca8212066f198a69dc21b16ed4736439efdb49c139abf4253afdee08bed04ebccb2682869aeeb4000, pNN 317 0xd279ae95cafd43faeeb999414157d1b603c8c3c6ce368b489ce8afc51d3d88cb17caf99acccf6c704d0c36d91e77fa379fd9230c7b2f5359498000, pNN 319 0xcd8bae369a955985a29de8ca71762cb4bc202f625f9efaf2b3509d4de4f4a4b78ec7638edd475aa931199c4a0c5884ee086c40e8f7de601820d4a1960, pNN 321 0xfac675fcde38c662abed7236732a56dbb7255b48cfbebfa416237921e48574e2567459f4453e0b830b7d978478e02aa181e2746e5bca60d0e65b70c0, pNN 323 0x1181a6fd2c9f450cc9326bbd1144ff6c8e7338603f1ff3084ee9ea32e26e8e86e8bf2babd597bf39e5757dd7333849dfb691636aa9138819e8c73c00, pNN 325 0x10663f347ee6fa84abe2378ba75acb471ddd9c6cd31fdff94840b2841a81d435abad93c79943b016fdde389c80625d079ad13101930c7c6b35f9c00, pNN 327 0x8691720d3b656fbc43928ded80cdbec4473adffba9c759f7d6bc65fdad86415614b2a157d47a9da803350200b36800fcab8b513118e9443698000, pNN 333 0x20692a6ad2a0b1d0fa80b48184ae5c942d22e0874959d5ed996a2f03798bd4fb9f48e854610b0f9b94441438797a96cfc2843efd6d22f6eeaf0000, pNN 339 0x7bc3e189e18128a3f99d083702a1bb7bd38514b6ce17cf77328e2786de98e7d5a447059754a81217ac1c30e1e61c1367e7645316a941dfd3e34535dc34, pNN 341 0x7c7bd3057a1496808bd4b308a8ea145686aea22fa44ec1c26513073b6d2c7134336d65385ba22852667ecfcfeb870dd74b511b50996eb5d51387e5ec0, pNN 343 0x70305ca7c73c0a754157f391d66674aa937e7537d92a9dbc51180ddc05bc878e2656c5b625a64dd860a254007cf3b5b990d9c65671d0d35e35ac9fc0, pNN 345 0x56a78920fc1593bcc441b220bd24d8925fda345179eb0e9e1c3549e0092bba0806987f6e9d91fbd8ff56657c5981f95f034c2a8b8067f15635ba000]
private def k0NegRow_39_c2 : List (ℕ × ℕ) := [pNN 347 0x3af7e783affd75fe73f9ac8ecb9cfaedde1eac565ed312e4c4f7a54ef92d11d42968c1cb372b719efbfc692eb6f0366a2184e55e7bad4b955ca400, pNN 354 0x441041cf7e23d4a9b32d797ca483bf378b390b15f37a806c067a25017c36035b9e05350ef97c9b5ed60f44f3b6321e23e17a18e0e0102c26b1c000, pNN 356 0x9f13c23a386a6a12942790075847b365d6b38cb70917a155acf121802c96d37f11b61a79e6af089b8f9340d30a02ca4015b9e761da49e5340cc000, pNN 359 0x38b887b919d4287bdb728d26b71be8e6aaa3dbc769cc9b5c110e33c38b22a42e6584546b64973360c69642551223bf80503ea3418a205dbee51adef4764, pNN 361 0x317ce101663192cb382337f7b42c39e39b6ac3077068baffcf4e236b050748337a16f50cb982ad164d00d571cb42ec7e120090c37a3045ca12c2a09360, pNN 363 0x272320b2cd628226a67294789cd7e9651c0c85fdb94a53ab4bb21c0ccc71b4104f93df9c8e2ae5b6b851ef8ce6e67a96afe0917290dd1872843ea4840, pNN 365 0x1c27f735a9f63335fbdb73cbac896b747356472851c8460196f319397f590afc48d2631b27e83ee46a08cdcaa5de38129a14afa7dc588c0569776200, pNN 367 0x13ab637c8959e1873fe7a87a91803583a7c1bbb5d31b6e5d181b83fdb7f4c1b4ae2afa7a170a78359527e100916e60b58df331515d4776fd73a4400, pNN 372 0x40b270f1c3c38ecbd2caec6adef85320852deb2efc4d77e746432f32ff9dc309ab18720980bbd74caa095268fcfa19452b2e9f87c30c2bdfbc4000, pNN 374 0x1b39dd38756896abac51bda30743bbe553783e4b89b879d659a130baee89a24baf670b7f6d557c8d4ffe9a707ab968c4ccbfe994a6f162aa454000, pNN 378 0x11a842897b11a60d118cf7d0ec6dfe6946c39e0a1cbbd79420997effdb29d2dd45d9da7716c968d435368728728f0c65fa3787ad85c091ab6bf9c8786a31, pNN 380 0xa77914fd6552c9a7346ee7abd23619fcea3b577bce8f689d279236b1cb548e07f57e08254a1ddabbbd66d20e67ef7ec1649b72892603d4ef79ead7dcf0, pNN 382 0x280b950eae77b6a8f88dbc284aa3d8140b4526003c98ece627c30f75df828f64c24dad164092ae89ed4b86692081284554f1970c0d7a87fd3a6356c10, pNN 391 0xca5121274f7dd40b67a521d0abd1aef176b783a2cc4f1264bce2cc35d49e8ee72edcb738ca4f35057da3fb6598517d80388746c8483aa3b523f1f400, pNN 395 0x1c95a4e0758530a08eb7ead27caa1569dec796956c8b8da197cf4522d3972aae8d0818d62d19a705dac619299ce953010dc15a87155030ce51cb281000]
private def k0NegRow_39 : List (ℕ × ℕ) := k0NegRow_39_c0 ++ k0NegRow_39_c1 ++ k0NegRow_39_c2
private def k0NegRow_40_c0 : List (ℕ × ℕ) := [pNN 7 0x41217cd4deb6e268cff05b3ccbb315db9850f5e7f801defab789c7d3527fded223038f17f3619d973a732dd7a0820066af068e4e97b57fc640e4c6665000, pNN 13 0x318ef43c6418ec466b1ba08fd2e12c5d9a0291446dd29147cd64f568a11f7ac5216911269613c5da5b69c884a591cce280c808ac39d9b5de731fb3ebe800, pNN 16 0x38b566a648f50806ab4c6f6f273a552b5c253cf91e5d0a4d24aee9240495e680f0b650646b8e8e4a8280a4f445dcbc057344d84c3759eecfcd41e70df8dd640, pNN 18 0x35256d2d14041243edc1d1d1df57f57fc4f58dae53d8e6474928e60ec27067b5c76d19eccac989f9508e0cd8472c5dd0919b495d4f580db56b14101e8b5510f0, pNN 20 0xd6980b4480935bef57ae3a1bfa5657a774ce720df978a75398cf1be33f4e258347ee564c4e0b893cbbd86a4b201afccda2a62e4088194239894c93d15000, pNN 21 0x23fbd8360098f847e464f3671fbab867824fd9521d60bdcfa1e0a05798e75c641c02a7eaaf57c1cc047db9bdf30574ffd660a7dc533283aa4a4cf3212800, pNN 23 0x30724add6a1302cbd0443736c65f1fdb4b5008fc133607487045b70032121a2ef9d6c2805ecd3ea514223c9c3f872272ab636d6537714207579ea2450000, pNN 24 0x3d3a6e7ee7b6927934513fcc6168ef982856dafaeda4705b14e4ea791d85c093870664198cb6c016aa574233e0fb5099da83e1cc85a2f652d67bd757c000, pNN 27 0x61e58641e2cb7ffb74ec0ffad1c673f4dceb2545c910bdaac8ee84b3a9802d30e3358a3c1345bb5e1b5df02f6d64ea44dd1da4388f20539aa6472b20000, pNN 28 0x14376f21547bd385ce3a5bbfe328197cb513539b5a5fb758684220c1c00618e0df84ef2ab7c609d81691298529caf3fec6f3ca121983e19e1507fd478000, pNN 29 0x21a8dff1c8c6891981171c1848fa4eaea575f57dd9c6d9cff349ab7cf1eb7813c66dd2836d579c478b99399304f967439beb97b30c56531c00af49a8000, pNN 33 0x1675d6fc05bf40aa1130f5d73678292f482619d37ff8c962490fa1665e7d45d20d16bc17378f604de81929dde2540bd389c9d3df92949ccdb19ba8fc7000, pNN 36 0x169407d6d910674ca28eab0cee879637833423b64066a01afe8984087bdeb8e28a72a9b1cb372f0113bbe93f243d6ea674c052e3e183ee0f160689488295940, pNN 38 0x10350f961b21b0bcf0dcefa527d8051ab270a9f60dbba797c5c2506b6cbf3ab7e9a641839517e21e5c33a967aec3cf78afb3ed68246fe72df0336ba42f88c9bc, pNN 42 0x7a1fad374ceaabb65b44f7c30bdd796f696fa7b11c12ee5946e7919dc73a56293ab8dbe9fb881a34e4f73d579dcf59e649478af0fe8d3087025ecbfc000, pNN 44 0xceb9cab41e774d2340548608f5a67f69c73fd13eec14261d5dd05accb1a54aac010610a5c2a90768877b298874e2a604adb0cd0c591e8ea1cbcaa098000, pNN 45 0x10584cf90d627bc046cdfae2c7bd350f7e31453cb30b42549829648bec65c0d39cad94ac318be165b087e5e51ced565a53b2d39072c7f3fdbf9394e2c000, pNN 46 0x51efa0249f66a9c1d9d9fb149c09ee943a1e7542f4853b3c52de9112f700545b7b9440e438493a6c4dac18c7ee770f2d4f1bfc49620fbf57ab862288000, pNN 48 0xab625f3657eaf057c250427b80a829ba8b9b041b872c18f55baa55764a18709d5600d0f539fb7354d008d7697ebad69773e5011160709d4e8e89498000, pNN 49 0x2b3a5f27d7a4cc22ecb705b16f723c50e009cd3aa03b1fd0662f81aabb651f34e05d43432a2aaff563fbf389b05b7e71e303e77148dce29795e1491c000, pNN 53 0xa3bdaf15168af801122fda04c2cfd8e83c58c730c46f47b27649c173d296ca9171b1a8f5d91873f2d3ab804b3cbfefb61c007e715fd241a976ee7b7000, pNN 56 0x8dc648dff30bc36d9df03b607a7b16af4bf25e642d8849d410c373645338d2279e16eec3b4bb9f22bb96310fe0b2914f03ed7d00ac3d8d5574f1b7991c8a00, pNN 58 0x49ad1de428e43d85922d71b97e6b3a30d83049c045d2e40d670dfc3567f11aca2f7ef8d13568be385dbf43f78c786c982e9cee7c4eefb81a026a22b1a906310, pNN 59 0x2df5721f19c61e8c88c5bf09bebcb2b599cbfad04a6e269dc3f4a4ea0e823eeb1258a272c0ffd74cd9236124178912442c9845a2d2c575e8510e91f1e000, pNN 60 0x2c355a68f3f3493846ef2e28afdc825cf533af1d4d7167396ffa0bdfc50abb5d24941126529eba650409c1e750911119bb058c74fe3f69f20861137e8000, pNN 76 0x39069741d41480a47d0ac7a985472589a136e906236519f049af86db831a85b9d4835f861c7b48c7b9edbec84fa7e39d7da9e17cd43717c667769fbf91bb00, pNN 78 0x12e05433c3b2ff76527578afe5aad8d578135da62ead5f84391e60c3e36c9258ff0c9e03e75fd2b00fb834087164238090517906dbc9493559c797f7b9101a8, pNN 80 0x8f33459d347f3faeefdc49782e1e6d76d457850b8f14cf0ddf6ce7d4fc2a070988b52dea91d26d05f24afc914eaab666b8911d337bd40f0b8e02b565800, pNN 81 0x9b80fb6952bc08ecebab04239fe3ee90f7630aa97a256b500429f512b53f13a7099bbbe4cb1a716f6506102ff3fa28223c79090fbc7f80816b9a41bc000, pNN 96 0x15ec389c499ed4eb7cae43c0ac4aed65e1fd1e44ec42dc3646f8dbb97ba42bebd99408cc4cb1222f7cee93c8e26712f72cc1fedd62860a78c19585d66f8c00, pNN 98 0x40b720d83424e919e611d6fb046700c62b45faf73544f4097f2c483866acc36287054d5bcaf07fbfe0791138137f9804e9ce29a34bfc278fcb9c3ff32bfa00, pNN 99 0x4ffda301f12538bf45dd9d5b02b784ca3419f714e083a96f5ca1fdeda9b8d0d3a9b785ad53c6ed04b89d7d751882f61177787bd5c68ef174193b8303800, pNN 101 0x96ec1edee929fc5defc1a43a0306808d2e9151bf97380f52c567df3d7720272d6ac4f2320b5b6cface043c072910023f25ac022a8bba4d5c9ad2150000, pNN 102 0xe91f738084fc7da85d3ff476e76a5d1468ef51f6b311b919102ad70b390d61e1801018e442f7785862e07a1a493faf3be3c82c261f359292f09ead8000, pNN 116 0x9203d3d314b356831812f37d4bd4884d493bc5d90311e57087eda45f105090b9586f0fe4784523896aecacbdecd4d23390aaedc0f48490fc455af21d10400, pNN 118 0x97f77f58d945940964e3090563c856d827fd882a9ca2694b4d05d4b7646de31059e2516d7594ce9993f201b0e300216857899389f38630682352fb97f2a80, pNN 119 0xb3ba8e8a6c73edfd0256e9c20db3c6a6145ed9f9d859d26cfff6fd302de51180654b7540bebd28ea8d180ac6f1c8e308885aa415621c0b260f6c05bd000, pNN 120 0x44371032a30bfccd1de20f0d9b8de6eab3c80467d81ecc98b5e431f6ab025dc7f602f3863b238935c559df15b10c095b62936675f5ed1b92feff1339800, pNN 136 0x347ff3b514f3ba03816260dd61dca84609fcdab206aacf223df8dc4ad63a3e411e90d8a442209d161d1d64669eea6d38fc182787e8b4b62e4e28c26ce8000, pNN 139 0x4071219f1a751c2d40017501797bcfe8ed7bb69b8896abe6c598b93e0d97a247fa239a485f303c92648b92abbd71eb76398be5b7cdc558b28cfd792b800]
private def k0NegRow_40_c1 : List (ℕ × ℕ) := [pNN 142 0x6d06b8389e067c6b37fbc014e1707ef71bb56e660cb8fc799c6d19e7afa7a0e7607097c39b1f9a7170672b24bbc59a02ddfc610a593ca89c3e0008000, pNN 156 0x1855a47c15214e234658c9d95bccda112924ee18731e0ac86774a8a8090760cbf08a3a06bce6225b459007d4360653bb651f374e67155f5be624c185a7000, pNN 160 0x4656728750ea7f32024208ef4b301d9b4b801c0d8491c604eeb4466469fe2210a9a3d115bc5bd1025a968985c191f1c0b86bc5f8ccf77ab77933ffc5800, pNN 161 0xa0492b867383036e3b68e1593a5b73d35b4cec2d4363e0665c9eb90ed30205c5a56b6d35456905c8db7561245c1f3085f7ea5c6e91a1ac6a99cf4f8000, pNN 176 0x6f7dec68693cbc251a8925f96da4ab081edd5885ee233d15cab87922476ecca0d07628b8d23a4388ee4bd7df426e8a39be7e0dce0772e6a168a87428c000, pNN 182 0x12c64d1d44dfb7a4dcd727e8d910349223c566de5506a62eab4ae349248f5a51f964817229b046b09291d2bce069cf1a9fd5c6886a091a9eb6fb6b8000, pNN 196 0x49508a57b0554f831e6abde732075c0a03975eb2f6102be140079ff83b5abe823095b0c8ea4b20f7e0cc5402d11a080bda3e8a2e94fde80bdf363aed4000, pNN 199 0x13ec815b51f24d6519451c159da4308c5e695338edcae0ade7d94436cff13fd10d4ce742f1c8edf65825eff0e66aeca101d65e48d92c0979e14bb233000, pNN 200 0x28e4232a941aef543f67cee1e619df7fa4ef4592b31f5d74a0e0a60bf9c3bc07cb784ef6dc30ee3af85b8461acf0173c3dbbc98c5c5f1aa21014dea5800, pNN 274 0xa4092f59ad1958922a873aae494fc12761f16196556b5c642836c13adf4de63b075003ddd4ec91b6c5e43a6479096525c7b03d7d6930e03dcc58550000, pNN 276 0xb4147b100ab4d4b0058846cca22f34b05c8408d9d347d1f260b2832fdb628e381f8ee5903c754535ff6633a20230935302b7bd7b4810de0777b8ce90000, pNN 280 0xd6b6ce8251f803612082e8754fff8019582e7af2d7aa71a7e7a1f6e61c6f1d230b43069f62d0b8150a3e1ced114f6b7c69911832c894f8f8895ee063c00, pNN 294 0x63867f9e0247d14928a9c2a96d6334a823c0fc239547106933f94e4d2a4d396183ba433d134e5fc17a4d46745fa39e4a38e281b2721e1c2a96361920000, pNN 296 0x157c804bfc653e362c527d2d29f3bc63407a18deb9af363392312319f361370b34b68c7689b042241c4763bf5ec43abed6c826582dd512f09dedb04e0000, pNN 299 0x252188a479c744683482217cd77913dbae8f449f319580a56ebe94730f22b4ec8896819811d9a81645174687191325fda886e3ea505c8fbffc75039f6c480, pNN 301 0x49cfb689bdb4f878f02d2a414d421381e8d7799bbe8d5321e7975ac80d8ad7d295fac6f89f0b0230474f96e78ff0b7b8be54d32c149e5a64c6b6dfb2c200, pNN 303 0x7b41b43c1a67a61a6c851bb8c24a9f3f8397d88175a8ee5631ab11240452adf82975acff12c1686f6c974c7da3f934c9ea66dc1712056ecb399fbc71000, pNN 305 0xb3250b8894b991ae04f08fa51a3a7abe6281e9d3965f5bc644385d765188703a2e63b59427d65bc9876f9ff9020dd2448cdceb8b58d8bc079e4cbe2000, pNN 307 0xaab66623e728d032287b8784b320a5c2d962c8240c399da496f563009d5f27d41c6d3cab56e7e2aa6de78e242d4665d31738cc858f5d9c4e3a9898000, pNN 316 0xf7aff921c67646dbed39ade120ac446149d09eec0e4322d51a6a8e48eb5781d9771f423313d64fad05ed7925fa51f54d00a476cd02d488b0c6a12630000, pNN 320 0xb9da9cf0ed1c745eeabbb0d714845c0f529e9381afd208cf4bac2c57c05fc1f36560df5ca73628a1e638bde39259520ba8f99948c4cd8ee02b75941e12400, pNN 322 0x178cb3a294fbd55963d4013300488fbca7a9600a489828a70baa5dfa9a23a624b322b272ed349b1892899239260c855ac14e4ea5ef6a099666e37e9872000, pNN 324 0x2dc0abd3e49bb7297e8293f6fa07473433ae77ca66e5ac3201af463b7af30b788eb1ab6cb242be59c902c19f4e103f8e2c917bf4b799e1c3e1deb5322800, pNN 326 0x4f947961df86bcedda7b87c68c293d27fd3eef5d231549289835e6f7803786b0bef4290dadbacdcd51e323461c895837587fe788e599be3a348c0dac000, pNN 328 0x118adb52bc252b7de692e6910b39a935482b16bfb994f7864e9bbad74865897bc8da061b06721e88057fe6c12561c3ee898778ab9410258db2f310000, pNN 333 0x180c66a5760f0220b44c3811ff4e96ca5d3878ba23f0d82dbd971a8c4e030c9be078b3dc704af3fbf1e85389f6cf109d1d4a74b47c2a2c85f77099500000, pNN 340 0x9b7baa7a19cbb346da1599199fa96daef34272ba7aad11968ce7f9292f0e1aa6dca323eef9715a29c5c3a9d11ebf3a5bb26cd6338bf5f19f811c74d9d4e780, pNN 342 0xa9f1a4a13707edad27cafc656e479737ffabc85b15cf146fec3829d511d5d8a46a211683e9752e68966266ee4c5a11252a31d3e223b3457873f8c8a7fb300, pNN 344 0x71d26f6b65f71d207dc731feaa9d601a5c9175666f14b893df228431cc946849b74d5acd51794c44562ebc4690afa7ea9efccc9853b4b0afc7009df7f000, pNN 347 0x4ce2b0978a0b7af70968d4b46cd9597adf9d9e9a9f53f8d147e428d8c1faceb0b1200955683e86241a464d60907c02609411eda86995d8afb2295f9e000, pNN 354 0xc4f5a5f893a4392f6c0237f9c439dac13943bacc6b15a5ddb07ee1690b13a4cbb1c5270b8f8460ac58115968bed9aa352e053132b2dbd816760da320000, pNN 361 0xa25e2903eeb5228bbdb6a885eab8b232ecc946bd614306429517a9d864dfbb86bf145027aac5e205f8a18159eb6905e421ea9315e0141fc3364c9f66288780, pNN 363 0x1d501b38d646818f49a68ca80a031e04d676852aafe507ef0212b8cde05a00dce6c4600253d1b5355162681be6d882eaa218608292174c2d42c84f3fca3300, pNN 365 0x383b2eaae81d2c5c904eb3ff9d7915c9372eb8aea41cb645c41c70abfb4793ef398c5321ebf473297ea4cce3b1217d41b84470809d8fc1cc6a517b2317800, pNN 367 0x52a991b47350ac52975caa890f4ed76cac77acbe8896d63c40c01f4b3446d5195d565f68abfaf531d7303212a927ae401629ef638122bcdfc16d17671000, pNN 372 0x23b5e3ce328fd9695ff295a14688b175532826f6838ccfa69a74b0be295693f263e81381357c3011382f0cad88d2d3f6ba1e170c0dbbdcca799805260000, pNN 374 0x36e306614fe2bca7f88223ef54d686ac943e60659c2288a4c3f04610fdde21f1ed3d2d6bd7735dd5b3621c76e13aee4c3b68144e6589b5a9626c62860000, pNN 375 0x9bc652da988504991f3a22844816ab1bbb1af8c645ea9e16297cedd9d4f28e9998f216ea5a7b633c9e1d74d3bf1ff460e49c8ed7a4b6d0acfff67c940000, pNN 378 0x258a6633649ee5d6d89b4d5ca294a0232b4fbc3a96c25ef5e6575ed11cda0ff6e7a26154f65847cb06a4bc32346a23dcb2aedbd61a7b61048dbcaf93ecf93001, pNN 380 0x3282aaa4d5829930a3f1927d5633a6064fd04bf20cdb69f030bce1d296f752fa6d56184b1a0273509171b41bfdaea9bed79c8cccd1c44e214250d3d8f41a038]
private def k0NegRow_40_c2 : List (ℕ × ℕ) := [pNN 382 0x12e9d4aacc1677c5dec26d6fb8cb8ea7048e071a040ae6fc728a028314a2b2743cfa72fc9c0bcb6b362a9f01cfc14a7295f7bbb6c7386fa2d2cfcb3b9d9840, pNN 391 0xabf9047087ed3cf55e5c0055101c05dc51f368a2b6643d3699e45a4ddbb5be1f834ae419b0e20404ced2280b511cd622616374f5231c7ffd036c8ff582000, pNN 395 0x16c3261730594b711a047da726815b313ebbeb1fd761332644cc67ef2411c7edd2ea3240baf9dd624770a9df6e9c16bb34c62d25ac892d1e9c451fed9216000]
private def k0NegRow_40 : List (ℕ × ℕ) := k0NegRow_40_c0 ++ k0NegRow_40_c1 ++ k0NegRow_40_c2
def k0NegTree : BTree (List (ℕ × ℕ)) :=
  sbOfList 6 [k0NegRow_0, k0NegRow_1, k0NegRow_2, k0NegRow_3, k0NegRow_4, k0NegRow_5, k0NegRow_6, k0NegRow_7, k0NegRow_8,
k0NegRow_9, k0NegRow_10, k0NegRow_11, k0NegRow_12, k0NegRow_13, k0NegRow_14, k0NegRow_15, k0NegRow_16,
k0NegRow_17, k0NegRow_18, k0NegRow_19, k0NegRow_20, k0NegRow_21, k0NegRow_22, k0NegRow_23, k0NegRow_24,
k0NegRow_25, k0NegRow_26, k0NegRow_27, k0NegRow_28, k0NegRow_29, k0NegRow_30, k0NegRow_31, k0NegRow_32,
k0NegRow_33, k0NegRow_34, k0NegRow_35, k0NegRow_36, k0NegRow_37, k0NegRow_38, k0NegRow_39, k0NegRow_40]

def idxBTree : BTree ℕ :=
  strictNatListTree 9 [358, 395, 0, 18, 338, 378, 394, 38, 379, 20, 391, 392, 1, 58, 78, 298, 357, 380, 381, 278, 389, 17, 359, 390,
2, 59, 98, 238, 258, 382, 118, 356, 375, 385, 21, 37, 40, 158, 360, 16, 339, 3, 22, 60, 79, 36, 317, 340, 374,
15, 319, 336, 355, 4, 99, 14, 57, 299, 361, 41, 316, 373, 5, 23, 35, 77, 80, 119, 297, 320, 354, 362, 6, 13,
24, 100, 139, 279, 372, 34, 42, 56, 277, 300, 341, 76, 342, 12, 259, 335, 7, 97, 159, 296, 353, 363, 62, 371,
11, 239, 8, 10, 25, 33, 117, 120, 179, 219, 257, 280, 364, 26, 140, 276, 315, 352, 370, 9, 199, 237, 32, 260,
43, 55, 81, 321, 96, 343, 137, 365, 366, 157, 116, 314, 344, 369, 31, 240, 27, 54, 75, 160, 217, 256, 301, 322,
351, 368, 28, 30, 180, 197, 220, 367, 44, 101, 63, 82, 177, 236, 350, 29, 74, 200, 295, 302, 333, 346, 136,
345, 64, 102, 156, 275, 332, 45, 53, 121, 216, 281, 349, 348, 196, 313, 95, 294, 323, 347, 176, 46, 141, 52,
261, 73, 115, 282, 312, 324, 83, 274, 65, 94, 122, 303, 72, 255, 262, 331, 66, 142, 51, 114, 241, 304, 47, 161,
84, 103, 235, 330, 50, 221, 135, 325, 48, 181, 293, 311, 326, 155, 254, 71, 104, 242, 49, 201, 310, 70, 222,
67, 93, 162, 234, 283, 134, 273, 292, 305, 215, 329, 306, 68, 182, 154, 195, 327, 328, 85, 123, 175, 113, 284,
92, 263, 69, 202, 272, 86, 143, 112, 264, 309, 214, 308, 105, 124, 307, 174, 194, 253, 291, 106, 144, 91, 243,
133, 285, 233, 290, 90, 223, 87, 163, 252, 271]

private def k1PosRow_0 : List (ℕ × ℕ) := [pNN 358 1]
private def k1PosRow_1 : List (ℕ × ℕ) := [pNN 395 1]
private def k1PosRow_2 : List (ℕ × ℕ) := [pNN 0 1]
private def k1PosRow_3 : List (ℕ × ℕ) := [pNN 18 1]
private def k1PosRow_4 : List (ℕ × ℕ) := [pNN 338 1]
private def k1PosRow_5 : List (ℕ × ℕ) := [pNN 378 1]
private def k1PosRow_6 : List (ℕ × ℕ) := [pNN 394 1]
private def k1PosRow_7 : List (ℕ × ℕ) := [pNN 20 1]
private def k1PosRow_8 : List (ℕ × ℕ) := [pNN 1 1]
private def k1PosRow_9 : List (ℕ × ℕ) := [pNN 357 1]
private def k1PosRow_10 : List (ℕ × ℕ) := [pNN 393 2]
private def k1PosRow_11 : List (ℕ × ℕ) := [pNN 389 3, pNN 391 2]
private def k1PosRow_12 : List (ℕ × ℕ) := [pNN 17 1, pNN 38 1]
private def k1PosRow_13 : List (ℕ × ℕ) := [pNN 359 1, pNN 379 1]
private def k1PosRow_14 : List (ℕ × ℕ) := [pNN 238 1, pNN 278 4, pNN 318 10]
private def k1PosRow_15 : List (ℕ × ℕ) := [pNN 78 1]
private def k1PosRow_16 : List (ℕ × ℕ) := [pNN 381 1]
private def k1PosRow_17 : List (ℕ × ℕ) := [pNN 375 1]
private def k1PosRow_18 : List (ℕ × ℕ) := [pNN 337 1]
private def k1PosRow_19 : List (ℕ × ℕ) := [pNN 2 1, pNN 40 1]
private def k1PosRow_20 : List (ℕ × ℕ) := [pNN 21 1, pNN 59 1]
private def k1PosRow_21 : List (ℕ × ℕ) := [pNN 16 1, pNN 37 1, pNN 58 1]
private def k1PosRow_22 : List (ℕ × ℕ) := [pNN 339 1, pNN 360 1, pNN 380 1]
private def k1PosRow_23 : List (ℕ × ℕ) := [pNN 22 1, pNN 60 1]
private def k1PosRow_24 : List (ℕ × ℕ) := [pNN 317 1, pNN 355 1, pNN 392 1]
private def k1PosRow_25 : List (ℕ × ℕ) := [pNN 298 1, pNN 336 1, pNN 374 1]
private def k1PosRow_26 : List (ℕ × ℕ) := [pNN 3 1, pNN 41 1, pNN 79 1]
private def k1PosRow_27 : List (ℕ × ℕ) := [pNN 3 1, pNN 5 1, pNN 7 1, pNN 9 1, pNN 11 1, pNN 13 1, pNN 15 1, pNN 17 1]
private def k1PosRow_28 : List (ℕ × ℕ) := [pNN 15 1, pNN 17 4, pNN 36 1, pNN 57 1]
private def k1PosRow_29 : List (ℕ × ℕ) := [pNN 319 1, pNN 340 1, pNN 359 4, pNN 361 1]
private def k1PosRow_30 : List (ℕ × ℕ) := [pNN 2 1, pNN 4 1, pNN 6 1, pNN 8 1, pNN 10 1, pNN 12 1, pNN 14 1]
private def k1PosRow_31 : List (ℕ × ℕ) := [pNN 4 1, pNN 42 1, pNN 80 1]
private def k1PosRow_32 : List (ℕ × ℕ) := [pNN 23 1, pNN 61 1, pNN 99 1]
private def k1PosRow_33 : List (ℕ × ℕ) := [pNN 297 1, pNN 335 1, pNN 373 1]
private def k1PosRow_34 : List (ℕ × ℕ) := [pNN 316 4, pNN 354 4]
private def k1PosRow_35 : List (ℕ × ℕ) := [pNN 21 1, pNN 23 1, pNN 25 1, pNN 27 1, pNN 29 1, pNN 31 1, pNN 33 1, pNN 35 1, pNN 37 1]
private def k1PosRow_36 : List (ℕ × ℕ) := [pNN 37 1, pNN 77 1, pNN 117 1, pNN 157 1, pNN 197 1, pNN 237 1, pNN 277 1, pNN 317 1]
private def k1PosRow_37 : List (ℕ × ℕ) := [pNN 119 1, pNN 159 1, pNN 199 1, pNN 239 1, pNN 279 1, pNN 319 1, pNN 359 1]
private def k1PosRow_38 : List (ℕ × ℕ) := [pNN 14 1, pNN 35 1, pNN 56 1, pNN 77 1, pNN 98 1]
private def k1PosRow_39 : List (ℕ × ℕ) := [pNN 299 1, pNN 320 1, pNN 341 1, pNN 362 1, pNN 382 1]
private def k1PosRow_40 : List (ℕ × ℕ) := [pNN 22 1, pNN 24 1, pNN 26 1, pNN 28 1, pNN 30 1, pNN 32 1, pNN 34 1, pNN 36 1]
private def k1PosRow_41 : List (ℕ × ℕ) := [pNN 24 1, pNN 62 1, pNN 100 1]
private def k1PosRow_42 : List (ℕ × ℕ) := [pNN 258 1, pNN 296 1, pNN 334 1, pNN 372 1]
private def k1PosRow_43 : List (ℕ × ℕ) := [pNN 277 1, pNN 315 1, pNN 353 1, pNN 390 1]
private def k1PosRow_44 : List (ℕ × ℕ) := [pNN 22 4, pNN 43 1, pNN 119 3]
private def k1PosRow_45 : List (ℕ × ℕ) := [pNN 3 16, pNN 5 3, pNN 41 8, pNN 81 1]
private def k1PosRow_46 : List (ℕ × ℕ) := [pNN 97 1, pNN 137 1, pNN 177 1, pNN 217 1, pNN 257 1, pNN 297 1]
private def k1PosRow_47 : List (ℕ × ℕ) := [pNN 13 1, pNN 34 1, pNN 55 1, pNN 76 1, pNN 97 1, pNN 118 1]
private def k1PosRow_48 : List (ℕ × ℕ) := [pNN 36 2, pNN 76 2, pNN 116 2, pNN 156 2, pNN 196 2, pNN 236 2, pNN 276 2, pNN 316 2]
private def k1PosRow_49 : List (ℕ × ℕ) := [pNN 120 1, pNN 160 1, pNN 200 1, pNN 240 1, pNN 280 1, pNN 320 1, pNN 360 1]
private def k1PosRow_50 : List (ℕ × ℕ) := [pNN 139 1, pNN 179 1, pNN 219 1, pNN 259 1, pNN 299 1]
private def k1PosRow_51 : List (ℕ × ℕ) := [pNN 279 1, pNN 300 1, pNN 321 1, pNN 342 1, pNN 363 1]
private def k1PosRow_52 : List (ℕ × ℕ) := [pNN 238 1, pNN 276 1, pNN 314 1, pNN 352 1, pNN 389 1]
private def k1PosRow_53 : List (ℕ × ℕ) := [pNN 238 2, pNN 295 1, pNN 316 4, pNN 371 3]
private def k1PosRow_54 : List (ℕ × ℕ) := [pNN 257 3, pNN 297 16, pNN 318 12, pNN 333 1, pNN 335 8, pNN 389 2]
private def k1PosRow_55 : List (ℕ × ℕ) := [pNN 6 1, pNN 44 1, pNN 82 1, pNN 120 1]
private def k1PosRow_56 : List (ℕ × ℕ) := [pNN 25 1, pNN 63 1, pNN 101 1, pNN 139 1]
private def k1PosRow_57 : List (ℕ × ℕ) := [pNN 360 1, pNN 364 1, pNN 366 1, pNN 368 1, pNN 370 1, pNN 372 1]
private def k1PosRow_58 : List (ℕ × ℕ) := [pNN 140 1, pNN 180 1, pNN 220 1, pNN 260 1, pNN 300 1, pNN 340 1]
private def k1PosRow_59 : List (ℕ × ℕ) := [pNN 363 1, pNN 365 1, pNN 367 1, pNN 369 1, pNN 371 1]
private def k1PosRow_60 : List (ℕ × ℕ) := [pNN 12 1, pNN 33 1, pNN 54 1, pNN 75 1, pNN 96 1, pNN 117 1, pNN 138 1]
private def k1PosRow_61 : List (ℕ × ℕ) := [pNN 259 1, pNN 280 1, pNN 301 1, pNN 322 1, pNN 343 1, pNN 364 1, pNN 384 1]
private def k1PosRow_62 : List (ℕ × ℕ) := [pNN 341 1, pNN 343 1, pNN 345 1, pNN 347 1, pNN 349 1, pNN 351 1]
private def k1PosRow_63 : List (ℕ × ℕ) := [pNN 26 1, pNN 64 1, pNN 102 1, pNN 140 1]
private def k1PosRow_64 : List (ℕ × ℕ) := [pNN 17 4, pNN 62 1, pNN 64 1, pNN 66 1, pNN 68 1, pNN 70 1, pNN 72 1, pNN 74 1, pNN 76 1]
private def k1PosRow_65 : List (ℕ × ℕ) := [pNN 318 6, pNN 340 4, pNN 342 4, pNN 344 4, pNN 346 4, pNN 348 4, pNN 350 4]
private def k1PosRow_66 : List (ℕ × ℕ) := [pNN 7 1, pNN 45 1, pNN 83 1, pNN 121 1, pNN 159 1]
private def k1PosRow_67 : List (ℕ × ℕ) := [pNN 237 3, pNN 275 3, pNN 313 3, pNN 351 3, pNN 380 17, pNN 382 2]
private def k1PosRow_68 : List (ℕ × ℕ) := [pNN 58 17, pNN 98 2, pNN 256 3, pNN 294 3, pNN 332 3, pNN 370 3]
private def k1PosRow_69 : List (ℕ × ℕ) := [pNN 239 1, pNN 260 1, pNN 281 1, pNN 302 1, pNN 323 1, pNN 344 1, pNN 365 1, pNN 385 1]
private def k1PosRow_70 : List (ℕ × ℕ) := [pNN 11 1, pNN 32 1, pNN 53 1, pNN 74 1, pNN 95 1, pNN 116 1, pNN 137 1, pNN 158 1]
private def k1PosRow_71 : List (ℕ × ℕ) := [pNN 96 1, pNN 136 1, pNN 176 1, pNN 216 1, pNN 256 1, pNN 336 1]
private def k1PosRow_72 : List (ℕ × ℕ) := [pNN 14 1, pNN 54 1, pNN 94 1, pNN 134 1, pNN 174 1, pNN 214 1, pNN 254 1, pNN 294 1, pNN 334 1]
private def k1PosRow_73 : List (ℕ × ℕ) := [pNN 34 4, pNN 74 4, pNN 114 4, pNN 154 4, pNN 194 4, pNN 234 4, pNN 238 1, pNN 274 4, pNN 314 4, pNN 318 10, pNN 389 8]
private def k1PosRow_74 : List (ℕ × ℕ) := [pNN 3 16, pNN 5 2, pNN 41 9, pNN 45 1, pNN 47 1, pNN 49 1, pNN 51 1, pNN 53 1]
private def k1PosRow_75 : List (ℕ × ℕ) := [pNN 236 4, pNN 274 4, pNN 312 4, pNN 318 6, pNN 350 4, pNN 387 4]
private def k1PosRow_76 : List (ℕ × ℕ) := [pNN 219 3, pNN 240 3, pNN 261 3, pNN 282 3, pNN 303 3, pNN 324 3, pNN 345 3, pNN 366 3, pNN 390 15, pNN 392 50]
private def k1PosRow_77 : List (ℕ × ℕ) := [pNN 22 1, pNN 62 1, pNN 142 1, pNN 182 1, pNN 222 1, pNN 262 1, pNN 302 1, pNN 342 1, pNN 359 4]
private def k1PosRow_78 : List (ℕ × ℕ) := [pNN 21 1, pNN 23 1, pNN 27 1, pNN 61 1, pNN 65 1, pNN 103 1, pNN 141 1, pNN 360 1, pNN 380 1]
private def k1PosRow_79 : List (ℕ × ℕ) := [pNN 37 1, pNN 46 1, pNN 58 1, pNN 84 1, pNN 122 1, pNN 160 1]
private def k1PosRow_80 : List (ℕ × ℕ) := [pNN 10 3, pNN 52 3, pNN 73 3, pNN 94 3, pNN 115 3, pNN 136 3, pNN 157 3, pNN 258 15, pNN 298 50]
private def k1PosRow_81 : List (ℕ × ℕ) := [pNN 15 1, pNN 17 3, pNN 36 1, pNN 255 1, pNN 293 1, pNN 331 1, pNN 369 1]
private def k1PosRow_82 : List (ℕ × ℕ) := [pNN 28 1, pNN 66 1, pNN 104 1, pNN 142 1, pNN 180 1]
private def k1PosRow_83 : List (ℕ × ℕ) := [pNN 21 3, pNN 61 3, pNN 101 3, pNN 141 3, pNN 181 3, pNN 221 3, pNN 341 3, pNN 380 23, pNN 382 5]
private def k1PosRow_84 : List (ℕ × ℕ) := [pNN 22 4, pNN 119 2, pNN 161 1, pNN 201 1, pNN 241 1, pNN 281 1, pNN 385 1, pNN 387 1]
private def k1PosRow_85 : List (ℕ × ℕ) := [pNN 41 1, pNN 47 1, pNN 85 1, pNN 123 1, pNN 161 1]
private def k1PosRow_86 : List (ℕ × ℕ) := [pNN 15 1, pNN 135 1, pNN 175 1, pNN 215 1, pNN 255 1, pNN 257 2, pNN 297 16, pNN 318 12, pNN 335 9, pNN 389 2]
private def k1PosRow_87 : List (ℕ × ℕ) := [pNN 238 2, pNN 316 4, pNN 319 1, pNN 325 1, pNN 327 1, pNN 329 1, pNN 331 1, pNN 359 3, pNN 371 2, pNN 387 1]
private def k1PosRow_88 : List (ℕ × ℕ) := [pNN 35 3, pNN 115 3, pNN 155 3, pNN 195 3, pNN 235 3, pNN 315 3, pNN 384 1, pNN 390 18, pNN 392 50]
private def k1PosRow_89 : List (ℕ × ℕ) := [pNN 235 3, pNN 273 3, pNN 311 3, pNN 315 3, pNN 360 3, pNN 390 18, pNN 392 53]
private def k1PosRow_90 : List (ℕ × ℕ) := [pNN 21 3, pNN 23 3, pNN 25 3, pNN 27 3, pNN 29 3, pNN 33 3, pNN 37 3, pNN 42 3, pNN 46 3, pNN 48 3, pNN 50 3, pNN 54 3, pNN 58 23, pNN 98 2, pNN 138 2]
private def k1PosRow_91 : List (ℕ × ℕ) := [pNN 158 4, pNN 234 4, pNN 238 3, pNN 272 4, pNN 310 4, pNN 314 4, pNN 385 4, pNN 389 2]
private def k1PosRow_92 : List (ℕ × ℕ) := [pNN 17 4, pNN 22 12, pNN 72 4, pNN 76 4, pNN 93 4, pNN 97 4, pNN 114 4, pNN 119 12, pNN 135 4, pNN 156 4, pNN 177 4, pNN 318 6]
private def k1PosRow_93 : List (ℕ × ℕ) := [pNN 67 1, pNN 69 1, pNN 71 1, pNN 73 1, pNN 77 1, pNN 219 1, pNN 259 1, pNN 299 1]
def k1PosTree : BTree (List (ℕ × ℕ)) :=
  sbOfList 7 [k1PosRow_0, k1PosRow_1, k1PosRow_2, k1PosRow_3, k1PosRow_4, k1PosRow_5, k1PosRow_6, k1PosRow_7, k1PosRow_8,
k1PosRow_9, k1PosRow_10, k1PosRow_11, k1PosRow_12, k1PosRow_13, k1PosRow_14, k1PosRow_15, k1PosRow_16,
k1PosRow_17, k1PosRow_18, k1PosRow_19, k1PosRow_20, k1PosRow_21, k1PosRow_22, k1PosRow_23, k1PosRow_24,
k1PosRow_25, k1PosRow_26, k1PosRow_27, k1PosRow_28, k1PosRow_29, k1PosRow_30, k1PosRow_31, k1PosRow_32,
k1PosRow_33, k1PosRow_34, k1PosRow_35, k1PosRow_36, k1PosRow_37, k1PosRow_38, k1PosRow_39, k1PosRow_40,
k1PosRow_41, k1PosRow_42, k1PosRow_43, k1PosRow_44, k1PosRow_45, k1PosRow_46, k1PosRow_47, k1PosRow_48,
k1PosRow_49, k1PosRow_50, k1PosRow_51, k1PosRow_52, k1PosRow_53, k1PosRow_54, k1PosRow_55, k1PosRow_56,
k1PosRow_57, k1PosRow_58, k1PosRow_59, k1PosRow_60, k1PosRow_61, k1PosRow_62, k1PosRow_63, k1PosRow_64,
k1PosRow_65, k1PosRow_66, k1PosRow_67, k1PosRow_68, k1PosRow_69, k1PosRow_70, k1PosRow_71, k1PosRow_72,
k1PosRow_73, k1PosRow_74, k1PosRow_75, k1PosRow_76, k1PosRow_77, k1PosRow_78, k1PosRow_79, k1PosRow_80,
k1PosRow_81, k1PosRow_82, k1PosRow_83, k1PosRow_84, k1PosRow_85, k1PosRow_86, k1PosRow_87, k1PosRow_88,
k1PosRow_89, k1PosRow_90, k1PosRow_91, k1PosRow_92, k1PosRow_93]

private def k1NegRow_0 : List (ℕ × ℕ) := []
private def k1NegRow_1 : List (ℕ × ℕ) := []
private def k1NegRow_2 : List (ℕ × ℕ) := []
private def k1NegRow_3 : List (ℕ × ℕ) := []
private def k1NegRow_4 : List (ℕ × ℕ) := []
private def k1NegRow_5 : List (ℕ × ℕ) := []
private def k1NegRow_6 : List (ℕ × ℕ) := []
private def k1NegRow_7 : List (ℕ × ℕ) := []
private def k1NegRow_8 : List (ℕ × ℕ) := []
private def k1NegRow_9 : List (ℕ × ℕ) := []
private def k1NegRow_10 : List (ℕ × ℕ) := [pNN 389 1]
private def k1NegRow_11 : List (ℕ × ℕ) := []
private def k1NegRow_12 : List (ℕ × ℕ) := []
private def k1NegRow_13 : List (ℕ × ℕ) := []
private def k1NegRow_14 : List (ℕ × ℕ) := []
private def k1NegRow_15 : List (ℕ × ℕ) := [pNN 17 4]
private def k1NegRow_16 : List (ℕ × ℕ) := [pNN 359 4]
private def k1NegRow_17 : List (ℕ × ℕ) := []
private def k1NegRow_18 : List (ℕ × ℕ) := []
private def k1NegRow_19 : List (ℕ × ℕ) := []
private def k1NegRow_20 : List (ℕ × ℕ) := []
private def k1NegRow_21 : List (ℕ × ℕ) := []
private def k1NegRow_22 : List (ℕ × ℕ) := []
private def k1NegRow_23 : List (ℕ × ℕ) := []
private def k1NegRow_24 : List (ℕ × ℕ) := []
private def k1NegRow_25 : List (ℕ × ℕ) := []
private def k1NegRow_26 : List (ℕ × ℕ) := []
private def k1NegRow_27 : List (ℕ × ℕ) := []
private def k1NegRow_28 : List (ℕ × ℕ) := []
private def k1NegRow_29 : List (ℕ × ℕ) := []
private def k1NegRow_30 : List (ℕ × ℕ) := [pNN 37 1, pNN 58 1]
private def k1NegRow_31 : List (ℕ × ℕ) := []
private def k1NegRow_32 : List (ℕ × ℕ) := []
private def k1NegRow_33 : List (ℕ × ℕ) := []
private def k1NegRow_34 : List (ℕ × ℕ) := [pNN 238 1, pNN 318 10, pNN 389 6]
private def k1NegRow_35 : List (ℕ × ℕ) := []
private def k1NegRow_36 : List (ℕ × ℕ) := []
private def k1NegRow_37 : List (ℕ × ℕ) := [pNN 3 1, pNN 41 1]
private def k1NegRow_38 : List (ℕ × ℕ) := []
private def k1NegRow_39 : List (ℕ × ℕ) := []
private def k1NegRow_40 : List (ℕ × ℕ) := [pNN 17 1]
private def k1NegRow_41 : List (ℕ × ℕ) := []
private def k1NegRow_42 : List (ℕ × ℕ) := []
private def k1NegRow_43 : List (ℕ × ℕ) := []
private def k1NegRow_44 : List (ℕ × ℕ) := [pNN 3 16, pNN 5 2, pNN 41 8]
private def k1NegRow_45 : List (ℕ × ℕ) := [pNN 22 4, pNN 119 2]
private def k1NegRow_46 : List (ℕ × ℕ) := [pNN 15 1, pNN 17 3, pNN 36 1]
private def k1NegRow_47 : List (ℕ × ℕ) := []
private def k1NegRow_48 : List (ℕ × ℕ) := [pNN 318 2, pNN 389 1]
private def k1NegRow_49 : List (ℕ × ℕ) := [pNN 2 1, pNN 4 1, pNN 42 1]
private def k1NegRow_50 : List (ℕ × ℕ) := [pNN 21 1, pNN 23 1, pNN 61 1, pNN 360 1, pNN 380 1]
private def k1NegRow_51 : List (ℕ × ℕ) := [pNN 359 3, pNN 385 1, pNN 387 1]
private def k1NegRow_52 : List (ℕ × ℕ) := []
private def k1NegRow_53 : List (ℕ × ℕ) := [pNN 257 2, pNN 297 16, pNN 318 12, pNN 335 8, pNN 389 2]
private def k1NegRow_54 : List (ℕ × ℕ) := [pNN 238 2, pNN 316 4, pNN 371 2]
private def k1NegRow_55 : List (ℕ × ℕ) := []
private def k1NegRow_56 : List (ℕ × ℕ) := []
private def k1NegRow_57 : List (ℕ × ℕ) := [pNN 298 1, pNN 299 1, pNN 320 1, pNN 336 1, pNN 341 1, pNN 382 1]
private def k1NegRow_58 : List (ℕ × ℕ) := [pNN 22 1, pNN 24 1, pNN 62 1, pNN 359 1]
private def k1NegRow_59 : List (ℕ × ℕ) := [pNN 297 1, pNN 319 1, pNN 335 1, pNN 340 1, pNN 359 3]
private def k1NegRow_60 : List (ℕ × ℕ) := []
private def k1NegRow_61 : List (ℕ × ℕ) := []
private def k1NegRow_62 : List (ℕ × ℕ) := [pNN 277 1, pNN 315 1, pNN 317 1, pNN 360 1, pNN 380 1, pNN 390 1, pNN 392 1]
private def k1NegRow_63 : List (ℕ × ℕ) := []
private def k1NegRow_64 : List (ℕ × ℕ) := [pNN 22 1]
private def k1NegRow_65 : List (ℕ × ℕ) := [pNN 238 3, pNN 276 4, pNN 314 4, pNN 316 4]
private def k1NegRow_66 : List (ℕ × ℕ) := []
private def k1NegRow_67 : List (ℕ × ℕ) := [pNN 384 1, pNN 390 18, pNN 392 53]
private def k1NegRow_68 : List (ℕ × ℕ) := [pNN 138 1, pNN 258 18, pNN 298 53]
private def k1NegRow_69 : List (ℕ × ℕ) := []
private def k1NegRow_70 : List (ℕ × ℕ) := []
private def k1NegRow_71 : List (ℕ × ℕ) := [pNN 14 1, pNN 35 1, pNN 37 1, pNN 58 1, pNN 77 1, pNN 98 1, pNN 258 1, pNN 334 1, pNN 372 1]
private def k1NegRow_72 : List (ℕ × ℕ) := [pNN 298 1, pNN 336 1]
private def k1NegRow_73 : List (ℕ × ℕ) := [pNN 316 4]
private def k1NegRow_74 : List (ℕ × ℕ) := [pNN 13 1, pNN 15 1, pNN 17 4, pNN 22 4, pNN 34 1, pNN 36 1, pNN 76 1, pNN 97 1, pNN 118 1, pNN 119 3]
private def k1NegRow_75 : List (ℕ × ℕ) := [pNN 17 12, pNN 118 4, pNN 158 4, pNN 238 3]
private def k1NegRow_76 : List (ℕ × ℕ) := [pNN 380 20, pNN 382 5, pNN 384 2]
private def k1NegRow_77 : List (ℕ × ℕ) := [pNN 26 1, pNN 64 1, pNN 140 1]
private def k1NegRow_78 : List (ℕ × ℕ) := [pNN 139 1, pNN 219 1, pNN 259 1, pNN 299 1]
private def k1NegRow_79 : List (ℕ × ℕ) := [pNN 2 1, pNN 4 1, pNN 6 1, pNN 10 1, pNN 12 1, pNN 14 1]
private def k1NegRow_80 : List (ℕ × ℕ) := [pNN 21 3, pNN 23 3, pNN 25 3, pNN 27 3, pNN 29 3, pNN 33 3, pNN 35 3, pNN 37 3, pNN 58 20, pNN 98 5, pNN 138 2]
private def k1NegRow_81 : List (ℕ × ℕ) := [pNN 97 1, pNN 137 1, pNN 177 1, pNN 257 1, pNN 297 1]
private def k1NegRow_82 : List (ℕ × ℕ) := []
private def k1NegRow_83 : List (ℕ × ℕ) := [pNN 219 3, pNN 240 3, pNN 259 3, pNN 280 3, pNN 282 3, pNN 303 3, pNN 322 3, pNN 324 3, pNN 343 3, pNN 345 3, pNN 364 3, pNN 366 3, pNN 384 1, pNN 390 15, pNN 392 50]
private def k1NegRow_84 : List (ℕ × ℕ) := [pNN 3 16, pNN 5 3, pNN 7 1, pNN 41 7, pNN 45 1, pNN 83 1, pNN 159 1, pNN 279 1, pNN 300 1, pNN 319 1, pNN 340 1, pNN 342 1, pNN 359 1, pNN 363 1]
private def k1NegRow_85 : List (ℕ × ℕ) := [pNN 5 1, pNN 7 1, pNN 11 1, pNN 13 1, pNN 15 1, pNN 17 1, pNN 119 1, pNN 159 1, pNN 239 1, pNN 279 1, pNN 319 1, pNN 359 1]
private def k1NegRow_86 : List (ℕ × ℕ) := [pNN 11 1, pNN 13 1, pNN 32 1, pNN 34 1, pNN 53 1, pNN 74 1, pNN 76 1, pNN 97 1, pNN 116 1, pNN 118 1, pNN 137 1, pNN 158 1, pNN 238 2, pNN 316 4, pNN 371 3]
private def k1NegRow_87 : List (ℕ × ℕ) := [pNN 239 1, pNN 257 3, pNN 260 1, pNN 279 1, pNN 281 1, pNN 297 16, pNN 300 1, pNN 302 1, pNN 318 12, pNN 335 7, pNN 342 1, pNN 344 1, pNN 363 1, pNN 365 1, pNN 389 2]
private def k1NegRow_88 : List (ℕ × ℕ) := [pNN 12 3, pNN 33 3, pNN 54 3, pNN 96 3, pNN 117 3, pNN 138 3, pNN 237 3, pNN 313 3, pNN 317 3, pNN 351 3, pNN 380 17, pNN 382 2]
private def k1NegRow_89 : List (ℕ × ℕ) := [pNN 37 3, pNN 77 3, pNN 117 3, pNN 157 3, pNN 237 3, pNN 341 3, pNN 343 3, pNN 345 3, pNN 347 3, pNN 351 3, pNN 380 17, pNN 382 5, pNN 384 2]
private def k1NegRow_90 : List (ℕ × ℕ) := [pNN 2 3, pNN 6 3, pNN 10 3, pNN 14 3, pNN 73 3, pNN 77 3, pNN 82 3, pNN 94 3, pNN 115 3, pNN 120 3, pNN 136 3, pNN 157 3, pNN 258 15, pNN 298 50]
private def k1NegRow_91 : List (ℕ × ℕ) := [pNN 36 4, pNN 76 4, pNN 116 4, pNN 156 4, pNN 236 4, pNN 318 2, pNN 340 4, pNN 342 4, pNN 344 4, pNN 346 4, pNN 350 4]
private def k1NegRow_92 : List (ℕ × ℕ) := [pNN 3 68, pNN 5 12, pNN 7 4, pNN 11 4, pNN 24 4, pNN 26 4, pNN 28 4, pNN 32 4, pNN 41 36, pNN 45 4, pNN 47 4, pNN 49 4, pNN 53 4, pNN 158 4, pNN 238 3]
private def k1NegRow_93 : List (ℕ × ℕ) := [pNN 12 1, pNN 21 2, pNN 23 1, pNN 25 1, pNN 27 1, pNN 33 1, pNN 54 1, pNN 96 1, pNN 101 1, pNN 103 1, pNN 117 1, pNN 138 1, pNN 141 1, pNN 360 1, pNN 380 1]
def k1NegTree : BTree (List (ℕ × ℕ)) :=
  sbOfList 7 [k1NegRow_0, k1NegRow_1, k1NegRow_2, k1NegRow_3, k1NegRow_4, k1NegRow_5, k1NegRow_6, k1NegRow_7, k1NegRow_8,
k1NegRow_9, k1NegRow_10, k1NegRow_11, k1NegRow_12, k1NegRow_13, k1NegRow_14, k1NegRow_15, k1NegRow_16,
k1NegRow_17, k1NegRow_18, k1NegRow_19, k1NegRow_20, k1NegRow_21, k1NegRow_22, k1NegRow_23, k1NegRow_24,
k1NegRow_25, k1NegRow_26, k1NegRow_27, k1NegRow_28, k1NegRow_29, k1NegRow_30, k1NegRow_31, k1NegRow_32,
k1NegRow_33, k1NegRow_34, k1NegRow_35, k1NegRow_36, k1NegRow_37, k1NegRow_38, k1NegRow_39, k1NegRow_40,
k1NegRow_41, k1NegRow_42, k1NegRow_43, k1NegRow_44, k1NegRow_45, k1NegRow_46, k1NegRow_47, k1NegRow_48,
k1NegRow_49, k1NegRow_50, k1NegRow_51, k1NegRow_52, k1NegRow_53, k1NegRow_54, k1NegRow_55, k1NegRow_56,
k1NegRow_57, k1NegRow_58, k1NegRow_59, k1NegRow_60, k1NegRow_61, k1NegRow_62, k1NegRow_63, k1NegRow_64,
k1NegRow_65, k1NegRow_66, k1NegRow_67, k1NegRow_68, k1NegRow_69, k1NegRow_70, k1NegRow_71, k1NegRow_72,
k1NegRow_73, k1NegRow_74, k1NegRow_75, k1NegRow_76, k1NegRow_77, k1NegRow_78, k1NegRow_79, k1NegRow_80,
k1NegRow_81, k1NegRow_82, k1NegRow_83, k1NegRow_84, k1NegRow_85, k1NegRow_86, k1NegRow_87, k1NegRow_88,
k1NegRow_89, k1NegRow_90, k1NegRow_91, k1NegRow_92, k1NegRow_93]

def b2KeptTree : BTree ℕ :=
  strictNatListTree 8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155,
156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177,
178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 197, 198, 199, 200,
201, 202, 203, 204, 206, 207, 208, 209, 210, 216, 217, 218]

def b2DepTree : BTree ℕ :=
  strictNatListTree 4 [94, 196, 205, 211, 212, 213, 214, 215]

def invB2Tree : BTree ℕ :=
  strictNatListTree 8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
86, 87, 88, 89, 90, 91, 92, 93, 211, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131,
132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 212, 195, 196,
197, 198, 199, 200, 201, 202, 213, 203, 204, 205, 206, 207, 214, 215, 216, 217, 218, 208, 209, 210]

private def c8PosRow_0 : List (ℕ × ℕ) := [pNN 4 1, pNN 8 1, pNN 18 4, pNN 26 3, pNN 28 1, pNN 32 1, pNN 36 4, pNN 42 2, pNN 44 1, pNN 50 5, pNN 60 6, pNN 68 3, pNN 74 2, pNN 78 2, pNN 82 2, pNN 92 2]
private def c8PosRow_1 : List (ℕ × ℕ) := [pNN 15 3, pNN 19 1, pNN 25 2, pNN 29 6, pNN 33 1, pNN 39 5, pNN 43 1, pNN 47 4, pNN 53 2, pNN 57 4, pNN 61 1, pNN 63 2, pNN 67 2, pNN 71 6, pNN 81 3, pNN 85 1, pNN 111 1, pNN 115 1, pNN 124 4, pNN 133 4, pNN 137 1, pNN 140 2, pNN 146 4, pNN 149 2, pNN 155 4, pNN 162 6, pNN 171 4, pNN 177 1, pNN 180 2, pNN 184 2, pNN 193 2]
private def c8PosRow_2 : List (ℕ × ℕ) := [pNN 5 2, pNN 15 2, pNN 19 2, pNN 23 1, pNN 29 4, pNN 39 6, pNN 47 4, pNN 53 2, pNN 57 4, pNN 63 2, pNN 67 1, pNN 71 4, pNN 81 4, pNN 91 1, pNN 94 1, pNN 120 1, pNN 124 1, pNN 133 4, pNN 142 4, pNN 146 1, pNN 149 2, pNN 155 4, pNN 158 2, pNN 164 4, pNN 171 6, pNN 180 4, pNN 186 1, pNN 189 2, pNN 193 2, pNN 201 2]
private def c8PosRow_3 : List (ℕ × ℕ) := [pNN 4 2, pNN 10 1, pNN 18 4, pNN 26 3, pNN 28 5, pNN 36 4, pNN 42 2, pNN 44 2, pNN 46 3, pNN 50 1, pNN 52 3, pNN 60 6, pNN 68 3, pNN 70 3, pNN 78 2, pNN 82 2, pNN 88 1, pNN 92 1, pNN 112 2, pNN 116 1, pNN 125 2, pNN 132 3, pNN 134 3, pNN 141 4, pNN 148 2, pNN 150 3, pNN 154 3, pNN 156 1, pNN 163 6, pNN 165 2, pNN 170 5, pNN 172 1, pNN 179 4, pNN 192 3, pNN 200 2, pNN 206 1]
private def c8PosRow_4 : List (ℕ × ℕ) := [pNN 7 2, pNN 15 1, pNN 21 1, pNN 25 2, pNN 29 2, pNN 37 1, pNN 39 3, pNN 47 2, pNN 53 1, pNN 55 1, pNN 57 1, pNN 63 2, pNN 71 4, pNN 79 1, pNN 81 1, pNN 89 1, pNN 93 1, pNN 113 1, pNN 126 1, pNN 133 1, pNN 135 1, pNN 140 2, pNN 142 2, pNN 149 1, pNN 151 1, pNN 155 1, pNN 164 4, pNN 166 1, pNN 171 3, pNN 178 2, pNN 180 2, pNN 193 2, pNN 201 1, pNN 207 1]
private def c8PosRow_5 : List (ℕ × ℕ) := [pNN 4 2, pNN 10 1, pNN 18 4, pNN 26 3, pNN 28 5, pNN 36 4, pNN 42 2, pNN 44 2, pNN 46 3, pNN 50 1, pNN 52 3, pNN 60 6, pNN 68 3, pNN 70 3, pNN 78 2, pNN 82 2, pNN 88 1, pNN 92 1, pNN 112 3, pNN 116 1, pNN 125 4, pNN 132 3, pNN 134 6, pNN 141 8, pNN 148 3, pNN 150 6, pNN 154 2, pNN 156 3, pNN 163 12, pNN 165 4, pNN 170 6, pNN 172 6, pNN 179 8, pNN 188 1, pNN 192 3, pNN 194 2, pNN 200 4, pNN 206 1]
private def c8PosRow_6 : List (ℕ × ℕ) := [pNN 7 2, pNN 15 7, pNN 19 1, pNN 21 1, pNN 25 6, pNN 29 14, pNN 33 2, pNN 39 13, pNN 43 1, pNN 47 10, pNN 53 5, pNN 57 9, pNN 61 1, pNN 63 6, pNN 67 4, pNN 71 16, pNN 81 7, pNN 85 2, pNN 89 1, pNN 93 1, pNN 111 2, pNN 124 6, pNN 133 9, pNN 137 1, pNN 140 6, pNN 142 6, pNN 146 2, pNN 149 6, pNN 155 8, pNN 162 6, pNN 164 10, pNN 171 12, pNN 177 1, pNN 178 2, pNN 180 10, pNN 193 6, pNN 201 3, pNN 207 1]
private def c8PosRow_7_c0 : List (ℕ × ℕ) := [pNN 4 4, pNN 10 1, pNN 12 2, pNN 18 8, pNN 26 8, pNN 28 8, pNN 36 8, pNN 42 2, pNN 44 5, pNN 46 7, pNN 52 7, pNN 54 1, pNN 60 16, pNN 68 5, pNN 70 4, pNN 74 1, pNN 78 6, pNN 86 2, pNN 88 1, pNN 92 4, pNN 112 6, pNN 116 1, pNN 119 2, pNN 125 8, pNN 132 7, pNN 134 8, pNN 141 12, pNN 148 5, pNN 150 11, pNN 154 3, pNN 156 6, pNN 163 22, pNN 165 2, pNN 170 9, pNN 172 5, pNN 179 12, pNN 188 1, pNN 192 7, pNN 194 3, pNN 200 4]
private def c8PosRow_7_c1 : List (ℕ × ℕ) := [pNN 203 2, pNN 206 1]
private def c8PosRow_7 : List (ℕ × ℕ) := c8PosRow_7_c0 ++ c8PosRow_7_c1
def c8PosTree : BTree (List (ℕ × ℕ)) :=
  sbOfList 4 [c8PosRow_0, c8PosRow_1, c8PosRow_2, c8PosRow_3, c8PosRow_4, c8PosRow_5, c8PosRow_6, c8PosRow_7]

private def c8NegRow_0 : List (ℕ × ℕ) := [pNN 6 2, pNN 16 2, pNN 20 2, pNN 24 2, pNN 30 3, pNN 38 6, pNN 48 5, pNN 54 1, pNN 56 2, pNN 62 4, pNN 66 1, pNN 70 1, pNN 72 3, pNN 80 4, pNN 90 1]
private def c8NegRow_1 : List (ℕ × ℕ) := [pNN 13 1, pNN 17 3, pNN 27 6, pNN 31 2, pNN 35 2, pNN 37 1, pNN 41 4, pNN 45 2, pNN 51 4, pNN 55 1, pNN 59 5, pNN 65 1, pNN 69 6, pNN 73 2, pNN 79 1, pNN 83 3, pNN 113 2, pNN 122 2, pNN 126 2, pNN 129 1, pNN 135 4, pNN 144 6, pNN 151 4, pNN 157 2, pNN 160 4, pNN 166 2, pNN 169 1, pNN 173 4, pNN 182 4, pNN 191 1]
private def c8NegRow_2 : List (ℕ × ℕ) := [pNN 3 1, pNN 7 1, pNN 17 4, pNN 27 4, pNN 31 1, pNN 35 2, pNN 41 4, pNN 45 2, pNN 51 4, pNN 59 6, pNN 69 4, pNN 75 1, pNN 79 2, pNN 83 2, pNN 93 2, pNN 122 2, pNN 131 2, pNN 135 2, pNN 138 1, pNN 144 4, pNN 153 6, pNN 160 4, pNN 166 2, pNN 169 4, pNN 175 2, pNN 178 1, pNN 182 4, pNN 191 4, pNN 199 1]
private def c8NegRow_3 : List (ℕ × ℕ) := [pNN 6 3, pNN 16 2, pNN 20 2, pNN 24 4, pNN 30 3, pNN 32 1, pNN 38 6, pNN 48 9, pNN 56 2, pNN 62 4, pNN 66 3, pNN 72 3, pNN 80 4, pNN 90 2, pNN 114 3, pNN 123 2, pNN 130 4, pNN 136 2, pNN 145 4, pNN 152 9, pNN 159 2, pNN 161 6, pNN 168 3, pNN 174 3, pNN 183 4, pNN 190 3, pNN 198 2]
private def c8NegRow_4 : List (ℕ × ℕ) := [pNN 5 1, pNN 9 1, pNN 17 1, pNN 19 1, pNN 27 4, pNN 35 2, pNN 41 1, pNN 43 1, pNN 45 1, pNN 51 2, pNN 59 3, pNN 61 1, pNN 69 2, pNN 73 2, pNN 77 1, pNN 83 1, pNN 91 2, pNN 115 1, pNN 122 1, pNN 131 2, pNN 144 2, pNN 146 2, pNN 153 3, pNN 158 1, pNN 160 4, pNN 169 1, pNN 173 1, pNN 175 1, pNN 182 2, pNN 184 2, pNN 189 1, pNN 191 1, pNN 197 1]
private def c8NegRow_5 : List (ℕ × ℕ) := [pNN 6 3, pNN 16 2, pNN 20 2, pNN 24 4, pNN 30 3, pNN 32 1, pNN 38 6, pNN 48 9, pNN 56 2, pNN 62 4, pNN 66 3, pNN 72 3, pNN 80 4, pNN 90 2, pNN 114 4, pNN 123 4, pNN 130 6, pNN 136 3, pNN 145 8, pNN 152 14, pNN 159 4, pNN 161 12, pNN 168 5, pNN 174 6, pNN 176 1, pNN 183 8, pNN 190 6, pNN 198 4]
private def c8NegRow_6_c0 : List (ℕ × ℕ) := [pNN 5 1, pNN 9 1, pNN 13 2, pNN 17 7, pNN 27 16, pNN 31 4, pNN 35 6, pNN 37 1, pNN 41 9, pNN 45 5, pNN 51 10, pNN 55 1, pNN 59 13, pNN 65 2, pNN 69 14, pNN 73 6, pNN 77 1, pNN 79 1, pNN 83 7, pNN 91 2, pNN 113 2, pNN 122 5, pNN 126 1, pNN 129 2, pNN 131 4, pNN 135 4, pNN 144 14, pNN 151 4, pNN 153 8, pNN 157 2, pNN 158 1, pNN 160 14, pNN 166 1, pNN 169 5, pNN 173 4, pNN 175 4, pNN 182 10, pNN 184 2, pNN 191 6, pNN 197 1]
private def c8NegRow_6_c1 : List (ℕ × ℕ) := [pNN 199 2]
private def c8NegRow_6 : List (ℕ × ℕ) := c8NegRow_6_c0 ++ c8NegRow_6_c1
private def c8NegRow_7 : List (ℕ × ℕ) := [pNN 2 1, pNN 6 4, pNN 16 8, pNN 20 2, pNN 22 1, pNN 24 7, pNN 30 7, pNN 32 1, pNN 34 2, pNN 38 8, pNN 48 20, pNN 56 6, pNN 62 8, pNN 64 2, pNN 66 5, pNN 72 4, pNN 76 1, pNN 80 8, pNN 90 4, pNN 95 1, pNN 110 1, pNN 114 6, pNN 121 2, pNN 123 8, pNN 128 1, pNN 130 9, pNN 136 5, pNN 145 12, pNN 152 25, pNN 159 10, pNN 161 14, pNN 168 6, pNN 174 7, pNN 176 1, pNN 183 12, pNN 190 10, pNN 195 1, pNN 198 4, pNN 202 2]
def c8NegTree : BTree (List (ℕ × ℕ)) :=
  sbOfList 4 [c8NegRow_0, c8NegRow_1, c8NegRow_2, c8NegRow_3, c8NegRow_4, c8NegRow_5, c8NegRow_6, c8NegRow_7]

def k0PackBase : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def k0MaxSum : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def k1PackBase : ℕ := 0x100000000
def c8ResidOffset : ℕ := 0x80000000
def c8ResidPackBase : ℕ := 0x10000000000000

def k0PosAt (i : ℕ) : List (ℕ × ℕ) := k0PosTree.getD [] i
def k0NegAt (i : ℕ) : List (ℕ × ℕ) := k0NegTree.getD [] i
def idxBAt (i : ℕ) : ℕ := idxBTree.getD 0 i
def k1PosAt (i : ℕ) : List (ℕ × ℕ) := k1PosTree.getD [] i
def k1NegAt (i : ℕ) : List (ℕ × ℕ) := k1NegTree.getD [] i
def b2KeptAt (i : ℕ) : ℕ := b2KeptTree.getD 0 i
def b2DepAt (i : ℕ) : ℕ := b2DepTree.getD 0 i
def invB2At (i : ℕ) : ℕ := invB2Tree.getD 0 i
def c8PosAt (j : ℕ) : List (ℕ × ℕ) := c8PosTree.getD [] j
def c8NegAt (j : ℕ) : List (ℕ × ℕ) := c8NegTree.getD [] j

/-! ## 3. Pure-`Nat` Sparse Matrix Semantics & Fast Certificate Verification (`0` `native_decide`) -/

def sparseRowFnNat : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (idx, v) :: rest, j => (if idx = j then v else 0) + sparseRowFnNat rest j

def k0RowFn (i r : ℕ) : ℤ :=
  (sparseRowFnNat (k0PosAt i) r : ℤ) - (sparseRowFnNat (k0NegAt i) r : ℤ)

def k1RowFn (i r : ℕ) : ℤ :=
  (sparseRowFnNat (k1PosAt i) r : ℤ) - (sparseRowFnNat (k1NegAt i) r : ℤ)

def c8ColFn (j i : ℕ) : ℤ :=
  (sparseRowFnNat (c8PosAt j) i : ℤ) - (sparseRowFnNat (c8NegAt j) i : ℤ)

def sumListNat : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, v) :: rest => v + sumListNat rest

def evalCombFnNat (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (idx, v) :: rest => v * f idx + evalCombFnNat f rest

def evalSparseCombTreeNat (tree : BTree ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (idx, v) :: rest => v * tree.getD 0 idx + evalSparseCombTreeNat tree rest

lemma evalCombFnNat_le (R M : ℕ) (f : ℕ → ℕ) (hf : ∀ r < R, f r ≤ M) :
    ∀ (rw : List (ℕ × ℕ)),
      (∀ p ∈ rw, p.1 < R) →
      evalCombFnNat f rw ≤ sumListNat rw * M
  | [], _ => by simp [evalCombFnNat, sumListNat]
  | (idx, v) :: rest, hlt => by
    have hidx : idx < R := hlt (idx, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < R := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    dsimp only [evalCombFnNat, sumListNat]
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left v (hf idx hidx))
      (evalCombFnNat_le R M f hf rest hrest)

lemma evalCombFnNat_shift_single (R O : ℕ) (f : ℕ → ℤ) (fNat : ℕ → ℕ)
    (hf : ∀ r < R, (fNat r : ℤ) = (O : ℤ) + f r) :
    ∀ (rw : List (ℕ × ℕ)),
      (∀ p ∈ rw, p.1 < R) →
      (evalCombFnNat fNat rw : ℤ) =
        (sumListNat rw : ℤ) * (O : ℤ) + ∑ r : Fin R, (sparseRowFnNat rw r.1 : ℤ) * f r.1
  | [], _ => by simp [evalCombFnNat, sumListNat, sparseRowFnNat]
  | (idx, v) :: rest, hlt => by
    have hidx : idx < R := hlt (idx, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < R := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    dsimp only [evalCombFnNat, sumListNat, sparseRowFnNat]
    push_cast
    rw [hf idx hidx, evalCombFnNat_shift_single R O f fNat hf rest hrest]
    have hsingle :
        (∑ x : Fin R, ((if idx = x.1 then (v : ℤ) else 0) +
          (sparseRowFnNat rest x.1 : ℤ)) * f x.1) =
        (v : ℤ) * f idx + ∑ x : Fin R, (sparseRowFnNat rest x.1 : ℤ) * f x.1 := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      let i0 : Fin R := ⟨idx, hidx⟩
      rw [Finset.sum_eq_single i0
        (fun b _ hb => by
          have hne : idx ≠ b.1 := fun h => hb (Fin.ext h.symm)
          simp [hne])
        (fun h => absurd (Finset.mem_univ i0) h)]
      simp [i0]
    rw [hsingle]; ring

lemma evalCombFnNat_shift_diff (R O : ℕ) (f : ℕ → ℤ) (fNat : ℕ → ℕ)
    (hf : ∀ r < R, (fNat r : ℤ) = (O : ℤ) + f r)
    (pos neg : List (ℕ × ℕ))
    (hpos : ∀ p ∈ pos, p.1 < R) (hneg : ∀ p ∈ neg, p.1 < R) :
    ((evalCombFnNat fNat pos + sumListNat neg * O : ℕ) : ℤ) -
      ((evalCombFnNat fNat neg + sumListNat pos * O : ℕ) : ℤ) =
    ∑ r : Fin R, ((sparseRowFnNat pos r.1 : ℤ) - (sparseRowFnNat neg r.1 : ℤ)) * f r.1 := by
  push_cast
  rw [evalCombFnNat_shift_single R O f fNat hf pos hpos,
      evalCombFnNat_shift_single R O f fNat hf neg hneg]
  have hcancel :
      (sumListNat pos : ℤ) * (O : ℤ) + (∑ r : Fin R, (sparseRowFnNat pos r.1 : ℤ) * f r.1) +
          (sumListNat neg : ℤ) * (O : ℤ) -
        ((sumListNat neg : ℤ) * (O : ℤ) + (∑ r : Fin R, (sparseRowFnNat neg r.1 : ℤ) * f r.1) +
          (sumListNat pos : ℤ) * (O : ℤ)) =
      (∑ r : Fin R, (sparseRowFnNat pos r.1 : ℤ) * f r.1) -
        (∑ r : Fin R, (sparseRowFnNat neg r.1 : ℤ) * f r.1) := by ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma evalSparseCombTreeNat_eq_packRowNat (B fuel R C : ℕ) (mat : ℕ → ℕ → ℕ)
    (hfuel : R < 2 ^ fuel) :
    ∀ (rw : List (ℕ × ℕ)),
      (∀ p ∈ rw, p.1 < R) →
      evalSparseCombTreeNat (BTree.ofFnFuel fuel R (fun r => packRowNat B C (mat r))) rw =
        packRowNat B C (fun j => evalCombFnNat (fun r => mat r j) rw)
  | [], _ => by simp [evalSparseCombTreeNat, evalCombFnNat, packRowNat_zero]
  | (idx, v) :: rest, hlt => by
    have hidx : idx < R := hlt (idx, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < R := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    dsimp only [evalSparseCombTreeNat, evalCombFnNat]
    rw [BTree.getD_ofFnFuel 0 fuel R _ idx hfuel hidx,
        evalSparseCombTreeNat_eq_packRowNat B fuel R C mat hfuel rest hrest,
        packRowNat_mul, packRowNat_add]

def checkPosNegBounds (cnt R maxLen maxSum : ℕ) (posAt negAt : ℕ → List (ℕ × ℕ)) : Bool :=
  (List.range cnt).all fun i =>
    let pos := posAt i
    let neg := negAt i
    pos.all (fun p => decide (p.1 < R)) &&
    neg.all (fun p => decide (p.1 < R)) &&
    decide (pos.length ≤ maxLen) &&
    decide (neg.length ≤ maxLen) &&
    decide (sumListNat pos ≤ maxSum) &&
    decide (sumListNat neg ≤ maxSum)

lemma checkPosNegBounds_sound {cnt R maxLen maxSum : ℕ} {posAt negAt : ℕ → List (ℕ × ℕ)}
    (h : checkPosNegBounds cnt R maxLen maxSum posAt negAt = true) {i : ℕ} (hi : i < cnt) :
    (∀ p ∈ posAt i, p.1 < R) ∧ (∀ p ∈ negAt i, p.1 < R) ∧
      (posAt i).length ≤ maxLen ∧ (negAt i).length ≤ maxLen ∧
      sumListNat (posAt i) ≤ maxSum ∧ sumListNat (negAt i) ≤ maxSum := by
  unfold checkPosNegBounds at h
  rw [List.all_eq_true] at h
  have hr := h i (List.mem_range.mpr hi)
  dsimp only at hr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.1.1.1.1.1, hr.1.1.1.1.2, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2⟩

def checkCombZeroBlock (B O R fuel c0 m cnt : ℕ) (matNat : ℕ → ℕ → ℕ)
    (posAt negAt : ℕ → List (ℕ × ℕ)) : Bool :=
  forceNat (packRowNat B m (fun _ => 1)) fun ones =>
    withStrictNatTree fuel R (fun r => packRowNat B m (fun j => matNat r (c0 + j))) fun tree =>
      (List.range cnt).all fun i =>
        let pos := posAt i
        let neg := negAt i
        let lhs := evalSparseCombTreeNat tree pos + (sumListNat neg * O) * ones
        let rhs := evalSparseCombTreeNat tree neg + (sumListNat pos * O) * ones
        lhs == rhs

lemma checkCombZeroBlock_sound {B O M maxLen maxSum R fuel c0 m cnt : ℕ}
    {matInt : ℕ → ℕ → ℤ} {matNat : ℕ → ℕ → ℕ} {posAt negAt : ℕ → List (ℕ × ℕ)}
    (hfuel : R < 2 ^ fuel)
    (hbnd_mat : ∀ r < R, ∀ j < m,
      matNat r (c0 + j) ≤ M ∧ (matNat r (c0 + j) : ℤ) = (O : ℤ) + matInt r (c0 + j))
    (hcap : maxSum * M + maxSum * O < B)
    (hrows : checkPosNegBounds cnt R maxLen maxSum posAt negAt = true)
    (hblk : checkCombZeroBlock B O R fuel c0 m cnt matNat posAt negAt = true)
    {i : ℕ} (hi : i < cnt) {j : ℕ} (hj : j < m) :
    (∑ r : Fin R,
      ((sparseRowFnNat (posAt i) r.1 : ℤ) - (sparseRowFnNat (negAt i) r.1 : ℤ)) *
        matInt r.1 (c0 + j)) = 0 := by
  obtain ⟨hpos_lt, hneg_lt, _, _, hpos_sum, hneg_sum⟩ := checkPosNegBounds_sound hrows hi
  unfold checkCombZeroBlock at hblk
  rw [forceNat_eq, withStrictNatTree_eq, List.all_eq_true] at hblk
  have heq_pack := beq_iff_eq.mp (hblk i (List.mem_range.mpr hi))
  rw [evalSparseCombTreeNat_eq_packRowNat B fuel R m (fun r j' => matNat r (c0 + j')) hfuel
        (posAt i) hpos_lt,
      evalSparseCombTreeNat_eq_packRowNat B fuel R m (fun r j' => matNat r (c0 + j')) hfuel
        (negAt i) hneg_lt,
      packRowNat_mul, packRowNat_mul, packRowNat_add, packRowNat_add] at heq_pack
  have hlhs_lt : ∀ j' < m,
      evalCombFnNat (fun r => matNat r (c0 + j')) (posAt i) + sumListNat (negAt i) * O * 1 < B := by
    intro j' hj'
    rw [Nat.mul_one]
    have h1 := evalCombFnNat_le R M (fun r => matNat r (c0 + j'))
      (fun r hr => (hbnd_mat r hr j' hj').1) (posAt i) hpos_lt
    calc evalCombFnNat (fun r => matNat r (c0 + j')) (posAt i) + sumListNat (negAt i) * O
        ≤ sumListNat (posAt i) * M + sumListNat (negAt i) * O :=
          Nat.add_le_add_right h1 _
      _ ≤ maxSum * M + maxSum * O :=
          Nat.add_le_add (Nat.mul_le_mul_right M hpos_sum) (Nat.mul_le_mul_right O hneg_sum)
      _ < B := hcap
  have hrhs_lt : ∀ j' < m,
      evalCombFnNat (fun r => matNat r (c0 + j')) (negAt i) + sumListNat (posAt i) * O * 1 < B := by
    intro j' hj'
    rw [Nat.mul_one]
    have h1 := evalCombFnNat_le R M (fun r => matNat r (c0 + j'))
      (fun r hr => (hbnd_mat r hr j' hj').1) (negAt i) hneg_lt
    calc evalCombFnNat (fun r => matNat r (c0 + j')) (negAt i) + sumListNat (posAt i) * O
        ≤ sumListNat (negAt i) * M + sumListNat (posAt i) * O :=
          Nat.add_le_add_right h1 _
      _ ≤ maxSum * M + maxSum * O :=
          Nat.add_le_add (Nat.mul_le_mul_right M hneg_sum) (Nat.mul_le_mul_right O hpos_sum)
      _ < B := hcap
  have hslot := packRowNat_inj m _ _ hlhs_lt hrhs_lt heq_pack j hj
  simp only [Nat.mul_one] at hslot
  have hdiff := evalCombFnNat_shift_diff R O (fun r => matInt r (c0 + j))
    (fun r => matNat r (c0 + j)) (fun r hr => (hbnd_mat r hr j hj).2)
    (posAt i) (negAt i) hpos_lt hneg_lt
  rw [hslot, sub_self] at hdiff
  exact hdiff.symm

/-! ### Definitions for Certificates 1, 2, 3 (`Saari.EqualMassDimThree.RuppertDefs`) -/

lemma k0_bounds_cert : checkPosNegBounds 41 396 396 k0MaxSum k0PosAt k0NegAt = true := by decide +kernel
lemma k1_bounds_cert : checkPosNegBounds 94 396 396 16384 k1PosAt k1NegAt = true := by decide +kernel

def mLeftEntry (r430 c219 : ℕ) : ℤ :=
  if r430 < 41 then
    ∑ r : Fin 396, k0RowFn r430 r.1 * n1Entry r.1 c219
  else if r430 < 336 then
    n0Entry (idxBAt (r430 - 41)) c219
  else
    0

def mRightEntry (r430 c219 : ℕ) : ℤ :=
  if r430 < 41 then
    0
  else if r430 < 336 then
    n1Entry (idxBAt (r430 - 41)) c219
  else
    ∑ r : Fin 396, k1RowFn (r430 - 336) r.1 * n0Entry r.1 c219

def m430Entry (r430 c430 : ℕ) : ℤ :=
  if c430 < 219 then
    mLeftEntry r430 c430
  else
    mRightEntry r430 (b2KeptAt (c430 - 219))

def checkIdxBBounds : Bool :=
  (List.range 295).all fun i => decide (idxBAt i < 396)

lemma idxBList_ok : checkIdxBBounds = true := by decide +kernel

lemma idxBAt_lt (i : ℕ) (hi : i < 295) : idxBAt i < 396 := by
  have h := idxBList_ok
  unfold checkIdxBBounds at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

lemma c8_bounds_cert : checkPosNegBounds 8 211 211 4096 c8PosAt c8NegAt = true := by decide +kernel

def checkB2Split219 : Bool :=
  ((List.range 211).all fun i =>
    let c := b2KeptAt i
    decide (c < 219) && (invB2At c == i)) &&
  ((List.range 8).all fun j =>
    let c := b2DepAt j
    decide (c < 219) && (invB2At c == 211 + j)) &&
  ((List.range 219).all fun c =>
    let idx := invB2At c
    decide (idx < 219) &&
      if idx < 211 then b2KeptAt idx == c else b2DepAt (idx - 211) == c)

lemma perm430_cert : checkB2Split219 = true := by decide +kernel

lemma b2KeptAt_lt (i : ℕ) (hi : i < 211) : b2KeptAt i < 219 := by
  have hb2 := perm430_cert
  unfold checkB2Split219 at hb2
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb2
  exact (hb2.1.1 i (List.mem_range.mpr hi)).1

lemma b2DepAt_lt (j : ℕ) (hj : j < 8) : b2DepAt j < 219 := by
  have hb2 := perm430_cert
  unfold checkB2Split219 at hb2
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb2
  exact (hb2.1.2 j (List.mem_range.mpr hj)).1

def checkC8OnN1IdxB : Bool :=
  (List.range 295).all fun iB =>
    let r := idxBAt iB
    withStrictNatTree 8 219 (n1ShiftNat r) fun rTree =>
      (List.range 8).all fun j =>
        let pos := c8PosAt j
        let neg := c8NegAt j
        let lhs := rTree.getD 0 (b2DepAt j) +
          evalCombFnNat (fun i => rTree.getD 0 (b2KeptAt i)) neg + sumListNat pos * 1024
        let rhs := 1024 +
          evalCombFnNat (fun i => rTree.getD 0 (b2KeptAt i)) pos + sumListNat neg * 1024
        lhs == rhs

def n0C8ResidInt (r j : ℕ) : ℤ :=
  n0Entry r (b2DepAt j) - ∑ i : Fin 211, c8ColFn j i.1 * n0Entry r (b2KeptAt i.1)

def n0C8ResidShiftFromTree (rTree : BTree ℕ) (j : ℕ) : ℕ :=
  (c8ResidOffset + rTree.getD 0 (b2DepAt j) +
    evalCombFnNat (fun i => rTree.getD 0 (b2KeptAt i)) (c8NegAt j) + sumListNat (c8PosAt j) * 131072) -
  (131072 + evalCombFnNat (fun i => rTree.getD 0 (b2KeptAt i)) (c8PosAt j) + sumListNat (c8NegAt j) * 131072)

def n0C8ResidShiftNat (r j : ℕ) : ℕ :=
  n0C8ResidShiftFromTree (BTree.ofFnFuel 8 219 (n0ShiftNat r)) j

def packN0C8ResidRowFast (r : ℕ) : ℕ :=
  withStrictNatTree 8 219 (n0ShiftNat r) fun rTree =>
    packRowNat c8ResidPackBase 8 (n0C8ResidShiftFromTree rTree)

lemma packN0C8ResidRowFast_eq (r : ℕ) :
    packN0C8ResidRowFast r = packRowNat c8ResidPackBase 8 (n0C8ResidShiftNat r) := by
  unfold packN0C8ResidRowFast n0C8ResidShiftNat
  rw [withStrictNatTree_eq]

def checkC8OnK1N0 : Bool :=
  forceNat (packRowNat c8ResidPackBase 8 (fun _ => 1)) fun ones =>
    withStrictNatTree 9 396 packN0C8ResidRowFast fun tree =>
      (List.range 94).all fun i =>
        let pos := k1PosAt i
        let neg := k1NegAt i
        let lhs := evalSparseCombTreeNat tree pos + (sumListNat neg * c8ResidOffset) * ones
        let rhs := evalSparseCombTreeNat tree neg + (sumListNat pos * c8ResidOffset) * ones
        lhs == rhs

lemma checkC8OnK1N0_eq_block :
    checkC8OnK1N0 =
      checkCombZeroBlock c8ResidPackBase c8ResidOffset 396 9 0 8 94
        n0C8ResidShiftNat k1PosAt k1NegAt := by
  have hfn : packN0C8ResidRowFast =
      (fun r => packRowNat c8ResidPackBase 8 (fun j => n0C8ResidShiftNat r (0 + j))) := by
    funext r
    rw [packN0C8ResidRowFast_eq]
    exact congrArg (packRowNat c8ResidPackBase 8) (funext fun j => by simp)
  unfold checkC8OnK1N0 checkCombZeroBlock
  rw [hfn]

/-! ### Definitions for Certificate 3 (`M430` Mod-`11` Sparse LU) -/

def checkStrictlyIncBound (lb ub : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (j, v) :: rest =>
    decide (lb ≤ j) && decide (j < ub) && decide (v < 11) &&
      checkStrictlyIncBound (j + 1) ub rest

lemma checkStrictlyIncBound_mono_lb {lb₁ lb₂ ub : ℕ} (hle : lb₁ ≤ lb₂) :
    ∀ (row : List (ℕ × ℕ)),
      checkStrictlyIncBound lb₂ ub row = true →
      checkStrictlyIncBound lb₁ ub row = true
  | [], _ => rfl
  | (c, v) :: rest, hchk => by
    dsimp only [checkStrictlyIncBound] at hchk ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    exact ⟨⟨⟨le_trans hle hchk.1.1.1, hchk.1.1.2⟩, hchk.1.2⟩, hchk.2⟩

lemma sparseRowFnNat_eq_zero_of_lt :
    ∀ (lb ub : ℕ) (row : List (ℕ × ℕ)),
      checkStrictlyIncBound lb ub row = true →
      ∀ j < lb, sparseRowFnNat row j = 0
  | _, _, [], _, _, _ => rfl
  | lb, ub, (c, v) :: rest, hchk, j, hj => by
    dsimp only [checkStrictlyIncBound] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hne : c ≠ j := by omega
    dsimp only [sparseRowFnNat]
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_add]
    exact sparseRowFnNat_eq_zero_of_lt (c + 1) ub rest hchk.2 j (by omega)

lemma sparseRowFnNat_eq_zero_of_ge :
    ∀ (lb ub : ℕ) (row : List (ℕ × ℕ)),
      checkStrictlyIncBound lb ub row = true →
      ∀ j, ub ≤ j → sparseRowFnNat row j = 0
  | _, _, [], _, _, _ => rfl
  | lb, ub, (c, v) :: rest, hchk, j, hj => by
    dsimp only [checkStrictlyIncBound] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hne : c ≠ j := by omega
    dsimp only [sparseRowFnNat]
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_add]
    exact sparseRowFnNat_eq_zero_of_ge (c + 1) ub rest hchk.2 j hj

lemma sparseRowFnNat_le_ten :
    ∀ (lb ub : ℕ) (row : List (ℕ × ℕ)),
      checkStrictlyIncBound lb ub row = true →
      ∀ j, sparseRowFnNat row j ≤ 10
  | _, _, [], _, _ => by simp [sparseRowFnNat]
  | lb, ub, (c, v) :: rest, hchk, j => by
    dsimp only [checkStrictlyIncBound] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    dsimp only [sparseRowFnNat]
    split_ifs with hcj
    · subst hcj
      rw [sparseRowFnNat_eq_zero_of_lt (c + 1) ub rest hchk.2 c (by omega), add_zero]
      omega
    · rw [zero_add]
      exact sparseRowFnNat_le_ten (c + 1) ub rest hchk.2 j

def packSortedSparse65536 : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | _, 0, _ => 0
  | _, _ + 1, [] => 0
  | cur, m + 1, (c, v) :: rest =>
    if c = cur then
      v + 65536 * packSortedSparse65536 (cur + 1) m rest
    else
      65536 * packSortedSparse65536 (cur + 1) m ((c, v) :: rest)

lemma packSortedSparse65536_eq :
    ∀ (m cur ub : ℕ) (row : List (ℕ × ℕ)),
      checkStrictlyIncBound cur ub row = true →
      packSortedSparse65536 cur m row =
        packRow65536 m (fun k => sparseRowFnNat row (cur + k))
  | 0, _, _, _, _ => rfl
  | m + 1, cur, ub, [], _ => by
    simp [packSortedSparse65536, packRow65536, packRowNat, sparseRowFnNat, packRowNat_zero]
  | m + 1, cur, ub, (c, v) :: rest, hchk => by
    dsimp only [checkStrictlyIncBound] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    dsimp only [packSortedSparse65536, packRow65536, packRowNat]
    split_ifs with hcc
    · subst hcc
      have h0 : sparseRowFnNat ((c, v) :: rest) (c + 0) = v := by
        dsimp only [sparseRowFnNat]
        rw [Nat.add_zero, ite_eq_left_iff.mpr fun h => absurd rfl h,
            sparseRowFnNat_eq_zero_of_lt (c + 1) ub rest hchk.2 c (by omega), add_zero]
      rw [h0, packSortedSparse65536_eq m (c + 1) ub rest hchk.2]
      refine congrArg (fun fn => v + 65536 * packRow65536 m fn) (funext fun k => ?_)
      dsimp only [sparseRowFnNat]
      have hne : c ≠ c + 1 + k := by omega
      have hadd : c + (k + 1) = c + 1 + k := by omega
      rw [hadd, ite_eq_right_iff.mpr fun h => absurd h hne, zero_add]
    · have hgt : cur + 1 ≤ c := by omega
      have hchk' : checkStrictlyIncBound (cur + 1) ub ((c, v) :: rest) = true := by
        dsimp only [checkStrictlyIncBound]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hgt, hchk.1.1.2⟩, hchk.1.2⟩, hchk.2⟩
      have h0 : sparseRowFnNat ((c, v) :: rest) (cur + 0) = 0 :=
        sparseRowFnNat_eq_zero_of_lt (cur + 1) ub ((c, v) :: rest) hchk' cur (by omega)
      rw [h0, zero_add, packSortedSparse65536_eq m (cur + 1) ub ((c, v) :: rest) hchk']
      refine congrArg (fun fn => 65536 * packRow65536 m fn) (funext fun k => ?_)
      congr 1; omega

def n0Mod11Nat (r c : ℕ) : ℕ := (n0ShiftNat r c + 4) % 11
def n1Mod11Nat (r c : ℕ) : ℕ := (n1ShiftNat r c + 10) % 11

lemma n0Mod11Nat_spec (r : ℕ) (hr : r < 396) (c : ℕ) (hc : c < 219) :
    n0Mod11Nat r c ≤ 10 ∧ ((n0Mod11Nat r c : ℕ) : ZMod 11) = ((n0Entry r c : ℤ) : ZMod 11) := by
  unfold n0Mod11Nat
  constructor
  · have := Nat.mod_lt (n0ShiftNat r c + 4) (by decide : 0 < 11); omega
  · have h1 : (((n0ShiftNat r c + 4 : ℕ) : ℤ) : ZMod 11) =
        (131072 : ZMod 11) + ((n0Entry r c : ℤ) : ZMod 11) + 4 := by
      rw [Nat.cast_add, (n0ShiftNat_spec r hr c hc).2]; push_cast; ring
    rw [ZMod.natCast_mod, ← Int.cast_natCast (n0ShiftNat r c + 4), h1]
    have h0 : (131072 : ZMod 11) + 4 = 0 := by decide
    linear_combination h0

lemma n1Mod11Nat_spec (r : ℕ) (hr : r < 396) (c : ℕ) (hc : c < 219) :
    n1Mod11Nat r c ≤ 10 ∧ ((n1Mod11Nat r c : ℕ) : ZMod 11) = ((n1Entry r c : ℤ) : ZMod 11) := by
  unfold n1Mod11Nat
  constructor
  · have := Nat.mod_lt (n1ShiftNat r c + 10) (by decide : 0 < 11); omega
  · have h1 : (((n1ShiftNat r c + 10 : ℕ) : ℤ) : ZMod 11) =
        (1024 : ZMod 11) + ((n1Entry r c : ℤ) : ZMod 11) + 10 := by
      rw [Nat.cast_add, (n1ShiftNat_spec r hr c hc).2]; push_cast; ring
    rw [ZMod.natCast_mod, ← Int.cast_natCast (n1ShiftNat r c + 10), h1]
    have h0 : (1024 : ZMod 11) + 10 = 0 := by decide
    linear_combination h0

def evalCombFnMod11Coeff (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (idx, v) :: rest => (v % 11) * f idx + evalCombFnMod11Coeff f rest

def evalCombTreeMod11Coeff (tree : BTree ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (idx, v) :: rest => (v % 11) * tree.getD 0 idx + evalCombTreeMod11Coeff tree rest

lemma evalCombTreeMod11Coeff_eq_packRow65536 (fuel R C : ℕ) (mat : ℕ → ℕ → ℕ)
    (hfuel : R < 2 ^ fuel) :
    ∀ (rw : List (ℕ × ℕ)),
      (∀ p ∈ rw, p.1 < R) →
      evalCombTreeMod11Coeff (BTree.ofFnFuel fuel R (fun r => packRow65536 C (mat r))) rw =
        packRow65536 C (fun c => evalCombFnMod11Coeff (fun r => mat r c) rw)
  | [], _ => by simp [evalCombTreeMod11Coeff, evalCombFnMod11Coeff, packRow65536, packRowNat_zero]
  | (idx, v) :: rest, hlt => by
    have hidx : idx < R := hlt (idx, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < R := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    dsimp only [evalCombTreeMod11Coeff, evalCombFnMod11Coeff]
    rw [BTree.getD_ofFnFuel 0 fuel R _ idx hfuel hidx,
        evalCombTreeMod11Coeff_eq_packRow65536 fuel R C mat hfuel rest hrest,
        packRowNat_mul, packRowNat_add]

lemma evalCombFnMod11Coeff_le_100_mul (R : ℕ) (f : ℕ → ℕ) (hf : ∀ r < R, f r ≤ 10) :
    ∀ (rw : List (ℕ × ℕ)),
      (∀ p ∈ rw, p.1 < R) →
      evalCombFnMod11Coeff f rw ≤ rw.length * 100
  | [], _ => by simp [evalCombFnMod11Coeff]
  | (idx, v) :: rest, hlt => by
    have hidx : idx < R := hlt (idx, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < R := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hv10 : v % 11 ≤ 10 := by have := Nat.mod_lt v (by decide : 0 < 11); omega
    dsimp only [evalCombFnMod11Coeff, List.length]
    calc (v % 11) * f idx + evalCombFnMod11Coeff f rest
        ≤ 10 * 10 + rest.length * 100 :=
          Nat.add_le_add (Nat.mul_le_mul hv10 (hf idx hidx))
            (evalCombFnMod11Coeff_le_100_mul R f hf rest hrest)
      _ = (rest.length + 1) * 100 := by ring

lemma evalCombFnMod11Coeff_cast (R : ℕ) (f : ℕ → ℕ) :
    ∀ (rw : List (ℕ × ℕ)),
      (∀ p ∈ rw, p.1 < R) →
      ((evalCombFnMod11Coeff f rw : ℕ) : ZMod 11) =
        ∑ r : Fin R, ((sparseRowFnNat rw r.1 : ℕ) : ZMod 11) * ((f r.1 : ℕ) : ZMod 11)
  | [], _ => by simp [evalCombFnMod11Coeff, sparseRowFnNat]
  | (idx, v) :: rest, hlt => by
    have hidx : idx < R := hlt (idx, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < R := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    dsimp only [evalCombFnMod11Coeff, sparseRowFnNat]
    push_cast
    rw [ZMod.natCast_mod v, evalCombFnMod11Coeff_cast R f rest hrest]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    let i0 : Fin R := ⟨idx, hidx⟩
    rw [Finset.sum_eq_single i0
      (fun b _ hb => by
        have hne : idx ≠ b.1 := fun h => hb (Fin.ext h.symm)
        simp [hne])
      (fun h => absurd (Finset.mem_univ i0) h)]
    simp [i0]

def unpackDiffMod11List : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m + 1, Sp, Sn =>
    (((Sp % 65536) % 11 + 11 - (Sn % 65536) % 11) % 11) ::
      unpackDiffMod11List m (Sp / 65536) (Sn / 65536)

def withUnpackDiffMod11ListCPS {β : Type} : ℕ → ℕ → ℕ → (List ℕ → β) → β
  | 0, _, _, k => k []
  | m + 1, Sp, Sn, k =>
    forceNat (((Sp % 65536) % 11 + 11 - (Sn % 65536) % 11) % 11) fun v =>
      withUnpackDiffMod11ListCPS m (Sp / 65536) (Sn / 65536) fun rest =>
        k (v :: rest)

lemma withUnpackDiffMod11ListCPS_eq {β : Type} :
    ∀ (m Sp Sn : ℕ) (k : List ℕ → β),
      withUnpackDiffMod11ListCPS m Sp Sn k = k (unpackDiffMod11List m Sp Sn)
  | 0, _, _, _ => rfl
  | m + 1, Sp, Sn, k => by
    dsimp only [withUnpackDiffMod11ListCPS, unpackDiffMod11List]
    rw [forceNat_eq, withUnpackDiffMod11ListCPS_eq m]

lemma unpackDiffMod11List_length :
    ∀ (m Sp Sn : ℕ), (unpackDiffMod11List m Sp Sn).length = m
  | 0, _, _ => rfl
  | m + 1, Sp, Sn => by simp [unpackDiffMod11List, unpackDiffMod11List_length m]

lemma listGetD_unpackDiffMod11List_cast :
    ∀ (m : ℕ) (fp fn : ℕ → ℕ),
      (∀ j < m, fp j < 65536 ∧ fn j < 65536) →
      ∀ j < m,
        ((listGetD 0 (unpackDiffMod11List m (packRow65536 m fp) (packRow65536 m fn)) j : ℕ) :
          ZMod 11) = ((fp j : ℕ) : ZMod 11) - ((fn j : ℕ) : ZMod 11)
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, fp, fn, hbnd, j, hj => by
    obtain ⟨hfp0, hfn0⟩ := hbnd 0 (Nat.zero_lt_succ m)
    dsimp only [unpackDiffMod11List, packRow65536, packRowNat]
    have hmp : (fp 0 + 65536 * packRowNat 65536 m (fun k => fp (k + 1))) % 65536 = fp 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfp0]
    have hmn : (fn 0 + 65536 * packRowNat 65536 m (fun k => fn (k + 1))) % 65536 = fn 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfn0]
    have hdp : (fp 0 + 65536 * packRowNat 65536 m (fun k => fp (k + 1))) / 65536 =
        packRowNat 65536 m (fun k => fp (k + 1)) := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 65536), Nat.div_eq_of_lt hfp0, zero_add]
    have hdn : (fn 0 + 65536 * packRowNat 65536 m (fun k => fn (k + 1))) / 65536 =
        packRowNat 65536 m (fun k => fn (k + 1)) := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 65536), Nat.div_eq_of_lt hfn0, zero_add]
    cases j with
    | zero =>
      dsimp only [listGetD]
      rw [hmp, hmn, ZMod.natCast_mod]
      have hle : fn 0 % 11 ≤ fp 0 % 11 + 11 := by
        have : fn 0 % 11 < 11 := Nat.mod_lt _ (by decide)
        omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod (fp 0), ZMod.natCast_mod (fn 0)]
      have h11 : ((11 : ℕ) : ZMod 11) = 0 := by decide
      rw [h11, add_zero]
    | succ k =>
      dsimp only [listGetD]
      rw [hdp, hdn]
      exact listGetD_unpackDiffMod11List_cast m (fun x => fp (x + 1)) (fun x => fn (x + 1))
        (fun x hx => hbnd (x + 1) (Nat.succ_lt_succ hx)) k (Nat.lt_of_succ_lt_succ hj)

end Saari.EqualMass
