import Saari.EqualMassDimOne.TriangleMarchIndepSplit

/-!
# Equal-Mass: a four-level register store for the kernel (`0 sorry`)

The kernel evaluates terms built from raw recursors and the accelerated `Nat` primitives two orders
of magnitude faster than terms going through instances, matchers and structural recursion
(measured on the march walk: `35 s` against `0.2 s` for the bookkeeping of `13355` instructions).
This module provides the store of the fast walks: registers newest first in blocks of `16`,
`16 × 16` and `16 × 16 × 16` (`get`: at most `4 + 3 · 16` list steps), written with `List.rec`,
`Nat.rec` and `Nat.ble / Nat.mod / Nat.div / Nat.sub`.  `TInv acc n l0 l1 l2 l3` is the invariant
(`acc`: the registers, oldest first); `get_eq`, `push_spec` are the specifications.
-/

namespace Saari.EqualMass
namespace NY

/-! ## The primitives in infix form (all `rfl`) -/

lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nsucc (a : ℕ) : Nat.succ a = a + 1 := rfl
lemma npred (a : ℕ) : Nat.pred a = a - 1 := rfl
lemma ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h
lemma ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
lemma beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a
lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true]; intro e; exact h (Nat.eq_of_beq_eq_true e)

section Store
variable {α : Type}

/-- `l.getD n d` by raw recursors. -/
def nthR (d : α) (l : List α) (n : ℕ) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun x _ ih n => Nat.rec (motive := fun _ => α) x (fun m _ => ih m) n) l n

lemma nthR_eq (d : α) : ∀ (l : List α) (n : ℕ), nthR d l n = l.getD n d
  | [], n => rfl
  | x :: xs, 0 => rfl
  | x :: xs, n + 1 => by
    show nthR d xs n = (x :: xs).getD (n + 1) d
    rw [List.getD_cons_succ]
    exact nthR_eq d xs n

/-- Position `k` from the newest register of a store with `n` registers. -/
def look (d : α) (n : ℕ) (l0 : List α) (l1 : List (List α)) (l2 : List (List (List α)))
    (l3 : List (List (List (List α)))) (k : ℕ) : α :=
  cond (Nat.ble (Nat.succ k) (Nat.mod n 16)) (nthR d l0 k) <|
    (fun k1 c1 =>
      cond (Nat.ble (Nat.succ (Nat.div k1 16)) c1)
        (nthR d (nthR [] l1 (Nat.div k1 16)) (Nat.mod k1 16)) <|
        (fun k2 c2 =>
          cond (Nat.ble (Nat.succ (Nat.div k2 256)) c2)
            (nthR d (nthR [] (nthR [] l2 (Nat.div k2 256)) (Nat.mod (Nat.div k2 16) 16))
              (Nat.mod k2 16)) <|
            (fun k3 =>
              nthR d (nthR [] (nthR [] (nthR [] l3 (Nat.div k3 4096)) (Nat.mod (Nat.div k3 256) 16))
                (Nat.mod (Nat.div k3 16) 16)) (Nat.mod k3 16))
              (Nat.sub k2 (Nat.mul 256 c2)))
          (Nat.sub k1 (Nat.mul 16 c1)) (Nat.mod (Nat.div n 256) 16))
      (Nat.sub k (Nat.mod n 16)) (Nat.mod (Nat.div n 16) 16)

/-- Register `i` of a store with `n` registers (`d` outside). -/
def get (d : α) (n : ℕ) (l0 : List α) (l1 : List (List α)) (l2 : List (List (List α)))
    (l3 : List (List (List (List α)))) (i : ℕ) : α :=
  cond (Nat.ble n i) d (look d n l0 l1 l2 l3 (Nat.sub (Nat.pred n) i))

/-- Push `v` on a store with `n` registers and continue with the new store. -/
def push {β : Type} (v : α) (n : ℕ) (l0 : List α) (l1 : List (List α))
    (l2 : List (List (List α))) (l3 : List (List (List (List α))))
    (k : ℕ → List α → List (List α) → List (List (List α)) → List (List (List (List α))) → β) :
    β :=
  (fun n1 =>
    cond (Nat.beq (Nat.mod n1 16) 0)
      (cond (Nat.beq (Nat.mod n1 256) 0)
        (cond (Nat.beq (Nat.mod n1 4096) 0)
          (k n1 [] [] [] ((((v :: l0) :: l1) :: l2) :: l3))
          (k n1 [] [] (((v :: l0) :: l1) :: l2) l3))
        (k n1 [] ((v :: l0) :: l1) l2 l3))
      (k n1 (v :: l0) l1 l2 l3)) (Nat.succ n)

/-- Invariant of the store: `acc` are the registers, oldest first. -/
structure TInv (acc : List α) (n : ℕ) (l0 : List α) (l1 : List (List α))
    (l2 : List (List (List α))) (l3 : List (List (List (List α)))) : Prop where
  hn : n = acc.length
  hrev : l0 ++ (l1.flatten ++ (l2.flatten.flatten ++ l3.flatten.flatten.flatten)) = acc.reverse
  h0 : l0.length = n % 16
  h1 : l1.length = n / 16 % 16
  h2 : l2.length = n / 256 % 16
  b1 : ∀ b ∈ l1, b.length = 16
  b2 : ∀ B ∈ l2, B.length = 16 ∧ ∀ b ∈ B, b.length = 16
  b3 : ∀ C ∈ l3, C.length = 16 ∧ ∀ B ∈ C, B.length = 16 ∧ ∀ b ∈ B, b.length = 16

lemma TInv_nil : TInv ([] : List α) 0 [] [] [] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩

lemma getD_flatten_unif {β : Type} (b : ℕ) (hb : 0 < b) (d : β) :
    ∀ (L : List (List β)), (∀ x ∈ L, x.length = b) →
      ∀ p, L.flatten.getD p d = (L.getD (p / b) []).getD (p % b) d
  | [], _, p => by simp
  | x :: xs, h, p => by
    have hx : x.length = b := h x (by simp)
    have ih := getD_flatten_unif b hb d xs (fun y hy => h y (by simp [hy]))
    rw [List.flatten_cons]
    by_cases hp : p < b
    · have h1 : p / b = 0 := Nat.div_eq_of_lt hp
      have h2 : p % b = p := Nat.mod_eq_of_lt hp
      rw [h1, h2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : p < x.length),
        List.getElem?_cons_zero, Option.getD_some]
    · have hp' : b ≤ p := not_lt.mp hp
      have h1 : p / b = (p - b) / b + 1 := by
        conv_lhs => rw [show p = (p - b) + b by omega]
        exact Nat.add_div_right _ hb
      have h2 : p % b = (p - b) % b := Nat.mod_eq_sub_mod hp'
      have h3 := ih (p - b)
      rw [h1, h2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega : x.length ≤ p), hx] at h3 ⊢
      exact h3

lemma length_flatten_unif {β : Type} (b : ℕ) :
    ∀ (L : List (List β)), (∀ x ∈ L, x.length = b) → L.flatten.length = b * L.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x.length = b := h x (by simp)
    have ih := length_flatten_unif b xs (fun y hy => h y (by simp [hy]))
    rw [List.flatten_cons, List.length_append, ih, hx, List.length_cons]
    ring

lemma getD_append_lt (d : α) (a b : List α) (p : ℕ) (h : p < a.length) :
    (a ++ b).getD p d = a.getD p d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_append_ge (d : α) (a b : List α) (p : ℕ) (h : a.length ≤ p) :
    (a ++ b).getD p d = b.getD (p - a.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

lemma look_eq {acc : List α} {n : ℕ} {l0 : List α} {l1 : List (List α)}
    {l2 : List (List (List α))} {l3 : List (List (List (List α)))}
    (h : TInv acc n l0 l1 l2 l3) (d : α) (k : ℕ) :
    look d n l0 l1 l2 l3 k =
      (l0 ++ (l1.flatten ++ (l2.flatten.flatten ++ l3.flatten.flatten.flatten))).getD k d := by
  obtain ⟨_, _, h0, h1, h2, b1, b2, b3⟩ := h
  have f1 : l1.flatten.length = 16 * l1.length := length_flatten_unif 16 l1 b1
  have b2' : ∀ x ∈ l2.flatten, x.length = 16 := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := List.mem_flatten.mp hx
    exact (b2 B hB).2 x hxB
  have f2a : l2.flatten.length = 16 * l2.length := length_flatten_unif 16 l2 fun B hB => (b2 B hB).1
  have f2 : l2.flatten.flatten.length = 256 * l2.length := by
    rw [length_flatten_unif 16 _ b2', f2a]; ring
  have b3a : ∀ B ∈ l3.flatten, B.length = 16 ∧ ∀ b ∈ B, b.length = 16 := by
    intro B hB
    obtain ⟨C, hC, hBC⟩ := List.mem_flatten.mp hB
    exact (b3 C hC).2 B hBC
  have b3' : ∀ x ∈ l3.flatten.flatten, x.length = 16 := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := List.mem_flatten.mp hx
    exact (b3a B hB).2 x hxB
  simp only [look, nmod, ndiv, nsub, nmul, nsucc, nthR_eq]
  by_cases c0 : k < n % 16
  · rw [ble_true (show k + 1 ≤ n % 16 from c0), Bool.cond_true,
      getD_append_lt d _ _ _ (by omega)]
  · rw [ble_false (show ¬ k + 1 ≤ n % 16 from c0), Bool.cond_false,
      getD_append_ge d _ _ _ (by omega), h0]
    generalize k - n % 16 = k1
    by_cases c1 : k1 / 16 < n / 16 % 16
    · rw [ble_true (show k1 / 16 + 1 ≤ n / 16 % 16 from c1), Bool.cond_true,
        getD_append_lt d _ _ _ (by rw [f1, h1]; omega),
        getD_flatten_unif 16 (by norm_num) d l1 b1]
    · rw [ble_false (show ¬ k1 / 16 + 1 ≤ n / 16 % 16 from c1), Bool.cond_false,
        getD_append_ge d _ _ _ (by rw [f1, h1]; omega), f1, h1]
      generalize k1 - 16 * (n / 16 % 16) = k2
      by_cases c2 : k2 / 256 < n / 256 % 16
      · rw [ble_true (show k2 / 256 + 1 ≤ n / 256 % 16 from c2), Bool.cond_true,
          getD_append_lt d _ _ _ (by rw [f2, h2]; omega),
          getD_flatten_unif 16 (by norm_num) d _ b2',
          getD_flatten_unif 16 (by norm_num) [] l2 fun B hB => (b2 B hB).1]
        have : k2 / 16 / 16 = k2 / 256 := by omega
        rw [this]
      · rw [ble_false (show ¬ k2 / 256 + 1 ≤ n / 256 % 16 from c2), Bool.cond_false,
          getD_append_ge d _ _ _ (by rw [f2, h2]; omega), f2, h2]
        generalize k2 - 256 * (n / 256 % 16) = k3
        rw [getD_flatten_unif 16 (by norm_num) d _ b3',
          getD_flatten_unif 16 (by norm_num) [] _ fun B hB => (b3a B hB).1,
          getD_flatten_unif 16 (by norm_num) [] l3 fun C hC => (b3 C hC).1]
        have e1 : k3 / 16 / 16 / 16 = k3 / 4096 := by omega
        have e2 : k3 / 16 / 16 % 16 = k3 / 256 % 16 := by omega
        rw [e1, e2]

/-- Specification of `get`. -/
theorem get_eq {acc : List α} {n : ℕ} {l0 : List α} {l1 : List (List α)}
    {l2 : List (List (List α))} {l3 : List (List (List (List α)))}
    (h : TInv acc n l0 l1 l2 l3) (d : α) (i : ℕ) : get d n l0 l1 l2 l3 i = acc.getD i d := by
  unfold get
  by_cases hi : n ≤ i
  · rw [ble_true hi, Bool.cond_true]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [← h.hn]; exact hi : acc.length ≤ i), Option.getD_none]
  · rw [ble_false hi, Bool.cond_false, look_eq h, h.hrev]
    have hn := h.hn
    simp only [List.getD_eq_getElem?_getD, nsub, npred]
    rw [List.getElem?_reverse (by omega)]
    congr 2
    omega

/-- Specification of `push`. -/
theorem push_spec {β : Type} {acc : List α} {n : ℕ} {l0 : List α} {l1 : List (List α)}
    {l2 : List (List (List α))} {l3 : List (List (List (List α)))}
    (h : TInv acc n l0 l1 l2 l3) (v : α)
    (k : ℕ → List α → List (List α) → List (List (List α)) → List (List (List (List α))) → β) :
    ∃ l0' l1' l2' l3', TInv (acc ++ [v]) (n + 1) l0' l1' l2' l3' ∧
      push v n l0 l1 l2 l3 k = k (n + 1) l0' l1' l2' l3' := by
  obtain ⟨hn, hrev, h0, h1, h2, b1, b2, b3⟩ := h
  have hrev' : (v :: l0) ++ (l1.flatten ++ (l2.flatten.flatten ++ l3.flatten.flatten.flatten)) =
      (acc ++ [v]).reverse := by simp [← hrev]
  simp only [push, nmod, nsucc]
  by_cases c0 : (n + 1) % 16 = 0
  · rw [beq_true c0, Bool.cond_true]
    have hb0 : (v :: l0).length = 16 := by simp [h0]; omega
    by_cases c1 : (n + 1) % 256 = 0
    · rw [beq_true c1, Bool.cond_true]
      have hb1 : ((v :: l0) :: l1).length = 16 := by simp [h1]; omega
      have hb1' : ∀ b ∈ (v :: l0) :: l1, b.length = 16 := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hb0
        · exact b1 b hb
      by_cases c2 : (n + 1) % 4096 = 0
      · rw [beq_true c2, Bool.cond_true]
        refine ⟨[], [], [], _, ⟨by simp [hn], by simpa using hrev', by simp; omega, by simp; omega,
          by simp; omega, by simp, by simp, ?_⟩, rfl⟩
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hC
        · refine ⟨by simp [h2]; omega, ?_⟩
          intro B hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact ⟨hb1, hb1'⟩
          · exact b2 B hB
        · exact b3 C hC
      · rw [beq_false c2, Bool.cond_false]
        refine ⟨[], [], _, l3, ⟨by simp [hn], by simpa using hrev', by simp; omega, by simp; omega,
          by simp [h2]; omega, by simp, ?_, b3⟩, rfl⟩
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact ⟨hb1, hb1'⟩
        · exact b2 B hB
    · rw [beq_false c1, Bool.cond_false]
      refine ⟨[], _, l2, l3, ⟨by simp [hn], by simpa using hrev', by simp; omega,
        by simp [h1]; omega, by rw [h2]; omega, ?_, b2, b3⟩, rfl⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hb0
      · exact b1 b hb
  · rw [beq_false c0, Bool.cond_false]
    exact ⟨_, l1, l2, l3, ⟨by simp [hn], hrev', by simp [h0]; omega, by rw [h1]; omega,
      by rw [h2]; omega, b1, b2, b3⟩, rfl⟩

end Store

end NY
end Saari.EqualMass
