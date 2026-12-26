import Saari.EqualMassDimOne.TriangleElimSplit

/-!
# Equal-Mass, dimension one: products of elements stored as lists of short numbers

An element of `R_P[q, h]` packed in `q` is stored as a list (`α`-components) of lists (`h`-digits) of
signed numbers `Sg`.  `rmulH` multiplies two such elements; `Vh_rmulH`: evaluated at any base, it is
`RP.rmul`.  No number longer than one `h`-digit of the result is ever formed.

A signed number is a sign and a natural number, and no operation splits a natural number, so that a
kernel keeps every intermediate value once.
-/

namespace Saari.EqualMass
namespace Elim
namespace Split
open RP

/-- A signed number: `p n = n`, `m n = -n`. -/
inductive Sg where
  | p (n : ℕ)
  | m (n : ℕ)

namespace Sg

def val : Sg → ℤ
  | p n => (n : ℤ)
  | m n => -(n : ℤ)

def ofZ : ℤ → Sg
  | .ofNat n => p n
  | .negSucc n => m (n + 1)

def neg : Sg → Sg
  | p n => m n
  | m n => p n

def add : Sg → Sg → Sg
  | p a, p b => p (a + b)
  | m a, m b => m (a + b)
  | p a, m b => bif Nat.ble b a then p (a - b) else m (b - a)
  | m a, p b => bif Nat.ble a b then p (b - a) else m (a - b)

def mul : Sg → Sg → Sg
  | p a, p b => p (a * b)
  | m a, m b => p (a * b)
  | p a, m b => m (a * b)
  | m a, p b => m (a * b)

@[simp] lemma val_ofZ (c : ℤ) : (ofZ c).val = c := by
  cases c with
  | ofNat n => rfl
  | negSucc n => simp [ofZ, val, Int.negSucc_eq]

@[simp] lemma val_neg (a : Sg) : a.neg.val = -a.val := by cases a <;> simp [neg, val]

@[simp] lemma val_add (a b : Sg) : (a.add b).val = a.val + b.val := by
  cases a with
  | p a => cases b with
    | p b => simp [add, val]
    | m b =>
      cases h : Nat.ble b a
      · have : a ≤ b := by
          by_contra hc
          rw [Nat.ble_eq_true_of_le (by omega)] at h; exact absurd h (by simp)
        simp only [add, h, Bool.cond_false, val]; omega
      · have := Nat.le_of_ble_eq_true h
        simp only [add, h, Bool.cond_true, val]; omega
  | m a => cases b with
    | p b =>
      cases h : Nat.ble a b
      · have : b ≤ a := by
          by_contra hc
          rw [Nat.ble_eq_true_of_le (by omega)] at h; exact absurd h (by simp)
        simp only [add, h, Bool.cond_false, val]; omega
      · have := Nat.le_of_ble_eq_true h
        simp only [add, h, Bool.cond_true, val]; omega
    | m b => simp only [add, val]; push_cast; ring

@[simp] lemma val_mul (a b : Sg) : (a.mul b).val = a.val * b.val := by
  cases a <;> cases b <;> simp [mul, val]

end Sg

/-! ### Evaluation order -/

/-- `k x`, with the sign of `x` evaluated first. -/
def fs {β : Type} (x : Sg) (k : Sg → β) : β :=
  match x with
  | .p n => k (.p n)
  | .m n => k (.m n)

def fsl {β : Type} : List Sg → (List Sg → β) → β
  | [], k => k []
  | x :: xs, k => fs x fun x => fsl xs fun xs => k (x :: xs)

def fsh {β : Type} : List (List Sg) → (List (List Sg) → β) → β
  | [], k => k []
  | x :: xs, k => fsl x fun x => fsh xs fun xs => k (x :: xs)

@[simp] lemma fs_eq {β : Type} (x : Sg) (k : Sg → β) : fs x k = k x := by cases x <;> rfl

@[simp] lemma fsl_eq {β : Type} : ∀ (l : List Sg) (k : List Sg → β), fsl l k = k l
  | [], _ => rfl
  | x :: xs, k => by rw [fsl, fs_eq, fsl_eq xs]

@[simp] lemma fsh_eq {β : Type} : ∀ (l : List (List Sg)) (k : List (List Sg) → β), fsh l k = k l
  | [], _ => rfl
  | x :: xs, k => by rw [fsh, fsl_eq, fsh_eq xs]

/-! ### Digit lists -/

def addl : List Sg → List Sg → List Sg
  | [], y => y
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x.add y :: addl xs ys

/-- Product of digit lists (no carries). -/
def pmulD : List Sg → List Sg → List Sg
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => fsl (pmulD xs (y :: ys)) fun r => x.mul y :: addl (ys.map x.mul) r

/-- Value at the base `B`. -/
def vl (B : ℤ) (l : List Sg) : ℤ := lev B (l.map Sg.val)

@[simp] lemma vl_nil (B : ℤ) : vl B [] = 0 := rfl
@[simp] lemma vl_cons (B : ℤ) (x : Sg) (l : List Sg) : vl B (x :: l) = x.val + B * vl B l := rfl

@[simp] lemma vl_addl (B : ℤ) : ∀ x y, vl B (addl x y) = vl B x + vl B y
  | [], y => by simp [addl]
  | x :: xs, [] => by simp [addl]
  | x :: xs, y :: ys => by
    rw [addl, vl_cons, vl_cons, vl_cons, vl_addl B xs ys, Sg.val_add]; ring

lemma vl_map_mul (B : ℤ) (x : Sg) : ∀ l, vl B (l.map x.mul) = x.val * vl B l
  | [] => by simp
  | y :: ys => by rw [List.map_cons, vl_cons, vl_cons, vl_map_mul B x ys, Sg.val_mul]; ring

lemma vl_map_neg (B : ℤ) : ∀ l : List Sg, vl B (l.map Sg.neg) = -vl B l
  | [] => by simp
  | y :: ys => by rw [List.map_cons, vl_cons, vl_cons, vl_map_neg B ys, Sg.val_neg]; ring

@[simp] lemma vl_pmulD (B : ℤ) : ∀ x y, vl B (pmulD x y) = vl B x * vl B y
  | [], _ => by simp [pmulD]
  | _ :: _, [] => by simp [pmulD]
  | x :: xs, y :: ys => by
    rw [pmulD, fsl_eq, vl_cons, vl_addl, vl_map_mul, vl_pmulD B xs (y :: ys), Sg.val_mul]
    simp only [vl_cons]; ring

/-! ### Elements -/

def laddH : List (List Sg) → List (List Sg) → List (List Sg)
  | [], b => b
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => addl x y :: laddH xs ys

def negH (a : List (List Sg)) : List (List Sg) := a.map fun l => l.map Sg.neg

def lsubH : List (List Sg) → List (List Sg) → List (List Sg)
  | [], b => negH b
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => addl x (y.map Sg.neg) :: lsubH xs ys

/-- `RP.rmul` on elements; `Pn` is the list of the negated coefficients of `P`. -/
def rmulH (Pn : List Sg) : List (List Sg) → List (List Sg) → List (List Sg)
  | [], _ => []
  | c :: cs, b =>
    fsh (rmulH Pn cs b) fun r =>
    fsl (r.getD (Pn.length - 1) []) fun t =>
    fsh (laddH ([] :: r.take (Pn.length - 1)) (Pn.map fun p => t.map p.mul)) fun v =>
    fsh (b.map (pmulD c)) fun m => laddH m v

/-- Values of the components at the base `B`. -/
def Vh (B : ℤ) (a : List (List Sg)) : List ℤ := a.map (vl B)

lemma Vh_laddH (B : ℤ) : ∀ a b, Vh B (laddH a b) = ladd (Vh B a) (Vh B b)
  | [], b => by simp [laddH, Vh, ladd]
  | x :: xs, [] => by simp [laddH, Vh, ladd]
  | x :: xs, y :: ys => by
    have ih := Vh_laddH B xs ys
    simp only [Vh] at ih ⊢
    simp only [laddH, List.map_cons, ladd, vl_addl, ih]

lemma Vh_lsubH (B : ℤ) : ∀ a b, Vh B (lsubH a b) = lsub (Vh B a) (Vh B b)
  | [], b => by simp [lsubH, negH, Vh, lsub, vl_map_neg]
  | x :: xs, [] => by simp [lsubH, Vh, lsub]
  | x :: xs, y :: ys => by
    have ih := Vh_lsubH B xs ys
    simp only [Vh] at ih ⊢
    simp only [lsubH, List.map_cons, lsub, vl_addl, vl_map_neg, ih, sub_eq_add_neg]

lemma getD_Vh (B : ℤ) : ∀ (a : List (List Sg)) (i : ℕ), (Vh B a).getD i 0 = vl B (a.getD i [])
  | [], i => by simp [Vh]
  | x :: xs, 0 => by simp [Vh]
  | x :: xs, i + 1 => by simpa [Vh] using getD_Vh B xs i

/-- The negated coefficients of `P`. -/
def ngP (P : List ℤ) : List Sg := P.map fun p => Sg.ofZ (-p)

theorem Vh_rmulH (B : ℤ) (P : List ℤ) (b : List (List Sg)) : ∀ a,
    Vh B (rmulH (ngP P) a b) = rmul P (Vh B a) (Vh B b)
  | [] => rfl
  | c :: cs => by
    have hl : (ngP P).length = P.length := by simp [ngP]
    have e1 : Vh B (b.map (pmulD c)) = lsmul (vl B c) (Vh B b) := by
      simp only [Vh, lsmul, List.map_map]
      exact List.map_congr_left fun y _ => vl_pmulD B c y
    have e2 : ∀ t : List Sg, Vh B ((ngP P).map fun p => t.map p.mul) = P.map fun p => -p * vl B t := by
      intro t
      simp only [Vh, ngP, List.map_map]
      exact List.map_congr_left fun p _ => by simp [Function.comp, vl_map_mul]
    have e3 : ∀ (r : List (List Sg)) (n : ℕ), Vh B ([] :: r.take n) = 0 :: (Vh B r).take n := by
      intro r n; simp [Vh, List.map_take]
    simp only [rmulH, fsh_eq, fsl_eq, hl, Vh_laddH, e1, e2, e3]
    rw [show Vh B (c :: cs) = vl B c :: Vh B cs from rfl, rmul, shiftRed, ← getD_Vh,
      Vh_rmulH B P b cs]

/-! ### Conversions -/

/-- Entries as single digits. -/
def sg1 (a : List ℤ) : List (List Sg) := a.map fun c => [Sg.ofZ c]

@[simp] lemma Vh_sg1 (B : ℤ) (a : List ℤ) : Vh B (sg1 a) = a := by
  simp only [Vh, sg1, List.map_map]
  conv_rhs => rw [← List.map_id a]
  exact List.map_congr_left fun c _ => by simp

/-- Value of a digit list at `2^w`, by shifts. -/
def vlZ (w : ℕ) : List Sg → ℤ
  | [] => 0
  | [x] => x.val
  | x :: y :: l => x.val + shZ (vlZ w (y :: l)) w

lemma vlZ_eq (w : ℕ) : ∀ l, vlZ w l = vl ((2 ^ w : ℕ) : ℤ) l
  | [] => rfl
  | [x] => by simp [vlZ]
  | x :: y :: l => by rw [vlZ, shZ_eq, vlZ_eq w (y :: l), vl_cons _ x, mul_comm]

/-- `RP.rmul` on integers through `Sg`. -/
def rmulF (P : List ℤ) (a b : List ℤ) : List ℤ := (rmulH (ngP P) (sg1 a) (sg1 b)).map (vlZ 0)

@[simp] theorem rmulF_eq (P a b : List ℤ) : rmulF P a b = rmul P a b := by
  have h : rmulF P a b = Vh ((2 ^ 0 : ℕ) : ℤ) (rmulH (ngP P) (sg1 a) (sg1 b)) :=
    List.map_congr_left fun l _ => vlZ_eq 0 l
  rw [h, Vh_rmulH, Vh_sg1, Vh_sg1]

end Split
end Elim
end Saari.EqualMass
