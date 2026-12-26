import Saari.EqualMassDimOne.TriangleRPAlg

/-!
# Equal-Mass, dimension one: products of large integers from small ones

Some proof checkers decline a product or a quotient of two very long numbers (Doppio: when the
product of the two lengths in 64-bit words exceeds `2^30`).  `mZ f w a b = a * b` (`mZ_eq`,
unconditionally) computes a product by halving the operands at `2^w`, `2^(w/2)`, … (`f` rounds,
three products per round, parts equal to zero skipped), so that only short numbers are multiplied.
`rmulS` is `RP.rmul` with these products.

`fc t x k = k x` makes the kernel evaluate `x` to a numeral `m` before `k` uses it.  The numeral is passed
on as `m + (t * 0 + 1)` or similar with a tag `t`: the kernel files its results under the lowest bits of
the numerals, which many packed integers share, and a distinct tag keeps the entries apart.
-/

namespace Saari.EqualMass
namespace Elim
namespace Split
open RP

/-- `k n`, with `n` evaluated first (tag `t`). -/
def fcN {α : Type} (t n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + (t * 0 + 1))

/-- `k x`, with `x` evaluated first (tag `t`). -/
def fc {α : Type} (t : ℕ) (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => fcN t n fun n => k (.ofNat n)
  | .negSucc n => fcN t n fun n => k (.negSucc n)

/-- `k l`, with the entries of `l` evaluated first (tags `t`, `t + 1`, …). -/
def fcl {α : Type} : ℕ → List ℤ → (List ℤ → α) → α
  | _, [], k => k []
  | t, x :: xs, k => fc t x fun x => fcl (t + 1) xs fun xs => k (x :: xs)

@[simp] lemma fcN_eq {α : Type} (t n : ℕ) (k : ℕ → α) : fcN t n k = k n := by
  cases n <;> simp [fcN]

@[simp] lemma fc_eq {α : Type} (t : ℕ) (x : ℤ) (k : ℤ → α) : fc t x k = k x := by
  cases x <;> simp [fc]

@[simp] lemma fcl_eq {α : Type} : ∀ (t : ℕ) (l : List ℤ) (k : List ℤ → α), fcl t l k = k l
  | _, [], _ => rfl
  | t, x :: xs, k => by rw [fcl, fc_eq, fcl_eq (t + 1) xs]

/-- `a * 2^w` by a shift. -/
def shZ (a : ℤ) (w : ℕ) : ℤ :=
  match a with
  | .ofNat m => ((m <<< w : ℕ) : ℤ)
  | .negSucc m => -(((m + 1) <<< w : ℕ) : ℤ)

lemma shZ_eq (a : ℤ) (w : ℕ) : shZ a w = a * ((2 ^ w : ℕ) : ℤ) := by
  cases a with
  | ofNat m => simp [shZ, Nat.shiftLeft_eq]
  | negSucc m => simp only [shZ, Nat.shiftLeft_eq, Int.negSucc_eq]; push_cast; ring

/-- The upper part of `a` at `2^w` (rounded to the nearest; no property of it is used). -/
def hi (w : ℕ) (a : ℤ) : ℤ :=
  match a with
  | .ofNat m => (((m + 1 <<< (w - 1)) >>> w : ℕ) : ℤ)
  | .negSucc m => -(((m + 1 + 1 <<< (w - 1)) >>> w : ℕ) : ℤ)

def isZ (a : ℤ) : Bool :=
  match a with
  | .ofNat m => Nat.beq m 0
  | .negSucc _ => false

lemma isZ_spec {a : ℤ} (h : isZ a = true) : a = 0 := by
  cases a with
  | ofNat m => simpa [isZ] using h
  | negSucc m => simp [isZ] at h

/-- The product by halving (`f` rounds, first at `2^w`; tag `t`). -/
def mZ : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, a, b => a * b
  | f + 1, w, t, a, b =>
    bif isZ a || isZ b then 0 else
    fc (32 * t + 16) (hi w a) fun a1 => fc (32 * t + 17) (hi w b) fun b1 =>
    bif isZ a1 then
      bif isZ b1 then mZ f (w / 2) (16 * t + 1) a b else
        fc (32 * t + 18) (b - shZ b1 w) fun b0 =>
        fc (32 * t + 19) (mZ f (w / 2) (16 * t + 1) a b0) fun z0 =>
        fc (32 * t + 20) (mZ f (w / 2) (16 * t + 2) a b1) fun z1 => z0 + shZ z1 w
    else fc (32 * t + 21) (a - shZ a1 w) fun a0 =>
      bif isZ b1 then
        fc (32 * t + 19) (mZ f (w / 2) (16 * t + 1) a0 b) fun z0 =>
        fc (32 * t + 20) (mZ f (w / 2) (16 * t + 2) a1 b) fun z1 => z0 + shZ z1 w
      else
        fc (32 * t + 18) (b - shZ b1 w) fun b0 =>
        fc (32 * t + 19) (mZ f (w / 2) (16 * t + 1) a0 b0) fun z0 =>
        fc (32 * t + 22) (mZ f (w / 2) (16 * t + 2) a1 b1) fun z2 =>
        fc (32 * t + 23) (a0 + a1) fun a' => fc (32 * t + 24) (b0 + b1) fun b' =>
        fc (32 * t + 25) (mZ f (w / 2) (16 * t + 3) a' b') fun y =>
        fc (32 * t + 26) (y - z0) fun y => fc (32 * t + 27) (y - z2) fun z1 =>
        fc (32 * t + 28) (z0 + shZ z1 w) fun z => z + shZ z2 (2 * w)

theorem mZ_eq : ∀ (f w t : ℕ) (a b : ℤ), mZ f w t a b = a * b
  | 0, _, _, _, _ => rfl
  | f + 1, w, t, a, b => by
    have hp : ((2 ^ (2 * w) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
      push_cast; rw [two_mul, pow_add]
    simp only [mZ, fc_eq, shZ_eq, mZ_eq f, hp]
    cases h : (isZ a || isZ b)
    · cases h1 : isZ (hi w a) <;> cases h2 : isZ (hi w b) <;>
        simp only [Bool.cond_true, Bool.cond_false] <;> ring
    · rcases (Bool.or_eq_true _ _).mp h with h | h <;> simp [isZ_spec h]

/-- `c * x` for `x` in a list. -/
def mRow (f w : ℕ) (c : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | t, x :: xs => mZ f w t c x :: mRow f w c (t + 1) xs

lemma mRow_eq (f w : ℕ) (c : ℤ) : ∀ (t : ℕ) (l : List ℤ), mRow f w c t l = lsmul c l
  | _, [] => rfl
  | t, x :: xs => by rw [mRow, mZ_eq, mRow_eq f w c (t + 1) xs]; rfl

/-- `RP.rmul` on evaluated entries, every single operation evaluated. -/
def rmulG (P : List ℤ) (f w : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | _, [], _ => []
  | t, c :: cs, b =>
    fcl (t + 16) (rmulG P f w (t + 128) cs b) fun r =>
    fcl (t + 32) (P.map fun p => -p * r.getD (P.length - 1) 0) fun u =>
    fcl (t + 48) (ladd (0 :: r.take (P.length - 1)) u) fun v =>
    fcl (t + 64) (mRow f w c t b) fun m => ladd m v

/-- `RP.rmul` with the products `mZ f w` (tags from `4096 t`). -/
def rmulS (P : List ℤ) (f w t : ℕ) (a b : List ℤ) : List ℤ :=
  fcl (4096 * t + 80) a fun a => fcl (4096 * t + 96) b fun b => rmulG P f w (4096 * t) a b

lemma rmulG_eq (P : List ℤ) (f w : ℕ) (b : List ℤ) : ∀ (t : ℕ) (a : List ℤ),
    rmulG P f w t a b = rmul P a b
  | _, [] => rfl
  | t, c :: cs => by
    simp only [rmulG, fcl_eq, rmulG_eq P f w b _ cs, mRow_eq, rmul, shiftRed]

@[simp] theorem rmulS_eq (P : List ℤ) (f w t : ℕ) (a b : List ℤ) :
    rmulS P f w t a b = rmul P a b := by
  rw [rmulS, fcl_eq, fcl_eq, rmulG_eq]

end Split
end Elim
end Saari.EqualMass
