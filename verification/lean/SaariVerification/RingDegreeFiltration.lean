import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

/-- An integer degree bound closed under the scalar operations of the jet recurrence. -/
structure RingDegreeFiltration (R : Type*) [CommRing R] where
  bounded : R → ℤ → Prop
  mono : ∀ {x a b}, a ≤ b → bounded x a → bounded x b
  zero : ∀ a, bounded 0 a
  one : bounded 1 0
  add : ∀ {x y a}, bounded x a → bounded y a → bounded (x + y) a
  neg : ∀ {x a}, bounded x a → bounded (-x) a
  mul : ∀ {x y a b}, bounded x a → bounded y b → bounded (x * y) (a + b)

namespace RingDegreeFiltration

variable {R : Type*} [CommRing R] (G : RingDegreeFiltration R)

theorem natCast (n : ℕ) : G.bounded (n : R) 0 := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using G.zero 0
  | succ n ih => rw [Nat.cast_succ]; exact G.add ih G.one

theorem sub {x y : R} {d : ℤ} (hx : G.bounded x d) (hy : G.bounded y d) :
    G.bounded (x - y) d := by
  rw [sub_eq_add_neg]
  exact G.add hx (G.neg hy)

theorem mul_le {x y : R} {a b c : ℤ} (hx : G.bounded x a) (hy : G.bounded y b) (h : a + b ≤ c) :
    G.bounded (x * y) c :=
  G.mono h (G.mul hx hy)

theorem pow {x : R} {a : ℤ} (hx : G.bounded x a) (n : ℕ) : G.bounded (x ^ n) ((n : ℤ) * a) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using G.one
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact G.mul ih hx

theorem sum {ι : Type*} (s : Finset ι) (f : ι → R) (d : ℤ)
    (h : ∀ i ∈ s, G.bounded (f i) d) : G.bounded (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.zero d
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact G.add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end RingDegreeFiltration

end SaariVerification
