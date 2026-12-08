import SaariVerification.RectangleSquaredVelocityAlgebra
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace SaariVerification

open Polynomial
open NewtonianTrajectory.RectangleCertificate

/-- A degree bound with constants in degree zero and subadditive
degree under multiplication. -/
structure CoefficientDegreeBounds (R : Type*) [CommRing R] where
  holds : ℕ → R → Prop
  mono : ∀ {m n x}, m ≤ n → holds m x → holds n x
  zero : holds 0 0
  one : holds 0 1
  add : ∀ {n x y}, holds n x → holds n y → holds n (x + y)
  neg : ∀ {n x}, holds n x → holds n (-x)
  mul : ∀ {m n x y}, holds m x → holds n y → holds (m + n) (x * y)

namespace CoefficientDegreeBounds

variable {R : Type*} [CommRing R]

theorem zero_le (B : CoefficientDegreeBounds R) (n : ℕ) : B.holds n 0 :=
  B.mono (Nat.zero_le n) B.zero

theorem sub (B : CoefficientDegreeBounds R) {n : ℕ} {x y : R} (hx : B.holds n x) (hy : B.holds n y) :
    B.holds n (x - y) := by
  rw [sub_eq_add_neg]
  exact B.add hx (B.neg hy)

theorem pow_zeroDegree (B : CoefficientDegreeBounds R) {x : R} (hx : B.holds 0 x) (n : ℕ) :
    B.holds 0 (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using B.one
  | succ n ih => simpa only [pow_succ, add_zero] using B.mul ih hx

theorem natCast_zeroDegree (B : CoefficientDegreeBounds R) (n : ℕ) : B.holds 0 (n : R) := by
  induction n with
  | zero => simpa using B.zero
  | succ n ih => simpa only [Nat.cast_succ] using B.add ih B.one

theorem sum (B : CoefficientDegreeBounds R) {ι : Type*} (s : Finset ι) (a : ι → R) (n : ℕ)
    (h : ∀ i ∈ s, B.holds n (a i)) : B.holds n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using B.zero_le n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact B.add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The variable is a squared velocity and carries weight two. -/
def squaredVariable : CoefficientDegreeBounds R[X] where
  holds n p := 2 * p.natDegree ≤ n
  mono h hx := hx.trans h
  zero := by simp
  one := by simp
  add := by
    intro n p q hp hq
    have he : 2 * max p.natDegree q.natDegree ≤ n := by omega
    exact (Nat.mul_le_mul_left 2 (natDegree_add_le p q)).trans he
  neg := by
    intro n p hp
    simpa only [natDegree_neg] using hp
  mul := by
    intro m n p q hp hq
    have he : 2 * (p.natDegree + q.natDegree) ≤ m + n := by omega
    exact (Nat.mul_le_mul_left 2 (natDegree_mul_le (p := p) (q := q))).trans he

private def squareHolds (B : CoefficientDegreeBounds R) {d : R} (n : ℕ) (x : SquareExtension R d) : Prop :=
  B.holds n x.constant ∧
    match n with
    | 0 => x.linear = 0
    | k + 1 => B.holds k x.linear

/-- Adjoining a root of a relation of degree at most two assigns
degree one to the generator. -/
def squareExtension (B : CoefficientDegreeBounds R) (d : R) (hd : B.holds 2 d) :
    CoefficientDegreeBounds (SquareExtension R d) where
  holds := squareHolds B
  mono := by
    intro m n x h hx
    refine ⟨B.mono h hx.1, ?_⟩
    obtain _ | n := n
    · have he : m = 0 := by omega
      subst m
      exact hx.2
    · obtain _ | m := m
      · have hZero : x.linear = 0 := hx.2
        simpa only [hZero] using B.zero_le n
      · exact B.mono (Nat.le_of_succ_le_succ h) hx.2
  zero := ⟨B.zero, rfl⟩
  one := ⟨B.one, rfl⟩
  add := by
    intro n x y hx hy
    refine ⟨B.add hx.1 hy.1, ?_⟩
    obtain _ | n := n
    · change x.linear + y.linear = 0
      rw [show x.linear = 0 from hx.2, show y.linear = 0 from hy.2, add_zero]
    · exact B.add hx.2 hy.2
  neg := by
    intro n x hx
    refine ⟨B.neg hx.1, ?_⟩
    obtain _ | n := n
    · change -x.linear = 0
      rw [show x.linear = 0 from hx.2, neg_zero]
    · exact B.neg hx.2
  mul := by
    intro m n x y hx hy
    obtain _ | m := m <;> obtain _ | n := n
    · have hx₀ : x.linear = 0 := hx.2
      have hy₀ : y.linear = 0 := hy.2
      refine ⟨?_, ?_⟩
      · simpa only [SquareExtension.constant_mul, hx₀, hy₀, mul_zero, add_zero] using B.mul hx.1 hy.1
      · simp only [SquareExtension.linear_mul, hx₀, hy₀, mul_zero, zero_mul, add_zero]
    · have hx₀ : x.linear = 0 := hx.2
      refine ⟨?_, ?_⟩
      · simpa only [SquareExtension.constant_mul, hx₀, mul_zero, zero_mul, add_zero, Nat.zero_add]
          using B.mul hx.1 hy.1
      · change B.holds (0 + n) (x.constant * y.linear + x.linear * y.constant)
        rw [hx₀, zero_mul, add_zero]
        exact B.mul hx.1 hy.2
    · have hy₀ : y.linear = 0 := hy.2
      refine ⟨?_, ?_⟩
      · simpa only [SquareExtension.constant_mul, hy₀, mul_zero, add_zero, Nat.add_zero] using B.mul hx.1 hy.1
      · simpa only [SquareExtension.linear_mul, hy₀, mul_zero, zero_add, Nat.add_zero] using B.mul hx.2 hy.1
    · have hConst₂ := B.mul (B.mul hd hx.2) hy.2
      have hLinear₁ := B.mul hx.1 hy.2
      have hLinear₂ := B.mul hx.2 hy.1
      refine ⟨?_, ?_⟩
      · apply B.add (B.mul hx.1 hy.1)
        exact B.mono (show 2 + m + n ≤ m + 1 + (n + 1) by omega) hConst₂
      · change B.holds (m + 1 + n) (x.constant * y.linear + x.linear * y.constant)
        exact B.add hLinear₁ (B.mono (show m + (n + 1) ≤ m + 1 + n by omega) hLinear₂)

theorem squareExtension_C (B : CoefficientDegreeBounds R) (d : R) (hd : B.holds 2 d)
    {n : ℕ} {x : R} (hx : B.holds n x) : (B.squareExtension d hd).holds n (SquareExtension.C x) := by
  refine ⟨hx, ?_⟩
  cases n
  · rfl
  · exact B.zero_le _

theorem squareExtension_root (B : CoefficientDegreeBounds R) (d : R) (hd : B.holds 2 d) :
    (B.squareExtension d hd).holds 1 SquareExtension.root := ⟨B.zero_le 1, B.one⟩

end CoefficientDegreeBounds
end SaariVerification
