import SaariVerification.PolynomialCoefficientBound
import SaariVerification.RectangleSquaredVelocityAlgebra

namespace SaariVerification

open Polynomial

/-- A natural-valued submultiplicative bound on the absolute size of
coefficients. It is used to select an evaluation base for exact replay. -/
structure CoefficientMagnitude (R : Type*) [CommRing R] where
  size : R → ℕ
  zero : size 0 = 0
  one : size 1 ≤ 1
  add : ∀ x y, size (x + y) ≤ size x + size y
  neg : ∀ x, size (-x) = size x
  mul : ∀ x y, size (x * y) ≤ size x * size y

namespace CoefficientMagnitude

variable {R : Type*} [CommRing R]

theorem sub_le (M : CoefficientMagnitude R) (x y : R) : M.size (x - y) ≤ M.size x + M.size y := by
  rw [sub_eq_add_neg, ← M.neg y]
  exact M.add x (-y)

theorem pow_le (M : CoefficientMagnitude R) (x : R) (n : ℕ) : M.size (x ^ n) ≤ M.size x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using M.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (M.mul _ _).trans (Nat.mul_le_mul_right _ ih)

theorem natCast_le (M : CoefficientMagnitude R) (n : ℕ) : M.size (n : R) ≤ n := by
  induction n with
  | zero => simp [M.zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (M.add _ _).trans (Nat.add_le_add ih M.one)

theorem sum_le {α : Type*} (M : CoefficientMagnitude R) (s : Finset α) (v : α → R) :
    M.size (∑ i ∈ s, v i) ≤ ∑ i ∈ s, M.size (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (M.add _ _).trans (Nat.add_le_add_left ih _)

/-- The absolute coefficient sum in the integer parameter ring. -/
noncomputable def integerPolynomial : CoefficientMagnitude ℤ[X] where
  size := coefficientAbsSum
  zero := coefficientAbsSum_zero
  one := by
    rw [← C_1, ← monomial_zero_left, coefficientAbsSum_monomial]
    decide
  add := coefficientAbsSum_add_le
  neg := coefficientAbsSum_neg
  mul := coefficientAbsSum_mul_le

open NewtonianTrajectory.RectangleCertificate

/-- In a quadratic algebra, weight the linear term by an integer whose
square bounds the relation coefficient. -/
def squareExtension (M : CoefficientMagnitude R) (d : R) (weight : ℕ)
    (hd : M.size d ≤ weight ^ 2) : CoefficientMagnitude (SquareExtension R d) where
  size x := M.size x.constant + M.size x.linear * weight
  zero := by simp [M.zero]
  one := by simpa [M.zero] using M.one
  add x y := by
    simp only [SquareExtension.constant_add, SquareExtension.linear_add]
    calc
      _ ≤ (M.size x.constant + M.size y.constant) + (M.size x.linear + M.size y.linear) * weight :=
        Nat.add_le_add (M.add _ _) (Nat.mul_le_mul_right _ (M.add _ _))
      _ = _ := by ring
  neg x := by simp [M.neg]
  mul x y := by
    simp only [SquareExtension.constant_mul, SquareExtension.linear_mul]
    calc
      _ ≤ (M.size (x.constant * y.constant) + M.size (d * x.linear * y.linear)) +
          (M.size (x.constant * y.linear) + M.size (x.linear * y.constant)) * weight :=
        Nat.add_le_add (M.add _ _) (Nat.mul_le_mul_right _ (M.add _ _))
      _ ≤ (M.size x.constant * M.size y.constant + (weight ^ 2 * M.size x.linear) * M.size y.linear) +
          (M.size x.constant * M.size y.linear + M.size x.linear * M.size y.constant) * weight := by
        refine Nat.add_le_add (Nat.add_le_add (M.mul _ _) ?_)
          (Nat.mul_le_mul_right _ (Nat.add_le_add (M.mul _ _) (M.mul _ _)))
        exact (M.mul _ _).trans (Nat.mul_le_mul_right _ ((M.mul _ _).trans (Nat.mul_le_mul_right _ hd)))
      _ = _ := by ring

@[simp] theorem squareExtension_C_size (M : CoefficientMagnitude R) (d : R) (weight : ℕ)
    (hd : M.size d ≤ weight ^ 2) (a : R) : (M.squareExtension d weight hd).size (SquareExtension.C a) = M.size a := by
  change M.size a + M.size 0 * weight = M.size a
  rw [M.zero, zero_mul, add_zero]

theorem squareExtension_root_le (M : CoefficientMagnitude R) (d : R) (weight : ℕ)
    (hd : M.size d ≤ weight ^ 2) : (M.squareExtension d weight hd).size SquareExtension.root ≤ weight := by
  change M.size 0 + M.size 1 * weight ≤ weight
  rw [M.zero, zero_add]
  simpa using Nat.mul_le_mul_right weight M.one

end CoefficientMagnitude
end SaariVerification
