import SaariVerification.TrueTripleCoefficientStep

namespace SaariVerification.TrueTripleCoefficientTable

open scoped BigOperators

variable {R : Type*} [CommRing R]

private def edgeLowerWithSquares (C : Scalars R) (v : R) (X Y b s : ℕ → R) (n : ℕ) : R :=
  (∑ l ∈ Finset.range n, X (l + 1) * b (n - l)) +
    X 0 * (-(3 * C.half) * b 0 * (∑ l ∈ Finset.range n, X (l + 1) * Y (n - l)) * v -
      (∑ l ∈ Finset.range n, (2 * ((n : R) + 1) + ((l : R) + 1)) * s (l + 1) * b (n - l)) * C.cube n * v)

/-- Evaluate an inner force using stored coefficients of the squared
edge length. -/
def positionInnerEdgeWithSquares (C : Scalars R) (T : TrueTripleCoefficientTable R)
    (x y : Fin 3 → ℕ → R) (s : ℕ → R) (n : ℕ) (e : Fin 3) : R :=
  edgeLowerWithSquares C (C.innerSquareInv e) (edgeWith x e) (edgeWith y e) (T.innerCube e) s n

theorem positionInnerEdgeWith_eq_of_squares (C : Scalars R) (T : TrueTripleCoefficientTable R)
    (x y : Fin 3 → ℕ → R) (s : ℕ → R) (n : ℕ) (e : Fin 3)
    (h : ∀ j ≤ n, powerSeriesConvolutionCoeff (edgeWith x e) (edgeWith y e) j = s j) :
    positionInnerEdgeWith C T x y n e = positionInnerEdgeWithSquares C T x y s n e := by
  have hs : (∑ l ∈ Finset.range n, (2 * ((n : R) + 1) + ((l : R) + 1)) *
      powerSeriesConvolutionCoeff (edgeWith x e) (edgeWith y e) (l + 1) * T.innerCube e (n - l)) =
      ∑ l ∈ Finset.range n, (2 * ((n : R) + 1) + ((l : R) + 1)) * s (l + 1) * T.innerCube e (n - l) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [h (l + 1) (Finset.mem_range.mp hl)]
  change edgeLowerWithSquares C (C.innerSquareInv e) (edgeWith x e) (edgeWith y e) (T.innerCube e)
    (powerSeriesConvolutionCoeff (edgeWith x e) (edgeWith y e)) n =
      edgeLowerWithSquares C (C.innerSquareInv e) (edgeWith x e) (edgeWith y e) (T.innerCube e) s n
  simp only [edgeLowerWithSquares, hs]

theorem positionEdgeSquare_comm (x y : ℕ → R) (j : ℕ) :
    powerSeriesConvolutionCoeff x y j = powerSeriesConvolutionCoeff y x j := by
  unfold powerSeriesConvolutionCoeff
  rw [← Finset.sum_range_reflect (fun i => y i * x (j - i)) (j + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have h : j + 1 - 1 - i = j - i := by omega
  have hi' := Finset.mem_range.mp hi
  rw [h, show j - (j - i) = i by omega, mul_comm]

end SaariVerification.TrueTripleCoefficientTable
