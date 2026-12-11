import SaariVerification.TrueTripleTriangleForceSplit
import SaariVerification.PowerSeriesInverseSquareRecurrence

namespace SaariVerification

open scoped BigOperators

/-- Coefficient streams for the divided inner columns, the undivided
center displacement, and the six signed inverse cubes. -/
structure TrueTripleCoefficientTable (K : Type*) where
  x : Fin 3 → ℕ → K
  y : Fin 3 → ℕ → K
  p : ℕ → K
  q : ℕ → K
  innerCube : Fin 3 → ℕ → K
  outerCube : Fin 3 → ℕ → K

namespace TrueTripleCoefficientTable

variable {K : Type*} [Field K]

def edge (v : Fin 3 → ℕ → K) (i : Fin 3) (j : ℕ) : K :=
  triangleCircularDifferences (fun l => v l j) i

def separation (p : ℕ → K) (x : Fin 3 → ℕ → K) (i : Fin 3) (j : ℕ) : K :=
  4 * p j - if 2 ≤ j then x i (j - 2) else 0

def cubeNext (s b : ℕ → K) (n : ℕ) : K :=
  -(∑ i ∈ Finset.range (n + 1), (2 * ((n : K) + 1) + ((i : K) + 1)) * s (i + 1) * b (n - i)) /
    (2 * ((n : K) + 1) * s 0)

def innerLowerForce (x y : Fin 3 → ℕ → K) (b : Fin 3 → ℕ → K) (n : ℕ) (i : Fin 3) : K :=
  triangleForceFromOriented (fun e =>
    let X := edge x e
    let Y := edge y e
    let B := b e
    let S := powerSeriesConvolutionCoeff X Y
    (∑ l ∈ Finset.range n, X (l + 1) * B (n - l)) +
      X 0 * (-(3 / 2 : K) * B 0 * (∑ l ∈ Finset.range n, X (l + 1) * Y (n - l)) / S 0 -
        (∑ l ∈ Finset.range n, (2 * ((n : K) + 1) + ((l : K) + 1)) * S (l + 1) * B (n - l)) /
          (2 * ((n : K) + 1) * S 0))) i

def outerForce (T : TrueTripleCoefficientTable K) (c : Fin 3 → ℕ → K) (i : Fin 3) (j : ℕ) : K :=
  powerSeriesConvolutionCoeff (c i) (T.outerCube i) j

def outerMeanForce (T : TrueTripleCoefficientTable K) (c : Fin 3 → ℕ → K) (j : ℕ) : K :=
  (3 : K)⁻¹ * ∑ i, T.outerForce c i j

def lowerForce (T : TrueTripleCoefficientTable K) (w : ℕ → K) (x y : Fin 3 → ℕ → K) (n : ℕ) (i : Fin 3) : K :=
  let c := separation w x
  innerLowerForce x y T.innerCube n i +
    if 4 ≤ n + 1 then T.outerForce c i (n + 1 - 4) - T.outerMeanForce c (n + 1 - 4) else 0

def inertiaCoeff (T : TrueTripleCoefficientTable K) (j : ℕ) : K :=
  12 * powerSeriesConvolutionCoeff T.p T.q j +
    if 4 ≤ j then ∑ i, powerSeriesConvolutionCoeff (T.x i) (T.y i) (j - 4) else 0

/-- The coefficient equations that determine the table from the leading
data and the two resonant degrees. -/
structure SatisfiesRecurrence (T : TrueTripleCoefficientTable K) : Prop where
  innerPosition : ∀ n, n + 1 ≠ 2 → ∀ i,
    let j := ((n + 1 : ℕ) : K)
    let f := T.lowerForce T.p T.x T.y n i
    let g := T.lowerForce T.q T.y T.x n i
    (T.x i (n + 1) + T.y i (n + 1)) / 2 = (f + g) / (3 * (j - 2) * (j + 3)) ∧
    (T.x i (n + 1) - T.y i (n + 1)) / 2 = (f - g) / (3 * j * (j + 1))
  outerPosition : ∀ n : ℕ, n + 1 ≠ 3 →
    let j : ℕ := n + 1
    let d := (3 / 2 : K) * (j : K) * ((j : K) - 3)
    T.p j = (if 6 ≤ j then -T.outerMeanForce (separation T.p T.x) (j - 6) else 0) / d ∧
    T.q j = (if 6 ≤ j then -T.outerMeanForce (separation T.q T.y) (j - 6) else 0) / d
  innerInverse : ∀ n i, T.innerCube i (n + 1) =
    cubeNext (powerSeriesConvolutionCoeff (edge T.x i) (edge T.y i)) (T.innerCube i) n
  outerInverse : ∀ n i, T.outerCube i (n + 1) = cubeNext
    (powerSeriesConvolutionCoeff (separation T.p T.x i) (separation T.q T.y i)) (T.outerCube i) n

end TrueTripleCoefficientTable

end SaariVerification
