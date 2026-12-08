import SaariVerification.FiniteTriangleJetCalculator

namespace SaariVerification.TriangleJetCoefficients

open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- Reciprocal cubes in the force law and squared lengths in the reciprocal recurrence. -/
structure Products (R : Type*) where
  innerCube : Fin 3 → ℕ → R
  outerCube : Fin 3 → ℕ → R
  innerSquare : Fin 3 → ℕ → R
  outerSquare : Fin 3 → ℕ → R

def productsOf (P : TriangleJetCoefficients R) : Products R where
  innerCube i := powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff (P.r i) (P.r i)) (P.r i)
  outerCube i := powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff (P.e i) (P.e i)) (P.e i)
  innerSquare i := powerSeriesConvolutionCoeff
    (fun j => triangleCircularDifferences (fun l => P.x l j) i)
    (fun j => triangleCircularDifferences (fun l => P.y l j) i)
  outerSquare i := powerSeriesConvolutionCoeff (fun j => 4 * P.wPlus j - P.x i j)
    (fun j => 4 * P.wMinus j - if 2 ≤ j then P.y i (j-2) else 0)

/-- Read the supplied prefix of a convolution, falling back to its defining
formula at higher degrees. -/
def productPrefix (n : ℕ) (stored actual : Fin 3 → ℕ → R) : Fin 3 → ℕ → R :=
  fun i j => if j ≤ n then stored i j else actual i j

theorem productPrefix_eq (n : ℕ) (stored actual : Fin 3 → ℕ → R)
    (h : ∀ i j, j ≤ n → stored i j = actual i j) : productPrefix n stored actual = actual := by
  funext i j
  by_cases hj : j ≤ n <;> simp [productPrefix,hj,h]

private def innerFrom (A : Products R) (v : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) : R :=
  ∑ l ∈ Finset.range (j+1), triangleWeightedForce (fun e => A.innerCube e (j-l)) (fun b => v b l) i

private def outerFrom (A : Products R) (v : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) : R :=
  powerSeriesConvolutionCoeff (v i) (A.outerCube i) j

private def reciprocalFrom (half : R) (square r : ℕ → R) (m : ℕ) : R :=
  -half * r 0 * (square 0 * (∑ i ∈ Finset.range m, r (i+1) * r (m-i)) + square (m+1) * r 0 ^ 2 +
    ∑ i ∈ Finset.range m, square (i+1) * powerSeriesConvolutionCoeff r r (m-i))

/-- Evaluate one Newtonian step from independently checkable finite convolutions. -/
def localFromProducts (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (A : Products R) (m : ℕ) : LocalTerms R :=
  let d := m+1
  let plus (i : Fin 3) (j : ℕ) := 4 * P.wPlus j - P.x i j
  let minus (i : Fin 3) (j : ℕ) := 4 * P.wMinus j - if 2 ≤ j then P.y i (j-2) else 0
  let avg (v : Fin 3 → ℕ → R) (j : ℕ) := (∑ i, outerFrom A v j i) * C.third
  let centered (v : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) := outerFrom A v j i - avg v j
  let out (v : Fin 3 → ℕ → R) (v₂ : R) :=
    if d=2 then v₂ else if 4 ≤ d then -(avg v (d-4)) * C.plus d else 0
  { x := fun i => if d=2 then S.x₂ i else
      (innerFrom A P.x m i + (if 4 ≤ d then centered plus (d-4) i else 0)) * C.plus d
    y := fun i => (innerFrom A P.y m i + (if 2 ≤ d then centered minus (d-2) i else 0)) * C.minus d
    wPlus := out plus S.wPlus₂
    wMinus := out minus S.wMinus₂
    r i := reciprocalFrom C.half (A.innerSquare i) (P.r i) m
    e i := reciprocalFrom C.half (A.outerSquare i) (P.e i) m }

theorem localTerms_of_products (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (A : Products R) (m : ℕ) (h : productsOf P = A) :
    localTerms C S P m = localFromProducts C S P A m := by
  subst A
  rfl

end SaariVerification.TriangleJetCoefficients
