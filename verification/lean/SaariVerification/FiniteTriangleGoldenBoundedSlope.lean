import SaariVerification.BoundedSlopePolynomial
import SaariVerification.PowerDenominatorFraction
import SaariVerification.FiniteTriangleGoldenReplayGrid

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

open NewtonianTrajectory.RectangleCertificate
open TriangleCoefficient PhysicalJetGrid
noncomputable section

def radix : ℤ := 2^4096
abbrev P := BoundedSlopePolynomial.Model radix
abbrev A := SquareExtension P (5 : P)
def rational : ℚ →+* A := SquareExtension.C.comp (BoundedSlopePolynomial.rational radix)
def shape : A := ⟨BoundedSlopePolynomial.rational radix (1/2), BoundedSlopePolynomial.rational radix (1/2)⟩
def slope : A := SquareExtension.C (BoundedSlopePolynomial.X radix)
def denominator : A := goldenConicDenominator (rational (1/3)) shape slope
abbrev F := PowerDenominatorFraction.Fraction denominator
def c : A →+* F := PowerDenominatorFraction.C denominator
def ν : ℚ →+* F := c.comp rational

def lhs (i : Fin 4) (s t : Fin 7) := ReplayGrid.physical ν (c shape) (c slope)
  (PowerDenominatorFraction.inverse denominator) i s t

def rhs (i : Fin 4) (s t : Fin 7) := ReplayGrid.numerator ν (c shape) (c slope) i s t

theorem transfer (i : Fin 4) (s t : Fin 7) (cell : lhs i s t = rhs i s t) : ExactCell false i s t := by
  intro K _ _ a q ha p hg
  obtain ⟨hφ,_⟩ := triangleGoldenAngular_parameters a ha
  let x := triangleColumnFromDifferences (1 : K) a
  have hp : p = (x,x,![1,1-a,a-2]) := by
    change (triangleProportionalColumn (1-a), triangleProportionalColumn (1-a),
      triangleNormalizedReciprocals (1-a)) = _
    rw [triangle_golden_column a hφ]
    congr 2
    funext k
    fin_cases k
    · rfl
    · rfl
    · change -1-(1-a) = a-2
      ring
  let f : P →+* K := (Polynomial.eval₂RingHom (Rat.castHom K) q).comp BoundedSlopePolynomial.toPolynomial
  have fr (z : ℚ) : f (BoundedSlopePolynomial.rational radix z) = (Rat.castHom K) z := by
    change (BoundedSlopePolynomial.toPolynomial _).eval₂ (Rat.castHom K) q = _
    rw [BoundedSlopePolynomial.toPolynomial_rational, Polynomial.eval₂_C]
  have fx : f (BoundedSlopePolynomial.X radix) = q := by
    change (BoundedSlopePolynomial.toPolynomial _).eval₂ (Rat.castHom K) q = _
    rw [BoundedSlopePolynomial.toPolynomial_X, Polynomial.eval₂_X]
  have hz : (2*a-1)^2 = f 5 := by rw [map_ofNat]; linear_combination 4*hφ
  let g := SquareExtension.lift f (2*a-1) hz
  have gs : g shape = a := by
    change f (BoundedSlopePolynomial.rational radix (1/2)) + f (BoundedSlopePolynomial.rational radix (1/2))*(2*a-1) = _
    rw [fr, map_div₀, map_one, map_ofNat]
    ring
  have gq : g slope = q := (SquareExtension.lift_C _ _ _ _).trans fx
  have gt : g (rational (1/3)) = (1/3 : K) := by
    change g (SquareExtension.C _) = _
    rw [SquareExtension.lift_C, fr, map_div₀, map_one, map_ofNat]
  have gd : g denominator = goldenConicDenominator (1/3 : K) a q := by
    unfold denominator goldenConicDenominator
    simp only [map_mul, map_goldenConicSlopeFactors, gt, gs, gq]
  have gn : g denominator ≠ 0 := by
    rw [gd]
    have hg' := hg
    rw [hp] at hg'
    exact (goldenConic_parameters a q hφ hg').2.2.2.2
  let G := PowerDenominatorFraction.evaluate denominator g gn
  have gc (v : A) : G (c v) = g v := PowerDenominatorFraction.evaluate_C _ _ _ _
  have gi : G (PowerDenominatorFraction.inverse denominator) = (goldenConicDenominator (1/3 : K) a q)⁻¹ :=
    (PowerDenominatorFraction.evaluate_inverse denominator g gn).trans (congrArg Inv.inv gd)
  exact ReplayGrid.transfer ν (c shape) (c slope) _ i s t cell a q ha G
    ((gc _).trans gs) ((gc _).trans gq) gi hg
end
end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
