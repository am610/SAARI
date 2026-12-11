import SaariVerification.RectangleZeroPGenericScaled
import SaariVerification.RectangleRecurrenceBounds
import SaariVerification.PolynomialPackBivariate
import SaariVerification.RectangleZeroPCriticalFactorRing
import SaariVerification.BivariateIntegerReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState RectangleCoefficientScalars
open ZeroPCriticalFactorRing

noncomputable section

/-- Absolute coefficient bound after encoding the two indeterminates. -/
def genericCoefficientMagnitude (step : ℕ) : CoefficientMagnitude RectangleVelocityRatioRing where
  size p := coefficientAbsSum (packBivariate step p)
  zero := by simp [coefficientAbsSum_zero]
  one := by simpa only [map_one] using CoefficientMagnitude.integerPolynomial.one
  add p q := by simpa only [map_add] using coefficientAbsSum_add_le (packBivariate step p) (packBivariate step q)
  neg p := by simp only [map_neg, coefficientAbsSum_neg]
  mul p q := by simpa only [map_mul] using coefficientAbsSum_mul_le (packBivariate step p) (packBivariate step q)

private abbrev M := CoefficientMagnitude.integerPolynomial

theorem genericCoefficientMagnitude_C (step : ℕ) (p : ℤ[X]) :
    (genericCoefficientMagnitude step).size (C p) ≤ coefficientAbsSum p := by
  change coefficientAbsSum ((C p).eval₂ (expand ℤ step).toRingHom (X : ℤ[X])) ≤ _
  rw [eval₂_C]
  exact coefficientAbsSum_expand_le step p

theorem genericCoefficientMagnitude_X (step : ℕ) :
    (genericCoefficientMagnitude step).size X = 1 := by
  change coefficientAbsSum ((X : ℤ[X][X]).eval₂ (expand ℤ step).toRingHom (X : ℤ[X])) = _
  rw [eval₂_X, coefficientAbsSum_X]

private theorem listSize (cs : List ℤ) :
    M.size (polynomialOfCoefficients cs) ≤ (cs.map Int.natAbs).sum :=
  coefficientAbsSum_polynomialOfCoefficients_le _

theorem genericCoefficientMagnitude_rows (step : ℕ) (rows : List (List ℤ)) :
    (genericCoefficientMagnitude step).size (bivariateOfCoefficientRows rows) ≤ coefficientRowsAbsBound rows := by
  let P := genericCoefficientMagnitude step
  change P.size (bivariateOfCoefficientRows rows) ≤ _
  induction rows with
  | nil => simp [bivariateOfCoefficientRows, polynomialOfCoefficients, coefficientRowsAbsBound, P.zero]
  | cons row rows ih =>
    change P.size (C (polynomialOfCoefficients row) + X * bivariateOfCoefficientRows rows) ≤
      (row.map Int.natAbs).sum + coefficientRowsAbsBound rows
    have hC := (genericCoefficientMagnitude_C step (polynomialOfCoefficients row)).trans (listSize row)
    have hX : P.size X = 1 := genericCoefficientMagnitude_X step
    exact (P.add _ _).trans (Nat.add_le_add hC ((P.mul _ _).trans (by rw [hX, one_mul]; exact ih)))

private theorem aSize : M.size (1 - X ^ 2) ≤ 2 := by
  have hX : M.size (X : ℤ[X]) = 1 := coefficientAbsSum_X
  exact (M.sub_le _ _).trans (Nat.add_le_add M.one (by simpa only [hX] using M.pow_le X 2))

private theorem bSize : M.size (2 * X) ≤ 2 := by
  have hX : M.size (X : ℤ[X]) = 1 := coefficientAbsSum_X
  exact (M.mul _ _).trans (by simpa only [hX, mul_one] using M.natCast_le 2)

private theorem dSize : M.size (1 + X ^ 2) ≤ 2 := by
  have hX : M.size (X : ℤ[X]) = 1 := coefficientAbsSum_X
  exact (M.add _ _).trans (Nat.add_le_add M.one (by simpa only [hX] using M.pow_le X 2))

private theorem scaledPotentialSize : M.size zeroPRatioScaledPotential ≤ 2 ^ 64 := by
  let h : ℤ[X] := 2 * (1 - X ^ 2)
  let k : ℤ[X] := 2 * (2 * X)
  let g : ℤ[X] := 2 * (1 + X ^ 2)
  have hh : M.size h ≤ 4 := (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) aSize)
  have hk : M.size k ≤ 4 := (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) bSize)
  have hg : M.size g ≤ 4 := (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) dSize)
  have hSum : M.size (k * g + h * g + h * k) ≤ 48 := by
    exact (M.add _ _).trans (Nat.add_le_add ((M.add _ _).trans (Nat.add_le_add
      ((M.mul _ _).trans (Nat.mul_le_mul hk hg)) ((M.mul _ _).trans (Nat.mul_le_mul hh hg))))
        ((M.mul _ _).trans (Nat.mul_le_mul hh hk)))
  have m {p q : ℤ[X]} {a b : ℕ} (hp : M.size p ≤ a) (hq : M.size q ≤ b) : M.size (p * q) ≤ a * b :=
    (M.mul _ _).trans (Nat.mul_le_mul hp hq)
  change M.size ((Nat.factorial 11 / 2 : ℕ) * h * k * g *
    ((Nat.factorial 11 : ℤ[X]) * (k * g + h * g + h * k))) ≤ _
  exact (m (m (m (m (M.natCast_le _) hh) hk) hg) (m (M.natCast_le _) hSum)).trans (by decide)

theorem genericDelta_size (step : ℕ) :
    (genericCoefficientMagnitude step).size zeroPGenericDenominator ≤ 2 ^ 20 := by
  let P := genericCoefficientMagnitude step
  have hX : P.size (X : ℤ[X][X]) = 1 := genericCoefficientMagnitude_X step
  have hX₂ : P.size ((X : ℤ[X][X]) ^ 2) ≤ 1 := by simpa only [hX] using P.pow_le X 2
  have h₁ : M.size zeroPRatioFirst ≤ 2 ^ 13 :=
    (listSize _).trans (by decide)
  have h₂ : M.size zeroPRatioMiddle ≤ 2 ^ 13 := by
    rw [middle_eq_coefficients]
    exact (listSize _).trans (by decide)
  have h₃ : M.size zeroPRatioLast ≤ 2 ^ 13 := by
    rw [last_eq_coefficients]
    exact (listSize _).trans (by decide)
  have hX₁ : M.size (X : ℤ[X]) = 1 := coefficientAbsSum_X
  have h16 : M.size (16 * X) ≤ 16 := (M.mul _ _).trans
    (by simpa only [hX₁, mul_one] using M.natCast_le 16)
  have hC (p : ℤ[X]) : P.size (C p) ≤ M.size p := genericCoefficientMagnitude_C step p
  have m {p q : ℤ[X][X]} {a b : ℕ} (hp : P.size p ≤ a) (hq : P.size q ≤ b) : P.size (p * q) ≤ a * b :=
    (P.mul _ _).trans (Nat.mul_le_mul hp hq)
  change P.size (C (16 * X) * (C zeroPRatioFirst * X ^ 2 + C zeroPRatioMiddle * X + C zeroPRatioLast)) ≤ _
  have hA := m ((hC _).trans h₁) hX₂
  have hB := m ((hC _).trans h₂) hX.le
  have hAB := (P.add _ _).trans (Nat.add_le_add hA hB)
  exact (m ((hC _).trans h16) ((P.add _ _).trans (Nat.add_le_add hAB ((hC _).trans h₃)))).trans (by decide)

private theorem genericB_size (step : ℕ) :
    (genericCoefficientMagnitude step).size zeroPGenericNumerator ≤ (2 ^ 39) ^ 2 := by
  obtain ⟨hD, _, _, _, _⟩ := integerClearedScalars_size
  have hPlus : M.size (X + 1) ≤ 2 := (M.add _ _).trans (Nat.add_le_add coefficientAbsSum_X.le M.one)
  have hDiagonal : M.size (X ^ 2 + 1) ≤ 2 := by simpa only [add_comm] using dSize
  have hH : M.size (polynomialOfCoefficients pZeroCriticalParameterCoefficients) ≤ 2 ^ 9 :=
    (listSize _).trans (by decide)
  have m {p q : ℤ[X]} {a b : ℕ} (hp : M.size p ≤ a) (hq : M.size q ≤ b) : M.size (p * q) ≤ a * b :=
    (M.mul _ _).trans (Nat.mul_le_mul hp hq)
  have pow {p : ℤ[X]} {a : ℕ} (hp : M.size p ≤ a) : M.size (p ^ 2) ≤ a ^ 2 :=
    (M.pow_le _ _).trans (Nat.pow_le_pow_left hp 2)
  exact (genericCoefficientMagnitude_C step _).trans
    ((m (m (m (pow hD) (pow hPlus)) hDiagonal) hH).trans (by decide))

private theorem genericQ_size (step : ℕ) :
    (genericCoefficientMagnitude step).size zeroPGenericScaledQSquare ≤ (2 ^ 43) ^ 2 := by
  let P := genericCoefficientMagnitude step
  have hX : P.size X = 1 := genericCoefficientMagnitude_X step
  have hX₂ : P.size ((X : ℤ[X][X]) ^ 2) ≤ 1 := by simpa only [hX] using P.pow_le X 2
  have hC (p : ℤ[X]) : P.size (C p) ≤ M.size p := genericCoefficientMagnitude_C step p
  have m {p q : ℤ[X][X]} {a b : ℕ} (hp : P.size p ≤ a) (hq : P.size q ≤ b) : P.size (p * q) ≤ a * b :=
    (P.mul _ _).trans (Nat.mul_le_mul hp hq)
  have pow {p : ℤ[X][X]} {a : ℕ} (hp : P.size p ≤ a) : P.size (p ^ 2) ≤ a ^ 2 :=
    (P.pow_le _ _).trans (Nat.pow_le_pow_left hp 2)
  have hV := m ((hC _).trans scaledPotentialSize) (genericDelta_size step)
  have hSum := (P.add _ _).trans (Nat.add_le_add (pow ((hC _).trans bSize))
    (m (pow ((hC _).trans aSize)) hX₂))
  change P.size (C zeroPRatioScaledPotential * zeroPGenericDenominator -
    (C (2 * X : ℤ[X]) ^ 2 + C (1 - X ^ 2 : ℤ[X]) ^ 2 * X ^ 2) * zeroPGenericNumerator) ≤ _
  exact ((P.sub_le _ _).trans (Nat.add_le_add hV (m hSum (genericB_size step)))).trans (by decide)

private def genericFirstMagnitude (step : ℕ) :=
  (genericCoefficientMagnitude step).squareExtension zeroPGenericNumerator (2 ^ 39) (genericB_size step)

private theorem genericSecondRelation (step : ℕ) :
    (genericFirstMagnitude step).size (SquareExtension.C zeroPGenericScaledQSquare) ≤ (2 ^ 43) ^ 2 := by
  rw [genericFirstMagnitude, CoefficientMagnitude.squareExtension_C_size]
  exact genericQ_size step

private def genericMagnitude (step : ℕ) : CoefficientMagnitude GenericZeroPRing :=
  (genericFirstMagnitude step).squareExtension (SquareExtension.C zeroPGenericScaledQSquare) (2 ^ 43)
    (genericSecondRelation step)

private theorem genericEmbed_size (step : ℕ) (p : RectangleVelocityRatioRing) :
    (genericMagnitude step).size (twoSquareEmbed zeroPGenericNumerator zeroPGenericScaledQSquare p) =
      (genericCoefficientMagnitude step).size p := by
  change (genericMagnitude step).size (SquareExtension.C (SquareExtension.C p)) = _
  simp only [genericMagnitude, genericFirstMagnitude, CoefficientMagnitude.squareExtension_C_size]

def genericScalarBounds : ScalarMagnitudeBounds := ⟨2 ^ 32, 2 ^ 32, 2 ^ 174, 2 ^ 92, 2 ^ 64⟩

def genericInertiaBound (n : ℕ) : ℕ :=
  inertiaMagnitudeBound genericScalarBounds.denominator
    (computeMagnitudeBounds genericScalarBounds 2 (3 * 2 ^ 43) n) n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem zeroPGenericScaledEvenRemainder_size (step n : ℕ) :
    (genericCoefficientMagnitude step).size (zeroPGenericScaledEvenRemainder n) ≤ genericInertiaBound n := by
  let E : RectangleVelocityRatioRing →+* GenericZeroPRing := twoSquareEmbed _ _
  let A : RectangleParameterRing →+* GenericZeroPRing := E.comp C
  let T := genericMagnitude step
  let a := A (1 - X ^ 2)
  let b := A (2 * X)
  let D := A denominator
  let B : GenericZeroPRing := SquareExtension.C SquareExtension.root
  let Q : GenericZeroPRing := SquareExtension.root
  let F := D ^ 2 * E zeroPGenericDenominator
  let c := scalarsWithForce (integerClearedScalars.map A) F
  have hA (p : ℤ[X]) : T.size (A p) ≤ M.size p :=
    (genericEmbed_size step (C p)).le.trans (genericCoefficientMagnitude_C step p)
  obtain ⟨hDen, hHalf, hInitial, hCube, hStep⟩ := integerClearedScalars_size
  have hD : T.size D ≤ 2 ^ 32 := (hA _).trans hDen
  have ha : T.size a ≤ 2 := (hA _).trans aSize
  have hb : T.size b ≤ 2 := (hA _).trans bSize
  have hB : T.size B ≤ 2 ^ 39 := by
    change (genericMagnitude step).size (SquareExtension.C SquareExtension.root) ≤ _
    rw [genericMagnitude, CoefficientMagnitude.squareExtension_C_size, genericFirstMagnitude]
    exact CoefficientMagnitude.squareExtension_root_le _ _ _ _
  have hQ : T.size Q ≤ 2 ^ 43 := CoefficientMagnitude.squareExtension_root_le _ _ _ _
  have hr : T.size (E X) = 1 := (genericEmbed_size step X).trans (genericCoefficientMagnitude_X step)
  have hF : T.size F ≤ 2 ^ 84 := by
    have h₁ : T.size (D ^ 2) ≤ (2 ^ 32) ^ 2 :=
      (T.pow_le _ _).trans (Nat.pow_le_pow_left hD 2)
    have h₂ : T.size (E zeroPGenericDenominator) ≤ 2 ^ 20 :=
      (genericEmbed_size step _).le.trans (genericDelta_size step)
    exact ((T.mul _ _).trans (Nat.mul_le_mul h₁ h₂)).trans (by decide)
  have hx (i : Fin 4) : T.size (rectangleX a i) ≤ 2 := by
    fin_cases i <;> simp [rectangleX, T.neg, ha]
  have hy (i : Fin 4) : T.size (rectangleY b i) ≤ 2 := by
    fin_cases i <;> simp [rectangleY, T.neg, hb]
  have hS (i : Fin 4) : T.size (rectangleSign (R := GenericZeroPRing) i) ≤ 1 := by
    fin_cases i <;> simp [rectangleSign, T.neg, T.one]
  have hp (j : Fin 2) (i : Fin 4) : T.size (rectangleInitialPosition a b j i) ≤ 2 := by
    fin_cases j <;> first | exact hx i | exact hy i
  have hv (j : Fin 2) (i : Fin 4) : T.size (rectangleInitialVelocity a b B (E X * B) 0 Q j i) ≤ 3 * 2 ^ 43 := by
    fin_cases j
    · change T.size (B * rectangleY b i + 0 * rectangleSign i) ≤ _
      rw [zero_mul, add_zero]
      exact ((T.mul _ _).trans (Nat.mul_le_mul hB (hy i))).trans (by decide)
    · change T.size ((E X * B) * rectangleX a i + Q * rectangleSign i) ≤ _
      have h₁ := (T.mul _ _).trans
        (Nat.mul_le_mul ((T.mul _ _).trans (Nat.mul_le_mul hr.le hB)) (hx i))
      have h₂ := (T.mul _ _).trans (Nat.mul_le_mul hQ (hS i))
      exact ((T.add _ _).trans (Nat.add_le_add h₁ h₂)).trans (by decide)
  have hInit (i j : Fin 4) : T.size (c.initialInverseCube i j) ≤ genericScalarBounds.initialCube := by
    have h : T.size (A (integerClearedScalars.initialInverseCube i j)) ≤ 2 ^ 90 :=
      (hA _).trans (hInitial i j)
    exact ((T.mul _ _).trans (Nat.mul_le_mul hF h)).trans (by decide)
  have hh : T.size c.half ≤ genericScalarBounds.half :=
    (hA integerClearedScalars.half).trans hHalf
  have hw (k : ℕ) (i j : Fin 4) : T.size (c.inverseCubeStep k i j) ≤ genericScalarBounds.cubeStep :=
    (hA (integerClearedScalars.inverseCubeStep k i j)).trans (hCube k i j)
  have hs (k : ℕ) : T.size (c.positionStep k) ≤ genericScalarBounds.positionStep :=
    (hA (integerClearedScalars.positionStep k)).trans (hStep k)
  have hRec := clearedInertiaCoefficient_magnitude_le T genericScalarBounds D
    (rectangleInitialPosition a b) (rectangleInitialVelocity a b B (E X * B) 0 Q)
    c 2 (3 * 2 ^ 43) hD hp hv hInit hh hw hs n
  have hRecurrence : zeroPGenericScaledRemainder n =
      (computeCleared D (rectangleInitialPosition a b) (rectangleInitialVelocity a b B (E X * B) 0 Q)
        c n).clearedInertiaCoefficient D n := by
    dsimp only [zeroPGenericScaledRemainder, D, a, b, A, E, B, Q, c, F]
    rw [computeClearedTable_toState]
  have hFull : T.size (zeroPGenericScaledRemainder n) ≤ genericInertiaBound n := by
    rw [hRecurrence]
    exact hRec
  let w := zeroPGenericScaledRemainder n
  have h₁ : (genericCoefficientMagnitude step).size w.constant.constant ≤ (genericFirstMagnitude step).size w.constant :=
    Nat.le_add_right _ _
  have h₂ : (genericFirstMagnitude step).size w.constant ≤ T.size w := Nat.le_add_right _ _
  exact h₁.trans (h₂.trans hFull)

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
