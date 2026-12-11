import SaariVerification.RingDegreeFiltration
import SaariVerification.TriangleForceCoefficientConvolution
import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTransverseTriangleJetEquations
import SaariVerification.FiniteTransverseTriangleNewtonianPotential
import SaariVerification.PowerSeriesReciprocalPolynomialRecurrence

namespace SaariVerification

open scoped BigOperators PowerSeries LaurentSeries

/-- Leading positions, signed reciprocals, and the resonant degree-two
coefficients for the normalized triangular recurrence. -/
structure TriangleJetSeed (K : Type*) where
  x₀ : Fin 3 → K
  y₀ : Fin 3 → K
  wPlus₀ : K
  wMinus₀ : K
  r₀ : Fin 3 → K
  e₀ : Fin 3 → K
  x₂ : Fin 3 → K
  wPlus₂ : K
  wMinus₂ : K

def TriangleJetSeed.map {R S : Type*} (f : R → S) (P : TriangleJetSeed R) : TriangleJetSeed S where
  x₀ := f ∘ P.x₀
  y₀ := f ∘ P.y₀
  wPlus₀ := f P.wPlus₀
  wMinus₀ := f P.wMinus₀
  r₀ := f ∘ P.r₀
  e₀ := f ∘ P.e₀
  x₂ := f ∘ P.x₂
  wPlus₂ := f P.wPlus₂
  wMinus₂ := f P.wMinus₂

/-- The scalar fractions used by the jet recurrence and its initialization. Supplying
them as coefficients lets the same calculation run in polynomial and residue rings. -/
structure TriangleJetScalars (R : Type*) where
  half : R
  third : R
  quarter : R
  threeEighths : R
  plus : ℕ → R
  minus : ℕ → R

namespace TriangleJetScalars

def map {R S : Type*} (f : R → S) (C : TriangleJetScalars R) : TriangleJetScalars S where
  half := f C.half
  third := f C.third
  quarter := f C.quarter
  threeEighths := f C.threeEighths
  plus := f ∘ C.plus
  minus := f ∘ C.minus

def ofField (K : Type*) [Field K] : TriangleJetScalars K where
  half := 1 / 2
  third := 1 / 3
  quarter := 1 / 4
  threeEighths := 3 / 8
  plus d := 4 / ((d : K) * ((d : K) - 2))
  minus d := 4 / (((d : K) + 2) * (d : K))

end TriangleJetScalars

/-- Coefficient functions for the centered triangle positions and its
inner and exterior signed reciprocal lengths. -/
@[ext] structure TriangleJetCoefficients (K : Type*) where
  x : Fin 3 → ℕ → K
  y : Fin 3 → ℕ → K
  wPlus : ℕ → K
  wMinus : ℕ → K
  r : Fin 3 → ℕ → K
  e : Fin 3 → ℕ → K

namespace TriangleJetCoefficients

private def atZero {K : Type*} [Zero K] (a : K) (j : ℕ) : K := if j = 0 then a else 0

private def setDegree {K : Type*} (f : ℕ → K) (d : ℕ) (a : K) (j : ℕ) : K :=
  if j = d then a else f j

/-- Initialize all six coefficient functions from their constant terms. -/
def ofSeed {K : Type*} [Zero K] (S : TriangleJetSeed K) : TriangleJetCoefficients K where
  x i := atZero (S.x₀ i)
  y i := atZero (S.y₀ i)
  wPlus := atZero S.wPlus₀
  wMinus := atZero S.wMinus₀
  r i := atZero (S.r₀ i)
  e i := atZero (S.e₀ i)

private def cubeCoeff {K : Type*} [Semiring K] (s : ℕ → K) : ℕ → K :=
  powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff s s) s

private def innerForce {K : Type*} [CommRing K] (P : TriangleJetCoefficients K)
    (v : Fin 3 → ℕ → K) (j : ℕ) (i : Fin 3) : K :=
  ∑ l ∈ Finset.range (j + 1), triangleWeightedForce (fun e => cubeCoeff (P.r e) (j - l))
    (fun b => v b l) i

private def exteriorPlus {K : Type*} [Ring K] (P : TriangleJetCoefficients K) (i : Fin 3) (j : ℕ) : K :=
  4 * P.wPlus j - P.x i j

private def exteriorMinus {K : Type*} [Ring K] (P : TriangleJetCoefficients K) (i : Fin 3) (j : ℕ) : K :=
  4 * P.wMinus j - if 2 ≤ j then P.y i (j - 2) else 0

private def exteriorForce {K : Type*} [Semiring K] (P : TriangleJetCoefficients K)
    (c : Fin 3 → ℕ → K) (j : ℕ) (i : Fin 3) : K :=
  powerSeriesConvolutionCoeff (c i) (cubeCoeff (P.e i)) j

private def exteriorMeanForce {K : Type*} [Field K] (P : TriangleJetCoefficients K)
    (c : Fin 3 → ℕ → K) (j : ℕ) : K := (∑ i, exteriorForce P c j i) / 3

private def centeredExteriorForce {K : Type*} [Field K] (P : TriangleJetCoefficients K)
    (c : Fin 3 → ℕ → K) (j : ℕ) (i : Fin 3) : K :=
  exteriorForce P c j i - exteriorMeanForce P c j

private def innerSquare {K : Type*} [CommRing K] (P : TriangleJetCoefficients K) (i : Fin 3) : ℕ → K :=
  powerSeriesConvolutionCoeff (fun j => triangleCircularDifferences (fun l => P.x l j) i)
    (fun j => triangleCircularDifferences (fun l => P.y l j) i)

private def exteriorSquare {K : Type*} [CommRing K] (P : TriangleJetCoefficients K) (i : Fin 3) : ℕ → K :=
  powerSeriesConvolutionCoeff (exteriorPlus P i) (exteriorMinus P i)

private def reciprocalNext {K : Type*} [Field K] (square r : ℕ → K) (m : ℕ) : K :=
  -(1 / 2 : K) * r 0 *
    (square 0 * (∑ i ∈ Finset.range m, r (i + 1) * r (m - i)) + square (m + 1) * r 0 ^ 2 +
      ∑ i ∈ Finset.range m, square (i + 1) * powerSeriesConvolutionCoeff r r (m - i))

private def nextPlus {K : Type*} [Field K] (S : TriangleJetSeed K) (P : TriangleJetCoefficients K)
    (m : ℕ) (i : Fin 3) : K :=
  let d := m + 1
  let k := (d : K)
  if d = 2 then S.x₂ i else
    4 * (innerForce P P.x m i + (if 4 ≤ d then centeredExteriorForce P (exteriorPlus P) (d - 4) i else 0)) /
      (k * (k - 2))

private def nextMinus {K : Type*} [Field K] (P : TriangleJetCoefficients K) (m : ℕ) (i : Fin 3) : K :=
  let d := m + 1
  let k := (d : K)
  4 * (innerForce P P.y m i + (if 2 ≤ d then centeredExteriorForce P (exteriorMinus P) (d - 2) i else 0)) /
    ((k + 2) * k)

private def nextOuter {K : Type*} [Field K] (P : TriangleJetCoefficients K)
    (c : Fin 3 → ℕ → K) (v₂ : K) (m : ℕ) : K :=
  let d := m + 1
  let k := (d : K)
  if d = 2 then v₂ else
    if 4 ≤ d then -(4 * exteriorMeanForce P c (d - 4)) / (k * (k - 2)) else 0

private def stepPositions {K : Type*} [Field K] (S : TriangleJetSeed K) (P : TriangleJetCoefficients K) (m : ℕ) :
    TriangleJetCoefficients K :=
  let d := m + 1
  { P with
    x := fun i => setDegree (P.x i) d (nextPlus S P m i)
    y := fun i => setDegree (P.y i) d (nextMinus P m i)
    wPlus := setDegree P.wPlus d (nextOuter P (exteriorPlus P) S.wPlus₂ m)
    wMinus := setDegree P.wMinus d (nextOuter P (exteriorMinus P) S.wMinus₂ m) }

/-- Set the coefficients of degree `m+1`, using the previously computed
coefficients and the prescribed resonant degree-two coefficients. -/
def step {K : Type*} [Field K] (S : TriangleJetSeed K) (P : TriangleJetCoefficients K) (m : ℕ) :
    TriangleJetCoefficients K :=
  let Q := stepPositions S P m
  { Q with
    r := fun i => setDegree (P.r i) (m + 1) (reciprocalNext (innerSquare Q i) (P.r i) m)
    e := fun i => setDegree (P.e i) (m + 1) (reciprocalNext (exteriorSquare Q i) (P.e i) m) }

/-- Compute the triangular jets through the requested degree. -/
def calculate {K : Type*} [Field K] (S : TriangleJetSeed K) : ℕ → TriangleJetCoefficients K
  | 0 => ofSeed S
  | m + 1 => step S (calculate S m) m

private def reciprocalNextWith {R : Type*} [CommRing R] (half : R)
    (square r : ℕ → R) (m : ℕ) : R :=
  -half * r 0 *
    (square 0 * (∑ i ∈ Finset.range m, r (i + 1) * r (m - i)) + square (m + 1) * r 0 ^ 2 +
      ∑ i ∈ Finset.range m, square (i + 1) * powerSeriesConvolutionCoeff r r (m - i))

private def exteriorMeanForceWith {R : Type*} [CommRing R] (third : R)
    (P : TriangleJetCoefficients R) (c : Fin 3 → ℕ → R) (j : ℕ) : R :=
  (∑ i, exteriorForce P c j i) * third

private def centeredExteriorForceWith {R : Type*} [CommRing R] (third : R)
    (P : TriangleJetCoefficients R) (c : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) : R :=
  exteriorForce P c j i - exteriorMeanForceWith third P c j

private def nextPlusWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3) : R :=
  let d := m + 1
  if d = 2 then S.x₂ i else
    (innerForce P P.x m i +
      (if 4 ≤ d then centeredExteriorForceWith C.third P (exteriorPlus P) (d - 4) i else 0)) * C.plus d

private def nextMinusWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (P : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3) : R :=
  let d := m + 1
  (innerForce P P.y m i +
    (if 2 ≤ d then centeredExteriorForceWith C.third P (exteriorMinus P) (d - 2) i else 0)) * C.minus d

private def nextOuterWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (P : TriangleJetCoefficients R) (c : Fin 3 → ℕ → R) (v₂ : R) (m : ℕ) : R :=
  let d := m + 1
  if d = 2 then v₂ else
    if 4 ≤ d then -exteriorMeanForceWith C.third P c (d - 4) * C.plus d else 0

private def stepPositionsWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) (m : ℕ) : TriangleJetCoefficients R :=
  let d := m + 1
  { P with
    x := fun i => setDegree (P.x i) d (nextPlusWith C S P m i)
    y := fun i => setDegree (P.y i) d (nextMinusWith C P m i)
    wPlus := setDegree P.wPlus d (nextOuterWith C P (exteriorPlus P) S.wPlus₂ m)
    wMinus := setDegree P.wMinus d (nextOuterWith C P (exteriorMinus P) S.wMinus₂ m) }

/-- One degree of the recurrence with all scalar fractions supplied in the coefficient ring. -/
def stepWith {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (m : ℕ) : TriangleJetCoefficients R :=
  let Q := stepPositionsWith C S P m
  { Q with
    r := fun i => setDegree (P.r i) (m + 1) (reciprocalNextWith C.half (innerSquare Q i) (P.r i) m)
    e := fun i => setDegree (P.e i) (m + 1) (reciprocalNextWith C.half (exteriorSquare Q i) (P.e i) m) }

/-- Compute the normalized triangular jets using only ring operations. -/
def calculateWith {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R) :
    ℕ → TriangleJetCoefficients R
  | 0 => ofSeed S
  | m + 1 => stepWith C S (calculateWith C S m) m

/-- The linear position coefficients come from the constant inner forces. -/
def firstPositionWith {R : Type*} [CommRing R] (r v : Fin 3 → R) (factor : R) (i : Fin 3) : R :=
  triangleWeightedForce (fun e => r e ^ 3) v i * factor

theorem calculateWith_firstPlus {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) :
    (calculateWith C S 1).x i 1 = firstPositionWith S.r₀ S.x₀ (C.plus 1) i := by
  simp [calculateWith, stepWith, stepPositionsWith, nextPlusWith, setDegree, innerForce, cubeCoeff,
    powerSeriesConvolutionCoeff, ofSeed, atZero, firstPositionWith, pow_succ]

theorem calculateWith_firstMinus {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) :
    (calculateWith C S 1).y i 1 = firstPositionWith S.r₀ S.y₀ (C.minus 1) i := by
  simp [calculateWith, stepWith, stepPositionsWith, nextMinusWith, setDegree, innerForce, cubeCoeff,
    powerSeriesConvolutionCoeff, ofSeed, atZero, firstPositionWith, pow_succ]

/-- The first inner reciprocal row depends on the two linear position rows. -/
def firstInnerReciprocalWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) : R :=
  let x₁ := firstPositionWith S.r₀ S.x₀ (C.plus 1)
  let y₁ := firstPositionWith S.r₀ S.y₀ (C.minus 1)
  Neg.neg C.half * S.r₀ i ^ 3 *
    (triangleCircularDifferences x₁ i * triangleCircularDifferences S.y₀ i +
      triangleCircularDifferences S.x₀ i * triangleCircularDifferences y₁ i)

theorem calculateWith_firstInnerReciprocal {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) :
    (calculateWith C S 1).r i 1 = firstInnerReciprocalWith C S i := by
  fin_cases i <;>
    simp [calculateWith, stepWith, stepPositionsWith, nextPlusWith, nextMinusWith, setDegree,
      reciprocalNextWith, innerSquare, innerForce, cubeCoeff, powerSeriesConvolutionCoeff, ofSeed, atZero,
      firstInnerReciprocalWith, firstPositionWith, triangleCircularDifferences, Finset.sum_range_succ, pow_succ] <;>
    ring

/-- The first exterior reciprocal row uses the linear plus position. -/
def firstExteriorReciprocalWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) : R :=
  C.half * (4 * S.wMinus₀) * firstPositionWith S.r₀ S.x₀ (C.plus 1) i * S.e₀ i ^ 3

theorem calculateWith_firstExteriorReciprocal {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) :
    (calculateWith C S 1).e i 1 = firstExteriorReciprocalWith C S i := by
  simp [calculateWith, stepWith, stepPositionsWith, nextPlusWith, nextOuterWith, setDegree,
    reciprocalNextWith, exteriorSquare, exteriorPlus, exteriorMinus, innerForce, cubeCoeff,
    powerSeriesConvolutionCoeff, ofSeed, atZero, firstExteriorReciprocalWith, firstPositionWith,
    Finset.sum_range_succ, pow_succ]
  ring

/-- The quadratic minus position adds the constant centered exterior force
to the linear inner force. -/
def secondMinusPositionWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) : R :=
  let y₁ := firstPositionWith S.r₀ S.y₀ (C.minus 1)
  let r₁ := firstInnerReciprocalWith C S
  let ex (j : Fin 3) := (4 * S.wMinus₀) * S.e₀ j ^ 3
  (triangleWeightedForce (fun j => 3 * S.r₀ j ^ 2 * r₁ j) S.y₀ i +
    triangleWeightedForce (fun j => S.r₀ j ^ 3) y₁ i +
    (ex i - (∑ j, ex j) * C.third)) * C.minus 2

theorem calculateWith_secondMinus {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (i : Fin 3) :
    (calculateWith C S 2).y i 2 = secondMinusPositionWith C S i := by
  let P := calculateWith C S 1
  have cubeZero (f : ℕ → R) : cubeCoeff f 0 = f 0 ^ 3 := by
    simp [cubeCoeff, powerSeriesConvolutionCoeff, pow_succ]
  have cubeOne (f : ℕ → R) : cubeCoeff f 1 = 3 * f 0 ^ 2 * f 1 := by
    simp [cubeCoeff, powerSeriesConvolutionCoeff, Finset.sum_range_succ]
    ring
  have rZero (j : Fin 3) : P.r j 0 = S.r₀ j := rfl
  have rOne (j : Fin 3) : P.r j 1 = firstInnerReciprocalWith C S j := calculateWith_firstInnerReciprocal C S j
  have yZero (j : Fin 3) : P.y j 0 = S.y₀ j := rfl
  have yOne (j : Fin 3) : P.y j 1 = firstPositionWith S.r₀ S.y₀ (C.minus 1) j := calculateWith_firstMinus C S j
  have eZero (j : Fin 3) : P.e j 0 = S.e₀ j := rfl
  have wZero : P.wMinus 0 = S.wMinus₀ := rfl
  change (stepWith C S P 1).y i 2 = _
  simp only [stepWith, stepPositionsWith, setDegree, if_pos rfl, if_true, nextMinusWith, Nat.reduceAdd,
    if_pos (le_refl 2), Nat.reduceSub, centeredExteriorForceWith, exteriorMeanForceWith, exteriorForce,
    exteriorMinus, powerSeriesConvolutionCoeff, Finset.range_one, Finset.sum_singleton, tsub_zero,
    if_neg (by decide : ¬ 2 ≤ (0 : ℕ)), sub_zero, cubeZero, innerForce, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, cubeOne, rZero, rOne, yZero, yOne, eZero, wZero,
    secondMinusPositionWith]

theorem stepWith_eq_of_scalar_values {R : Type*} [CommRing R] (C B : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) (m : ℕ)
    (h₂ : C.half = B.half) (h₃ : C.third = B.third)
    (hp : C.plus (m + 1) = B.plus (m + 1)) (hm : C.minus (m + 1) = B.minus (m + 1)) :
    stepWith C S P m = stepWith B S P m := by
  have h : stepPositionsWith C S P m = stepPositionsWith B S P m := by
    simp only [stepPositionsWith, nextPlusWith, nextMinusWith, nextOuterWith, h₃, hp, hm]
  simp only [stepWith, h, h₂]

theorem calculateWith_eq_of_scalar_values {R : Type*} [CommRing R] (C B : TriangleJetScalars R)
    (S : TriangleJetSeed R) (m : ℕ)
    (h₂ : C.half = B.half) (h₃ : C.third = B.third)
    (hp : ∀ d, 0 < d → d ≤ m → C.plus d = B.plus d)
    (hm : ∀ d, 0 < d → d ≤ m → C.minus d = B.minus d) :
    calculateWith C S m = calculateWith B S m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := ih (fun d hd hl => hp d hd (hl.trans (Nat.le_succ _)))
      (fun d hd hl => hm d hd (hl.trans (Nat.le_succ _)))
    rw [calculateWith, calculateWith, h, stepWith_eq_of_scalar_values C B _ _ _ h₂ h₃
      (hp _ (Nat.succ_pos _) le_rfl) (hm _ (Nat.succ_pos _) le_rfl)]

theorem stepWith_ofField {K : Type*} [Field K] (S : TriangleJetSeed K)
    (P : TriangleJetCoefficients K) (m : ℕ) :
    stepWith (TriangleJetScalars.ofField K) S P m = step S P m := by
  let C := TriangleJetScalars.ofField K
  have hMean (c : Fin 3 → ℕ → K) (j : ℕ) :
      exteriorMeanForceWith (1 / 3) P c j = exteriorMeanForce P c j := by
    simp [exteriorMeanForceWith, exteriorMeanForce, div_eq_mul_inv]
  have hCenter (c : Fin 3 → ℕ → K) (j : ℕ) (i : Fin 3) :
      centeredExteriorForceWith (1 / 3) P c j i = centeredExteriorForce P c j i := by
    simp only [centeredExteriorForceWith, centeredExteriorForce, hMean]
  have hPlus (i : Fin 3) : nextPlusWith C S P m i = nextPlus S P m i := by
    simp only [nextPlusWith, nextPlus, C, TriangleJetScalars.ofField, hCenter]
    split_ifs
    · rfl
    all_goals simp only [div_eq_mul_inv]; ring
  have hMinus (i : Fin 3) : nextMinusWith C P m i = nextMinus P m i := by
    simp only [nextMinusWith, nextMinus, C, TriangleJetScalars.ofField, hCenter]
    split_ifs <;> (simp only [div_eq_mul_inv]; ring)
  have hOuter (c : Fin 3 → ℕ → K) (v : K) : nextOuterWith C P c v m = nextOuter P c v m := by
    simp only [nextOuterWith, nextOuter, C, TriangleJetScalars.ofField, hMean]
    split_ifs
    · rfl
    · simp only [div_eq_mul_inv]
      ring
    · rfl
  have hPositions : stepPositionsWith C S P m = stepPositions S P m := by
    simp only [stepPositionsWith, stepPositions, hPlus, hMinus, hOuter]
  change stepWith C S P m = _
  simp only [stepWith, step, hPositions]
  rfl

theorem calculateWith_ofField {K : Type*} [Field K] (S : TriangleJetSeed K) (m : ℕ) :
    calculateWith (TriangleJetScalars.ofField K) S m = calculate S m := by
  induction m with
  | zero => rfl
  | succ m hm => rw [calculateWith, hm, stepWith_ofField, calculate]

section DegreeBounds

variable {R : Type*} [CommRing R] (G : RingDegreeFiltration R)

/-- The degree contribution of the even pairs of jet orders. -/
def jetLevel (d : ℤ) (j : ℕ) : ℤ := d * (↑(j / 2) : ℤ)

theorem jetLevel_mono {d : ℤ} (hd : 0 ≤ d) {i j : ℕ} (h : i ≤ j) : jetLevel d i ≤ jetLevel d j :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast (show i / 2 ≤ j / 2 by omega)) hd

theorem jetLevel_add_le {d : ℤ} (hd : 0 ≤ d) (i j : ℕ) :
    jetLevel d i + jetLevel d j ≤ jetLevel d (i + j) := by
  rw [jetLevel, jetLevel, jetLevel, ← mul_add, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show i / 2 + j / 2 ≤ (i + j) / 2 by omega)) hd

theorem jetLevel_add_two (d : ℤ) (j : ℕ) : jetLevel d (j + 2) = jetLevel d j + d := by
  rw [jetLevel, show (j + 2) / 2 = j / 2 + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rfl

/-- Degree bounds on the position columns through one jet order. -/
structure PositionsBoundedThrough (c d : ℤ) (m : ℕ) (P : TriangleJetCoefficients R) : Prop where
  x : ∀ i j, j ≤ m → G.bounded (P.x i j) (jetLevel d j)
  y : ∀ i j, j ≤ m → G.bounded (P.y i j) (jetLevel d j)
  wPlus : ∀ j, j ≤ m → G.bounded (P.wPlus j) (jetLevel d j)
  wMinus : ∀ j, j ≤ m → G.bounded (P.wMinus j) (2 * c + jetLevel d j)
/-- Degree bounds on the positions and signed reciprocal lengths. -/
structure BoundedThrough (c d : ℤ) (m : ℕ) (P : TriangleJetCoefficients R) : Prop
    extends PositionsBoundedThrough G c d m P where
  r : ∀ i j, j ≤ m → G.bounded (P.r i j) (jetLevel d j)
  e : ∀ i j, j ≤ m → G.bounded (P.e i j) (-c + jetLevel d j)

/-- Degree bounds for an exterior jet seed with scale weight `c` and
at most `d` additional degree per two jet orders. -/
structure BoundedSeed (c d : ℤ) (S : TriangleJetSeed R) : Prop where
  x₀ : ∀ i, G.bounded (S.x₀ i) 0
  y₀ : ∀ i, G.bounded (S.y₀ i) 0
  wPlus₀ : G.bounded S.wPlus₀ 0
  wMinus₀ : G.bounded S.wMinus₀ (2 * c)
  r₀ : ∀ i, G.bounded (S.r₀ i) 0
  e₀ : ∀ i, G.bounded (S.e₀ i) (-c)
  x₂ : ∀ i, G.bounded (S.x₂ i) d
  wPlus₂ : G.bounded S.wPlus₂ d
  wMinus₂ : G.bounded S.wMinus₂ (2 * c + d)

structure BoundedScalars (C : TriangleJetScalars R) : Prop where
  half : G.bounded C.half 0
  third : G.bounded C.third 0
  plus : ∀ j, G.bounded (C.plus j) 0
  minus : ∀ j, G.bounded (C.minus j) 0

private theorem jetConvolution_bounded {d u v : ℤ} (hd : 0 ≤ d) (p q : ℕ → R) (j : ℕ)
    (hp : ∀ k ≤ j, G.bounded (p k) (u + jetLevel d k))
    (hq : ∀ k ≤ j, G.bounded (q k) (v + jetLevel d k)) :
    G.bounded (powerSeriesConvolutionCoeff p q j) (u + v + jetLevel d j) := by
  apply G.sum
  intro i hi
  have hij : i ≤ j := by have h := Finset.mem_range.mp hi; omega
  have h := jetLevel_add_le hd i (j - i)
  rw [Nat.add_sub_of_le hij] at h
  exact G.mul_le (hp i hij) (hq (j - i) (Nat.sub_le ..)) (by omega)

private theorem jetCube_bounded {d u : ℤ} (hd : 0 ≤ d) (p : ℕ → R) (j : ℕ)
    (hp : ∀ k ≤ j, G.bounded (p k) (u + jetLevel d k)) :
    G.bounded (cubeCoeff p j) (3 * u + jetLevel d j) := by
  have h := jetConvolution_bounded G (u := u + u) (v := u) hd
    (powerSeriesConvolutionCoeff p p) p j
    (fun k hk => jetConvolution_bounded G hd p p k
      (fun l hl => hp l (hl.trans hk)) (fun l hl => hp l (hl.trans hk))) hp
  exact G.mono (by omega) h

theorem weightedForce_bounded {u v : ℤ} (w x : Fin 3 → R)
    (hw : ∀ i, G.bounded (w i) u) (hx : ∀ i, G.bounded (x i) v) (i : Fin 3) :
    G.bounded (triangleWeightedForce w x i) (u + v) := by
  have h (k l e : Fin 3) := G.mul_le (G.sub (hx k) (hx l)) (hw e) (by omega : v + u ≤ u + v)
  fin_cases i
  · exact G.add (h 1 0 0) (h 2 0 2)
  · exact G.add (h 0 1 0) (h 2 1 1)
  · exact G.add (h 1 2 1) (h 0 2 2)

private theorem innerForce_bounded {c d : ℤ} {m j : ℕ} (hd : 0 ≤ d) (hj : j ≤ m)
    {P : TriangleJetCoefficients R} (hP : BoundedThrough G c d m P) (v : Fin 3 → ℕ → R)
    (hv : ∀ i k, k ≤ m → G.bounded (v i k) (jetLevel d k)) (i : Fin 3) :
    G.bounded (innerForce P v j i) (jetLevel d j) := by
  apply G.sum
  intro l hl
  have hl' : l ≤ j := by have h := Finset.mem_range.mp hl; omega
  have hw (e : Fin 3) : G.bounded (cubeCoeff (P.r e) (j - l)) (jetLevel d (j - l)) := by
    simpa only [mul_zero, zero_add] using jetCube_bounded G (u := 0) hd (P.r e) (j - l)
      (fun k hk => by simpa only [zero_add] using hP.r e k (hk.trans ((Nat.sub_le ..).trans hj)))
  have h := jetLevel_add_le hd (j - l) l
  rw [Nat.sub_add_cancel hl'] at h
  exact G.mono h (weightedForce_bounded G _ _ hw (fun b => hv b l (hl'.trans hj)) i)

private theorem exteriorPlus_bounded {c d : ℤ} {m j : ℕ} {P : TriangleJetCoefficients R}
    (hP : PositionsBoundedThrough G c d m P) (i : Fin 3) (hj : j ≤ m) :
    G.bounded (exteriorPlus P i j) (jetLevel d j) := by
  exact G.sub (G.mul_le (G.natCast 4) (hP.wPlus j hj) (by omega)) (hP.x i j hj)

private theorem exteriorMinus_bounded {c d : ℤ} {m j : ℕ} {P : TriangleJetCoefficients R}
    (hP : PositionsBoundedThrough G c d m P) (hc : 0 ≤ 2 * c + d) (i : Fin 3) (hj : j ≤ m) :
    G.bounded (exteriorMinus P i j) (2 * c + jetLevel d j) := by
  unfold exteriorMinus
  apply G.sub (G.mul_le (G.natCast 4) (hP.wMinus j hj) (by omega))
  split_ifs with h
  · have he : jetLevel d j = jetLevel d (j - 2) + d := by
      simpa only [Nat.sub_add_cancel h] using jetLevel_add_two d (j - 2)
    exact G.mono (by omega) (hP.y i (j - 2) ((Nat.sub_le ..).trans hj))
  · exact G.zero _

private theorem exteriorForce_bounded {c d b : ℤ} {m j : ℕ} (hd : 0 ≤ d) (hj : j ≤ m)
    {P : TriangleJetCoefficients R} (hP : BoundedThrough G c d m P) (v : Fin 3 → ℕ → R)
    (hv : ∀ i k, k ≤ m → G.bounded (v i k) (b + jetLevel d k)) (i : Fin 3) :
    G.bounded (exteriorForce P v j i) (b + 3 * (-c) + jetLevel d j) := by
  exact jetConvolution_bounded G hd (v i) (cubeCoeff (P.e i)) j
    (fun k hk => hv i k (hk.trans hj))
    (fun k hk => jetCube_bounded G hd (P.e i) k (fun l hl => hP.e i l (hl.trans (hk.trans hj))))

private theorem exteriorMeanForce_bounded {c d b : ℤ} {m j : ℕ} (hd : 0 ≤ d) (hj : j ≤ m)
    {P : TriangleJetCoefficients R} (hP : BoundedThrough G c d m P) (third : R)
    (hThird : G.bounded third 0) (v : Fin 3 → ℕ → R)
    (hv : ∀ i k, k ≤ m → G.bounded (v i k) (b + jetLevel d k)) :
    G.bounded (exteriorMeanForceWith third P v j) (b + 3 * (-c) + jetLevel d j) := by
  have h := G.sum Finset.univ (exteriorForce P v j) _ (fun i _ => exteriorForce_bounded G hd hj hP v hv i)
  exact G.mul_le h hThird (by omega)

private theorem centeredExteriorForce_bounded {c d b : ℤ} {m j : ℕ} (hd : 0 ≤ d) (hj : j ≤ m)
    {P : TriangleJetCoefficients R} (hP : BoundedThrough G c d m P) (third : R)
    (hThird : G.bounded third 0) (v : Fin 3 → ℕ → R)
    (hv : ∀ i k, k ≤ m → G.bounded (v i k) (b + jetLevel d k)) (i : Fin 3) :
    G.bounded (centeredExteriorForceWith third P v j i) (b + 3 * (-c) + jetLevel d j) :=
  G.sub (exteriorForce_bounded G hd hj hP v hv i) (exteriorMeanForce_bounded G hd hj hP third hThird v hv)

private theorem jetLevel_sub_two {d : ℤ} {j : ℕ} (h : 2 ≤ j) :
    jetLevel d j = jetLevel d (j - 2) + d := by
  simpa only [Nat.sub_add_cancel h] using jetLevel_add_two d (j - 2)

private theorem jetLevel_sub_four {d : ℤ} {j : ℕ} (h : 4 ≤ j) :
    jetLevel d j = jetLevel d (j - 4) + 2 * d := by
  rw [jetLevel_sub_two (by omega : 2 ≤ j), jetLevel_sub_two (j := j - 2) (by omega),
    show j - 2 - 2 = j - 4 by omega]
  ring

private theorem setDegree_bounded {m : ℕ} {b : ℕ → ℤ} (p : ℕ → R) (x : R)
    (hp : ∀ j ≤ m, G.bounded (p j) (b j)) (hx : G.bounded x (b (m + 1)))
    (j : ℕ) (hj : j ≤ m + 1) : G.bounded (setDegree p (m + 1) x j) (b j) := by
  by_cases he : j = m + 1
  · rwa [he, setDegree, if_pos rfl]
  · rw [setDegree, if_neg he]
    exact hp j (by omega)

set_option maxHeartbeats 7000000 in
private theorem stepPositionsWith_bounded {c d : ℤ} {m : ℕ} (hd : 0 ≤ d)
    (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (C : TriangleJetScalars R) (hC : BoundedScalars G C)
    (S : TriangleJetSeed R) (hS : BoundedSeed G c d S)
    {P : TriangleJetCoefficients R} (hP : BoundedThrough G c d m P) :
    PositionsBoundedThrough G c d (m + 1) (stepPositionsWith C S P m) := by
  let j := m + 1
  have hl : jetLevel d m ≤ jetLevel d j := jetLevel_mono hd (Nat.le_succ _)
  have hPlus (i : Fin 3) (k : ℕ) (hk : k ≤ m) :
      G.bounded (exteriorPlus P i k) (0 + jetLevel d k) := by
    simpa only [zero_add] using exteriorPlus_bounded G hP.toPositionsBoundedThrough i hk
  have hMinus (i : Fin 3) (k : ℕ) (hk : k ≤ m) :
      G.bounded (exteriorMinus P i k) (2 * c + jetLevel d k) :=
    exteriorMinus_bounded G hP.toPositionsBoundedThrough hc i hk
  have hfPlus (i : Fin 3) : G.bounded
      (if 4 ≤ j then centeredExteriorForceWith C.third P (exteriorPlus P) (j - 4) i else 0)
      (jetLevel d j) := by
    split_ifs with h
    · have he := jetLevel_sub_four (d := d) h
      exact G.mono (by omega) (centeredExteriorForce_bounded G hd (by omega : j - 4 ≤ m)
        hP C.third hC.third (exteriorPlus P) hPlus i)
    · exact G.zero _
  have hfMinus (i : Fin 3) : G.bounded
      (if 2 ≤ j then centeredExteriorForceWith C.third P (exteriorMinus P) (j - 2) i else 0)
      (jetLevel d j) := by
    split_ifs with h
    · have he := jetLevel_sub_two (d := d) h
      exact G.mono (by omega) (centeredExteriorForce_bounded G hd (by omega : j - 2 ≤ m)
        hP C.third hC.third (exteriorMinus P) hMinus i)
    · exact G.zero _
  have hX (i : Fin 3) : G.bounded (nextPlusWith C S P m i) (jetLevel d j) := by
    change G.bounded
      (if j = 2 then S.x₂ i else (innerForce P P.x m i +
        (if 4 ≤ j then centeredExteriorForceWith C.third P (exteriorPlus P) (j - 4) i else 0)) * C.plus j)
      (jetLevel d j)
    by_cases h : j = 2
    · rw [if_pos h]; simpa [h, jetLevel] using hS.x₂ i
    · rw [if_neg h]
      have hi := G.mono hl (innerForce_bounded G hd le_rfl hP P.x hP.x i)
      exact G.mul_le (G.add hi (hfPlus i)) (hC.plus j) (by omega)
  have hY (i : Fin 3) : G.bounded (nextMinusWith C P m i) (jetLevel d j) := by
    have hi := G.mono hl (innerForce_bounded G hd le_rfl hP P.y hP.y i)
    exact G.mul_le (G.add hi (hfMinus i)) (hC.minus j) (by omega)
  have hOuter (b : ℤ) (v : Fin 3 → ℕ → R) (w₂ : R)
      (hv : ∀ i k, k ≤ m → G.bounded (v i k) (b + jetLevel d k))
      (hw₂ : G.bounded w₂ (b + d)) :
      G.bounded (nextOuterWith C P v w₂ m) (b + jetLevel d j) := by
    change G.bounded (if j = 2 then w₂ else
      if 4 ≤ j then -exteriorMeanForceWith C.third P v (j - 4) * C.plus j else 0) _
    split_ifs with h₂ h₄
    · simpa [h₂, jetLevel] using hw₂
    · have he := jetLevel_sub_four (d := d) h₄
      have hz := exteriorMeanForce_bounded G hd (by omega : j - 4 ≤ m) hP C.third hC.third v hv
      exact G.mul_le (G.neg hz) (hC.plus j) (by omega)
    · exact G.zero _
  refine ⟨fun i k hk => setDegree_bounded G _ _ (hP.x i) (hX i) k hk,
    fun i k hk => setDegree_bounded G _ _ (hP.y i) (hY i) k hk, ?_, ?_⟩
  · have h := hOuter 0 (exteriorPlus P) S.wPlus₂ hPlus (by simpa only [zero_add] using hS.wPlus₂)
    simp only [zero_add] at h
    exact fun k hk => setDegree_bounded G _ _ hP.wPlus h k hk
  · exact fun k hk => setDegree_bounded G _ _ hP.wMinus
      (hOuter (2 * c) (exteriorMinus P) S.wMinus₂ hMinus hS.wMinus₂) k hk

private theorem innerSquare_bounded {c d : ℤ} {m j : ℕ} (hd : 0 ≤ d) (hj : j ≤ m)
    {P : TriangleJetCoefficients R} (hP : PositionsBoundedThrough G c d m P) (i : Fin 3) :
    G.bounded (innerSquare P i j) (jetLevel d j) := by
  have hDiff (x : Fin 3 → ℕ → R) (hx : ∀ i k, k ≤ m → G.bounded (x i k) (jetLevel d k))
      (l : Fin 3) (k : ℕ) (hk : k ≤ m) :
      G.bounded (triangleCircularDifferences (fun a => x a k) l) (0 + jetLevel d k) := by
    rw [zero_add]
    fin_cases l
    · exact G.sub (hx 1 k hk) (hx 0 k hk)
    · exact G.sub (hx 2 k hk) (hx 1 k hk)
    · exact G.sub (hx 0 k hk) (hx 2 k hk)
  simpa only [zero_add] using jetConvolution_bounded G (u := 0) (v := 0) hd _ _ j
    (fun k hk => hDiff P.x hP.x i k (hk.trans hj)) (fun k hk => hDiff P.y hP.y i k (hk.trans hj))

private theorem exteriorSquare_bounded {c d : ℤ} {m j : ℕ} (hd : 0 ≤ d) (hj : j ≤ m)
    (hc : 0 ≤ 2 * c + d) {P : TriangleJetCoefficients R} (hP : PositionsBoundedThrough G c d m P)
    (i : Fin 3) : G.bounded (exteriorSquare P i j) (2 * c + jetLevel d j) := by
  simpa only [zero_add] using jetConvolution_bounded G (u := 0) (v := 2 * c) hd _ _ j
    (fun k hk => by simpa only [zero_add] using exteriorPlus_bounded G hP i (hk.trans hj))
    (fun k hk => exteriorMinus_bounded G hP hc i (hk.trans hj))

private theorem jetLevel_zero (d : ℤ) : jetLevel d 0 = 0 := by simp [jetLevel]

set_option maxHeartbeats 7200000 in
private theorem reciprocalNextWith_bounded {d v b : ℤ} {m : ℕ} (hd : 0 ≤ d) (hb : b + 2 * v = 0)
    (half : R) (hHalf : G.bounded half 0) (s r : ℕ → R)
    (hs : ∀ j ≤ m + 1, G.bounded (s j) (b + jetLevel d j))
    (hr : ∀ j ≤ m, G.bounded (r j) (v + jetLevel d j)) :
    G.bounded (reciprocalNextWith half s r m) (v + jetLevel d (m + 1)) := by
  let h := jetLevel d (m + 1)
  have hr₀ : G.bounded (r 0) v := by simpa [jetLevel_zero] using hr 0 (Nat.zero_le _)
  have hs₀ : G.bounded (s 0) b := by simpa [jetLevel_zero] using hs 0 (Nat.zero_le _)
  have hA : G.bounded (∑ i ∈ Finset.range m, r (i + 1) * r (m - i)) (2 * v + h) := by
    apply G.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ht := jetLevel_add_le hd (i + 1) (m - i)
    rw [show i + 1 + (m - i) = m + 1 by omega] at ht
    dsimp only [h]
    exact G.mul_le (hr (i + 1) hi') (hr (m - i) (Nat.sub_le ..)) (by omega)
  have hB : G.bounded (s (m + 1) * r 0 ^ 2) h := by
    have hp := G.pow hr₀ 2
    dsimp only [h]
    exact G.mul_le (hs (m + 1) le_rfl) hp (by norm_num; omega)
  have hC : G.bounded (∑ i ∈ Finset.range m, s (i + 1) *
      powerSeriesConvolutionCoeff r r (m - i)) h := by
    apply G.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ht := jetLevel_add_le hd (i + 1) (m - i)
    rw [show i + 1 + (m - i) = m + 1 by omega] at ht
    have hv := jetConvolution_bounded G hd r r (m - i)
      (fun k hk => hr k (hk.trans (Nat.sub_le ..)))
      (fun k hk => hr k (hk.trans (Nat.sub_le ..)))
    dsimp only [h]
    exact G.mul_le (hs (i + 1) (by omega)) hv (by omega)
  have hL : G.bounded (s 0 * (∑ i ∈ Finset.range m, r (i + 1) * r (m - i))) h :=
    G.mul_le hs₀ hA (by omega)
  exact G.mul_le (G.mul_le (G.neg hHalf) hr₀ (by omega : 0 + v ≤ v))
    (G.add (G.add hL hB) hC) (le_refl _)

set_option maxHeartbeats 8300000 in
private theorem stepWith_bounded {c d : ℤ} {m : ℕ} (hd : 0 ≤ d)
    (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (C : TriangleJetScalars R) (hC : BoundedScalars G C)
    (S : TriangleJetSeed R) (hS : BoundedSeed G c d S)
    {P : TriangleJetCoefficients R} (hP : BoundedThrough G c d m P) :
    BoundedThrough G c d (m + 1) (stepWith C S P m) := by
  let Q := stepPositionsWith C S P m
  have hQ : PositionsBoundedThrough G c d (m + 1) Q :=
    stepPositionsWith_bounded G hd hc hc₂ hc₄ C hC S hS hP
  have hQR : PositionsBoundedThrough G c d (m + 1) (stepWith C S P m) :=
    ⟨hQ.x, hQ.y, hQ.wPlus, hQ.wMinus⟩
  refine ⟨hQR, fun i => ?_, fun i => ?_⟩
  · have h := reciprocalNextWith_bounded G (v := 0) (b := 0) hd (by omega) C.half hC.half
      (innerSquare Q i) (P.r i)
      (fun j hj => by simpa only [zero_add] using innerSquare_bounded G hd hj hQ i)
      (fun j hj => by simpa only [zero_add] using hP.r i j hj)
    simp only [zero_add] at h
    exact setDegree_bounded G _ _ (hP.r i) h
  · have h := reciprocalNextWith_bounded G (v := -c) (b := 2 * c) hd (by omega) C.half hC.half
      (exteriorSquare Q i) (P.e i)
      (fun j hj => exteriorSquare_bounded G hd hj hc hQ i) (hP.e i)
    exact setDegree_bounded G _ _ (hP.e i) h

/-- An admissible graded seed gives the force and reciprocal bounds at every order. -/
theorem calculateWith_bounded {c d : ℤ} (hd : 0 ≤ d)
    (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (C : TriangleJetScalars R) (hC : BoundedScalars G C)
    (S : TriangleJetSeed R) (hS : BoundedSeed G c d S) (m : ℕ) :
    BoundedThrough G c d m (calculateWith C S m) := by
  induction m with
  | zero =>
      have hz (j : ℕ) (hj : j ≤ 0) : j = 0 := by omega
      refine ⟨⟨fun i j hj => ?_, fun i j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩,
        fun i j hj => ?_, fun i j hj => ?_⟩ <;> rw [hz j hj]
      · simpa [calculateWith, ofSeed, atZero, jetLevel_zero] using hS.x₀ i
      · simpa [calculateWith, ofSeed, atZero, jetLevel_zero] using hS.y₀ i
      · simpa [calculateWith, ofSeed, atZero, jetLevel_zero] using hS.wPlus₀
      · simpa [calculateWith, ofSeed, atZero, jetLevel_zero] using hS.wMinus₀
      · simpa [calculateWith, ofSeed, atZero, jetLevel_zero] using hS.r₀ i
      · simpa [calculateWith, ofSeed, atZero, jetLevel_zero] using hS.e₀ i
  | succ m hm =>
      rw [calculateWith]
      exact stepWith_bounded G hd hc hc₂ hc₄ C hC S hS hm

/-- The fourth exterior center coefficients are forced by the constant exterior data. -/
theorem calculateWith_fourth_center_bounded {c d : ℤ} (hd : 0 ≤ d)
    (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (C : TriangleJetScalars R) (hC : BoundedScalars G C)
    (S : TriangleJetSeed R) (hS : BoundedSeed G c d S) :
    G.bounded ((calculateWith C S 4).wPlus 4) (-3 * c) ∧
      G.bounded ((calculateWith C S 4).wMinus 4) (-c) := by
  let P := calculateWith C S 3
  have hP := calculateWith_bounded G hd hc hc₂ hc₄ C hC S hS 3
  have hPlus (i : Fin 3) (k : ℕ) (hk : k ≤ 3) :
      G.bounded (exteriorPlus P i k) (0 + jetLevel d k) := by
    simpa only [zero_add] using exteriorPlus_bounded G hP.toPositionsBoundedThrough i hk
  have hMinus (i : Fin 3) (k : ℕ) (hk : k ≤ 3) :
      G.bounded (exteriorMinus P i k) (2 * c + jetLevel d k) :=
    exteriorMinus_bounded G hP.toPositionsBoundedThrough hc i hk
  have p := exteriorMeanForce_bounded G hd (by decide : 0 ≤ 3) hP C.third hC.third (exteriorPlus P) hPlus
  have q := exteriorMeanForce_bounded G hd (by decide : 0 ≤ 3) hP C.third hC.third (exteriorMinus P) hMinus
  rw [jetLevel_zero] at p q
  constructor
  · change G.bounded (-exteriorMeanForceWith C.third P (exteriorPlus P) 0 * C.plus 4) _
    exact G.mul_le (G.neg p) (hC.plus 4) (by omega)
  · change G.bounded (-exteriorMeanForceWith C.third P (exteriorMinus P) 0 * C.plus 4) _
    exact G.mul_le (G.neg q) (hC.plus 4) (by omega)

end DegreeBounds

section Specialization

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Apply a specialization to each jet coefficient. -/
def map (P : TriangleJetCoefficients R) : TriangleJetCoefficients S where
  x i := f ∘ P.x i
  y i := f ∘ P.y i
  wPlus := f ∘ P.wPlus
  wMinus := f ∘ P.wMinus
  r i := f ∘ P.r i
  e i := f ∘ P.e i

private theorem map_atZero (a : R) (j : ℕ) : f (atZero a j) = atZero (f a) j := by
  unfold atZero
  split_ifs <;> simp

private theorem map_setDegree (p : ℕ → R) (d : ℕ) (a : R) (j : ℕ) :
    f (setDegree p d a j) = setDegree (f ∘ p) d (f a) j := by
  unfold setDegree
  split_ifs <;> rfl

private theorem map_cubeCoeff (p : ℕ → R) :
    f ∘ cubeCoeff p = cubeCoeff (f ∘ p) := by
  have h : (f ∘ powerSeriesConvolutionCoeff p p) = powerSeriesConvolutionCoeff (f ∘ p) (f ∘ p) :=
    funext (map_powerSeriesConvolutionCoeff f p p)
  funext j
  simp only [Function.comp_apply, cubeCoeff, map_powerSeriesConvolutionCoeff, h]

private theorem map_innerForce (P : TriangleJetCoefficients R) (v : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) :
    f (innerForce P v j i) = innerForce (P.map f) (fun b => f ∘ v b) j i := by
  simp only [innerForce, map_sum, map_triangle_weighted_force, map, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  funext e
  exact congrFun (map_cubeCoeff f (P.r e)) _

private theorem map_exteriorPlus (P : TriangleJetCoefficients R) (i : Fin 3) :
    f ∘ exteriorPlus P i = exteriorPlus (P.map f) i := by
  funext j
  simp only [Function.comp_apply, exteriorPlus, map_sub, map_mul, map_ofNat, map]

private theorem map_exteriorMinus (P : TriangleJetCoefficients R) (i : Fin 3) :
    f ∘ exteriorMinus P i = exteriorMinus (P.map f) i := by
  funext j
  simp only [Function.comp_apply, exteriorMinus, map_sub, map_mul, map_ofNat, map]
  split_ifs <;> simp

private theorem map_exteriorForce (P : TriangleJetCoefficients R) (c : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) :
    f (exteriorForce P c j i) = exteriorForce (P.map f) (fun b => f ∘ c b) j i := by
  simp only [exteriorForce, map_powerSeriesConvolutionCoeff, map_cubeCoeff, map]

private theorem map_innerSquare (P : TriangleJetCoefficients R) (i : Fin 3) :
    f ∘ innerSquare P i = innerSquare (P.map f) i := by
  funext j
  simp only [Function.comp_apply, innerSquare, map_powerSeriesConvolutionCoeff]
  congr 1
  all_goals
    funext l
    exact map_triangle_circular_differences f.toAddMonoidHom _ _

private theorem map_exteriorSquare (P : TriangleJetCoefficients R) (i : Fin 3) :
    f ∘ exteriorSquare P i = exteriorSquare (P.map f) i := by
  funext j
  simp only [Function.comp_apply, exteriorSquare, map_powerSeriesConvolutionCoeff, map_exteriorPlus, map_exteriorMinus]

private theorem map_reciprocalNextWith (half : R) (b r : ℕ → R) (m : ℕ) :
    f (reciprocalNextWith half b r m) = reciprocalNextWith (f half) (f ∘ b) (f ∘ r) m := by
  simp only [reciprocalNextWith, map_neg, map_mul, map_add, map_pow, map_sum,
    map_powerSeriesConvolutionCoeff, Function.comp_apply]

private theorem map_exteriorMeanForceWith (third : R) (P : TriangleJetCoefficients R)
    (c : Fin 3 → ℕ → R) (j : ℕ) :
    f (exteriorMeanForceWith third P c j) =
      exteriorMeanForceWith (f third) (P.map f) (fun b => f ∘ c b) j := by
  simp only [exteriorMeanForceWith, map_mul, map_sum, map_exteriorForce]

private theorem map_centeredExteriorForceWith (third : R) (P : TriangleJetCoefficients R)
    (c : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) :
    f (centeredExteriorForceWith third P c j i) =
      centeredExteriorForceWith (f third) (P.map f) (fun b => f ∘ c b) j i := by
  simp only [centeredExteriorForceWith, map_sub, map_exteriorForce, map_exteriorMeanForceWith]

private theorem map_nextPlusWith (C : TriangleJetScalars R) (S₀ : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3) :
    f (nextPlusWith C S₀ P m i) = nextPlusWith (C.map f) (S₀.map f) (P.map f) m i := by
  simp only [nextPlusWith, map_mul, map_add, map_innerForce, map_centeredExteriorForceWith, map_exteriorPlus,
    TriangleJetScalars.map, TriangleJetSeed.map, Function.comp_apply]
  split_ifs <;> simp [map, map_innerForce, map_centeredExteriorForceWith, map_exteriorPlus]

private theorem map_nextMinusWith (C : TriangleJetScalars R)
    (P : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3) :
    f (nextMinusWith C P m i) = nextMinusWith (C.map f) (P.map f) m i := by
  simp only [nextMinusWith, map_mul, map_add, map_innerForce, TriangleJetScalars.map, Function.comp_apply]
  split_ifs <;> simp [map, map_centeredExteriorForceWith, map_exteriorMinus]

private theorem map_nextOuterWith (C : TriangleJetScalars R)
    (P : TriangleJetCoefficients R) (c : Fin 3 → ℕ → R) (v : R) (m : ℕ) :
    f (nextOuterWith C P c v m) =
      nextOuterWith (C.map f) (P.map f) (fun b => f ∘ c b) (f v) m := by
  simp only [nextOuterWith, TriangleJetScalars.map, Function.comp_apply]
  split_ifs <;> simp [map_exteriorMeanForceWith]

private theorem map_stepPositionsWith (C : TriangleJetScalars R) (S₀ : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (m : ℕ) :
    (stepPositionsWith C S₀ P m).map f = stepPositionsWith (C.map f) (S₀.map f) (P.map f) m := by
  apply TriangleJetCoefficients.ext
  all_goals
    first
    | rfl
    | funext
      simp only [map, stepPositionsWith, Function.comp_apply, map_setDegree, map_nextPlusWith, map_nextMinusWith,
        map_nextOuterWith, map_exteriorPlus, map_exteriorMinus, TriangleJetSeed.map]

/-- Each step of the ring recurrence commutes with coefficient specialization. -/
theorem map_stepWith (C : TriangleJetScalars R) (S₀ : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (m : ℕ) :
    (stepWith C S₀ P m).map f = stepWith (C.map f) (S₀.map f) (P.map f) m := by
  have h := map_stepPositionsWith f C S₀ P m
  let Q := stepPositionsWith C S₀ P m
  let Q' := stepPositionsWith (C.map f) (S₀.map f) (P.map f) m
  have hQ : Q.map f = Q' := h
  have hx := congrArg TriangleJetCoefficients.x hQ
  have hy := congrArg TriangleJetCoefficients.y hQ
  have hwp := congrArg TriangleJetCoefficients.wPlus hQ
  have hwm := congrArg TriangleJetCoefficients.wMinus hQ
  apply TriangleJetCoefficients.ext
  · exact hx
  · exact hy
  · exact hwp
  · exact hwm
  · funext i j
    change f (setDegree (P.r i) (m + 1) (reciprocalNextWith C.half (innerSquare Q i) (P.r i) m) j) =
      setDegree (f ∘ P.r i) (m + 1) (reciprocalNextWith (f C.half) (innerSquare Q' i) (f ∘ P.r i) m) j
    rw [map_setDegree, map_reciprocalNextWith, map_innerSquare, hQ]
  · funext i j
    change f (setDegree (P.e i) (m + 1) (reciprocalNextWith C.half (exteriorSquare Q i) (P.e i) m) j) =
      setDegree (f ∘ P.e i) (m + 1) (reciprocalNextWith (f C.half) (exteriorSquare Q' i) (f ∘ P.e i) m) j
    rw [map_setDegree, map_reciprocalNextWith, map_exteriorSquare, hQ]

/-- Specializing the polynomial jet calculation gives the calculation at the specialized seed. -/
theorem map_calculateWith (C : TriangleJetScalars R) (S₀ : TriangleJetSeed R) (m : ℕ) :
    (calculateWith C S₀ m).map f = calculateWith (C.map f) (S₀.map f) m := by
  induction m with
  | zero =>
      apply TriangleJetCoefficients.ext <;> funext <;>
        simp [calculateWith, ofSeed, map, TriangleJetSeed.map, map_atZero]
  | succ m hm => rw [calculateWith, map_stepWith, hm, calculateWith]

end Specialization

/-- The regular Laurent potential coefficient read from the calculated jets. -/
def potentialCoeff {K : Type*} [AddCommMonoid K] (P : TriangleJetCoefficients K) (j : ℕ) : K :=
  (∑ i, P.r i (j + 1)) + (∑ i, P.e i j)

/-- At even potential orders, the inner and outer coefficients use the
same pair of jet degrees. -/
theorem even_potentialCoeff_bounded {R : Type*} [CommRing R] (G : RingDegreeFiltration R)
    {c d : ℤ} {j : ℕ} (hj : j % 2 = 0) {P : TriangleJetCoefficients R}
    (hP : BoundedThrough G c d (j + 1) P) :
    G.bounded (P.potentialCoeff j) (max 0 (-c) + jetLevel d j) := by
  have hLevel : jetLevel d (j + 1) = jetLevel d j := by
    rw [jetLevel, jetLevel, show (j + 1) / 2 = j / 2 by omega]
  apply G.add
  · exact G.sum Finset.univ (fun i => P.r i (j + 1)) _ fun i _ => G.mono
      (by rw [hLevel]; have h : (0 : ℤ) ≤ max 0 (-c) := le_max_left _ _; omega)
      (hP.r i (j + 1) le_rfl)
  · exact G.sum Finset.univ (fun i => P.e i j) _ fun i _ => G.mono
      (by have h : -c ≤ max 0 (-c) := le_max_right _ _; omega)
      (hP.e i j (Nat.le_succ _))

theorem map_potentialCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : TriangleJetCoefficients R) (j : ℕ) :
    f (P.potentialCoeff j) = (P.map f).potentialCoeff j := by
  simp [potentialCoeff, map]

/-- Two jet tables agree through degree `m` when every stored coefficient agrees. -/
structure AgreeThrough {K : Type*} (m : ℕ) (P Q : TriangleJetCoefficients K) : Prop where
  x : ∀ i j, j ≤ m → P.x i j = Q.x i j
  y : ∀ i j, j ≤ m → P.y i j = Q.y i j
  wPlus : ∀ j, j ≤ m → P.wPlus j = Q.wPlus j
  wMinus : ∀ j, j ≤ m → P.wMinus j = Q.wMinus j
  r : ∀ i j, j ≤ m → P.r i j = Q.r i j
  e : ∀ i j, j ≤ m → P.e i j = Q.e i j

private theorem convolution_congr {K : Type*} [Semiring K] {j : ℕ} {x y x' y' : ℕ → K}
    (hx : ∀ k ≤ j, x k = x' k) (hy : ∀ k ≤ j, y k = y' k) :
    powerSeriesConvolutionCoeff x y j = powerSeriesConvolutionCoeff x' y' j := by
  apply Finset.sum_congr rfl
  intro k hk
  have h : k < j + 1 := Finset.mem_range.mp hk
  rw [hx k (by omega), hy (j - k) (Nat.sub_le _ _)]

private theorem cube_congr {K : Type*} [Semiring K] {j : ℕ} {r r' : ℕ → K}
    (h : ∀ k ≤ j, r k = r' k) : cubeCoeff r j = cubeCoeff r' j :=
  convolution_congr (fun _ hk => convolution_congr (fun l hl => h l (hl.trans hk))
    (fun l hl => h l (hl.trans hk))) h

private theorem setDegree_agree {K : Type*} {m : ℕ} {f g : ℕ → K} {a b : K}
    (h : ∀ j ≤ m, f j = g j) (hab : a = b) :
    ∀ j ≤ m + 1, setDegree f (m + 1) a j = setDegree g (m + 1) b j := by
  intro j hj
  by_cases he : j = m + 1
  · simp only [setDegree, he, if_pos, hab]
  · simp only [setDegree, if_neg he, h j (by omega)]

private theorem innerForce_congr {K : Type*} [CommRing K] {m j : ℕ} (hj : j ≤ m)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q)
    {v v' : Fin 3 → ℕ → K} (hv : ∀ i l, l ≤ m → v i l = v' i l) (i : Fin 3) :
    innerForce P v j i = innerForce Q v' j i := by
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < j + 1 := Finset.mem_range.mp hl
  have hw : (fun e => cubeCoeff (P.r e) (j - l)) = fun e => cubeCoeff (Q.r e) (j - l) :=
    funext fun e => cube_congr (fun k hk => h.r e k (by omega))
  have hv' : (fun b => v b l) = fun b => v' b l := funext fun b => hv b l (by omega)
  rw [hw, hv']

private theorem exteriorPlus_congr {K : Type*} [Ring K] {m j : ℕ} {P Q : TriangleJetCoefficients K}
    (h : AgreeThrough m P Q) (i : Fin 3) (hj : j ≤ m) : exteriorPlus P i j = exteriorPlus Q i j := by
  simp only [exteriorPlus, h.wPlus j hj, h.x i j hj]

private theorem exteriorMinus_congr {K : Type*} [Ring K] {m j : ℕ} {P Q : TriangleJetCoefficients K}
    (h : AgreeThrough m P Q) (i : Fin 3) (hj : j ≤ m) : exteriorMinus P i j = exteriorMinus Q i j := by
  simp only [exteriorMinus, h.wMinus j hj, h.y i (j - 2) ((Nat.sub_le _ _).trans hj)]

private theorem exteriorForce_congr {K : Type*} [CommRing K] {m j : ℕ} (hj : j ≤ m)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q) {c c' : Fin 3 → ℕ → K}
    (hc : ∀ i l, l ≤ m → c i l = c' i l) (i : Fin 3) : exteriorForce P c j i = exteriorForce Q c' j i :=
  convolution_congr (fun l hl => hc i l (hl.trans hj)) (fun _ hl =>
    cube_congr (fun k hk => h.e i k (hk.trans (hl.trans hj))))

private theorem exteriorMeanForceWith_congr {K : Type*} [CommRing K] (third : K) {m j : ℕ} (hj : j ≤ m)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q) {c c' : Fin 3 → ℕ → K}
    (hc : ∀ i l, l ≤ m → c i l = c' i l) : exteriorMeanForceWith third P c j = exteriorMeanForceWith third Q c' j := by
  simp only [exteriorMeanForceWith, exteriorForce_congr hj h hc]

private theorem centeredExteriorForceWith_congr {K : Type*} [CommRing K] (third : K) {m j : ℕ} (hj : j ≤ m)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q) {c c' : Fin 3 → ℕ → K}
    (hc : ∀ i l, l ≤ m → c i l = c' i l) (i : Fin 3) :
    centeredExteriorForceWith third P c j i = centeredExteriorForceWith third Q c' j i := by
  simp only [centeredExteriorForceWith, exteriorForce_congr hj h hc, exteriorMeanForceWith_congr third hj h hc]

private theorem reciprocalNextWith_congr {K : Type*} [CommRing K] (half : K) {m : ℕ} {s s' r r' : ℕ → K}
    (hs : ∀ j ≤ m + 1, s j = s' j) (hr : ∀ j ≤ m, r j = r' j) :
    reciprocalNextWith half s r m = reciprocalNextWith half s' r' m := by
  simp only [reciprocalNextWith, hs 0 (Nat.zero_le _), hs (m + 1) le_rfl, hr 0 (Nat.zero_le _)]
  have hA : (∑ i ∈ Finset.range m, r (i + 1) * r (m - i)) = ∑ i ∈ Finset.range m, r' (i + 1) * r' (m - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i < m := Finset.mem_range.mp hi
    rw [hr (i + 1) (by omega), hr (m - i) (Nat.sub_le _ _)]
  have hB : (∑ i ∈ Finset.range m, s (i + 1) * powerSeriesConvolutionCoeff r r (m - i)) =
      ∑ i ∈ Finset.range m, s' (i + 1) * powerSeriesConvolutionCoeff r' r' (m - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i < m := Finset.mem_range.mp hi
    rw [hs (i + 1) (by omega), convolution_congr (fun j hj => hr j (hj.trans (Nat.sub_le _ _)))
      (fun j hj => hr j (hj.trans (Nat.sub_le _ _)))]
  rw [hA, hB]

private theorem innerSquare_congr {K : Type*} [CommRing K] {m j : ℕ} (hj : j ≤ m)
    {P Q : TriangleJetCoefficients K} (hx : ∀ i l, l ≤ m → P.x i l = Q.x i l)
    (hy : ∀ i l, l ≤ m → P.y i l = Q.y i l) (i : Fin 3) : innerSquare P i j = innerSquare Q i j := by
  apply convolution_congr
  · intro k hk
    rw [show (fun l => P.x l k) = (fun l => Q.x l k) from funext fun l => hx l k (hk.trans hj)]
  · intro k hk
    rw [show (fun l => P.y l k) = (fun l => Q.y l k) from funext fun l => hy l k (hk.trans hj)]

/-- Compute the next inner reciprocal from certified positions and the
previous reciprocal coefficients. -/
def innerReciprocalStepWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (previous positions : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3) : R :=
  reciprocalNextWith C.half (innerSquare positions i) (previous.r i) m

/-- Compute the next exterior reciprocal from certified positions and
the previous reciprocal coefficients. -/
def exteriorReciprocalStepWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (previous positions : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3) : R :=
  reciprocalNextWith C.half (exteriorSquare positions i) (previous.e i) m

theorem stepWith_reciprocals_of_positions {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P Q : TriangleJetCoefficients R) (m : ℕ) (i : Fin 3)
    (hx : ∀ k j, j ≤ m + 1 → (stepWith C S P m).x k j = Q.x k j)
    (hy : ∀ k j, j ≤ m + 1 → (stepWith C S P m).y k j = Q.y k j)
    (hPlus : ∀ j ≤ m + 1, (stepWith C S P m).wPlus j = Q.wPlus j)
    (hMinus : ∀ j ≤ m + 1, (stepWith C S P m).wMinus j = Q.wMinus j) :
    (stepWith C S P m).r i (m + 1) = innerReciprocalStepWith C P Q m i ∧
      (stepWith C S P m).e i (m + 1) = exteriorReciprocalStepWith C P Q m i := by
  let T := stepPositionsWith C S P m
  have hx' : ∀ k j, j ≤ m + 1 → T.x k j = Q.x k j := hx
  have hy' : ∀ k j, j ≤ m + 1 → T.y k j = Q.y k j := hy
  have hE (j : ℕ) (hj : j ≤ m + 1) : exteriorSquare T i j = exteriorSquare Q i j := by
    apply convolution_congr
    · intro k hk
      simp only [exteriorPlus, show T.wPlus k = Q.wPlus k from hPlus k (hk.trans hj), hx' i k (hk.trans hj)]
    · intro k hk
      simp only [exteriorMinus, show T.wMinus k = Q.wMinus k from hMinus k (hk.trans hj),
        hy' i (k - 2) ((Nat.sub_le _ _).trans (hk.trans hj))]
  simp only [stepWith, setDegree, if_pos rfl, innerReciprocalStepWith, exteriorReciprocalStepWith]
  exact ⟨reciprocalNextWith_congr C.half (fun j hj => innerSquare_congr hj hx' hy' i) (fun _ _ => rfl),
    reciprocalNextWith_congr C.half hE (fun _ _ => rfl)⟩

set_option maxHeartbeats 8900000 in
/-- One degree of the calculator depends only on the previous coefficients
and the fixed resonant data, and preserves agreement at every earlier degree. -/
theorem stepWith_congr {K : Type*} [CommRing K] {m : ℕ} (C : TriangleJetScalars K) (S : TriangleJetSeed K)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q) :
    AgreeThrough (m + 1) (stepWith C S P m) (stepWith C S Q m) := by
  let d := m + 1
  let P' := stepPositionsWith C S P m
  let Q' := stepPositionsWith C S Q m
  have hPlus (i : Fin 3) (j : ℕ) (hj : j ≤ m) : exteriorPlus P i j = exteriorPlus Q i j :=
    exteriorPlus_congr h i hj
  have hMinus (i : Fin 3) (j : ℕ) (hj : j ≤ m) : exteriorMinus P i j = exteriorMinus Q i j :=
    exteriorMinus_congr h i hj
  have hx (i : Fin 3) : ∀ j ≤ d, P'.x i j = Q'.x i j := by
    apply setDegree_agree (h.x i)
    dsimp only [nextPlusWith]
    split_ifs with h2 h4
    · rfl
    · rw [innerForce_congr le_rfl h h.x, centeredExteriorForceWith_congr C.third (by omega) h hPlus]
    · rw [innerForce_congr le_rfl h h.x]
  have hy (i : Fin 3) : ∀ j ≤ d, P'.y i j = Q'.y i j := by
    apply setDegree_agree (h.y i)
    dsimp only [nextMinusWith]
    split_ifs with h2
    · rw [innerForce_congr le_rfl h h.y, centeredExteriorForceWith_congr C.third (by omega) h hMinus]
    · rw [innerForce_congr le_rfl h h.y]
  have hwp : ∀ j ≤ d, P'.wPlus j = Q'.wPlus j := by
    apply setDegree_agree h.wPlus
    dsimp only [nextOuterWith]
    split_ifs with h2 h4
    · rfl
    · rw [exteriorMeanForceWith_congr C.third (by omega) h hPlus]
    · rfl
  have hwm : ∀ j ≤ d, P'.wMinus j = Q'.wMinus j := by
    apply setDegree_agree h.wMinus
    dsimp only [nextOuterWith]
    split_ifs with h2 h4
    · rfl
    · rw [exteriorMeanForceWith_congr C.third (by omega) h hMinus]
    · rfl
  have he (i : Fin 3) (j : ℕ) (hj : j ≤ d) : exteriorSquare P' i j = exteriorSquare Q' i j := by
    apply convolution_congr
    · intro k hk
      simp only [exteriorPlus, hwp k (hk.trans hj), hx i k (hk.trans hj)]
    · intro k hk
      simp only [exteriorMinus, hwm k (hk.trans hj), hy i (k - 2) ((Nat.sub_le _ _).trans (hk.trans hj))]
  refine ⟨hx, hy, hwp, hwm, fun i => ?_, fun i => ?_⟩
  · exact setDegree_agree (h.r i) (reciprocalNextWith_congr C.half (fun j hj => innerSquare_congr hj hx hy i) (h.r i))
  · exact setDegree_agree (h.e i) (reciprocalNextWith_congr C.half (he i) (h.e i))

private theorem exteriorMeanForce_congr {K : Type*} [Field K] {m j : ℕ} (hj : j ≤ m)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q) {c c' : Fin 3 → ℕ → K}
    (hc : ∀ i l, l ≤ m → c i l = c' i l) : exteriorMeanForce P c j = exteriorMeanForce Q c' j := by
  simpa only [exteriorMeanForce, exteriorMeanForceWith, div_eq_mul_inv] using
    exteriorMeanForceWith_congr (3 : K)⁻¹ hj h hc

theorem step_congr {K : Type*} [Field K] {m : ℕ} (S : TriangleJetSeed K)
    {P Q : TriangleJetCoefficients K} (h : AgreeThrough m P Q) :
    AgreeThrough (m + 1) (step S P m) (step S Q m) := by
  simpa only [stepWith_ofField] using stepWith_congr (TriangleJetScalars.ofField K) S h

private theorem agreement_refl {K : Type*} (m : ℕ) (P : TriangleJetCoefficients K) : AgreeThrough m P P := by
  constructor <;> intros <;> rfl

private theorem agreement_symm {K : Type*} {m : ℕ} {P Q : TriangleJetCoefficients K}
    (h : AgreeThrough m P Q) : AgreeThrough m Q P :=
  ⟨fun i j hj => (h.x i j hj).symm, fun i j hj => (h.y i j hj).symm,
    fun j hj => (h.wPlus j hj).symm, fun j hj => (h.wMinus j hj).symm,
    fun i j hj => (h.r i j hj).symm, fun i j hj => (h.e i j hj).symm⟩

private theorem agreement_trans {K : Type*} {m : ℕ} {P Q R : TriangleJetCoefficients K}
    (h : AgreeThrough m P Q) (h' : AgreeThrough m Q R) : AgreeThrough m P R :=
  ⟨fun i j hj => (h.x i j hj).trans (h'.x i j hj), fun i j hj => (h.y i j hj).trans (h'.y i j hj),
    fun j hj => (h.wPlus j hj).trans (h'.wPlus j hj), fun j hj => (h.wMinus j hj).trans (h'.wMinus j hj),
    fun i j hj => (h.r i j hj).trans (h'.r i j hj), fun i j hj => (h.e i j hj).trans (h'.e i j hj)⟩

private theorem agreement_mono {K : Type*} {m n : ℕ} {P Q : TriangleJetCoefficients K}
    (h : AgreeThrough n P Q) (hm : m ≤ n) : AgreeThrough m P Q :=
  ⟨fun i j hj => h.x i j (hj.trans hm), fun i j hj => h.y i j (hj.trans hm),
    fun j hj => h.wPlus j (hj.trans hm), fun j hj => h.wMinus j (hj.trans hm),
    fun i j hj => h.r i j (hj.trans hm), fun i j hj => h.e i j (hj.trans hm)⟩

private theorem stepWith_agrees_earlier {K : Type*} [CommRing K] (C : TriangleJetScalars K) (S : TriangleJetSeed K)
    (P : TriangleJetCoefficients K) (m : ℕ) : AgreeThrough m (stepWith C S P m) P := by
  constructor <;> intros
  all_goals
    rename_i j hj
    have he : j ≠ m + 1 := by omega
    simp only [stepWith, stepPositionsWith, setDegree, if_neg he]

/-- Calculating extra degrees leaves all the earlier coefficients intact. -/
theorem calculateWith_agrees_earlier {K : Type*} [CommRing K] (C : TriangleJetScalars K) (S : TriangleJetSeed K)
    {m n : ℕ} (h : m ≤ n) : AgreeThrough m (calculateWith C S n) (calculateWith C S m) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    exact agreement_refl _ _
  | succ n ih =>
    by_cases he : m = n + 1
    · subst m
      exact agreement_refl _ _
    · have hn : m ≤ n := by omega
      exact agreement_trans (agreement_mono (stepWith_agrees_earlier C S (calculateWith C S n) n) hn) (ih hn)

/-- Both fourth exterior position coefficients depend only on the
constant data. -/
def fourthExteriorPositionWith {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R) : R × R :=
  (-((∑ i, (4 * S.wPlus₀ - S.x₀ i) * S.e₀ i ^ 3) * C.third) * C.plus 4,
    -((∑ i, (4 * S.wMinus₀) * S.e₀ i ^ 3) * C.third) * C.plus 4)

theorem calculateWith_fourthExteriorPosition {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) :
    ((calculateWith C S 4).wPlus 4, (calculateWith C S 4).wMinus 4) = fourthExteriorPositionWith C S := by
  let T := calculateWith C S 3
  have h0 := calculateWith_agrees_earlier C S (m := 0) (n := 3) (by decide)
  have hPlus : T.wPlus 0 = S.wPlus₀ := h0.wPlus 0 le_rfl
  have hMinus : T.wMinus 0 = S.wMinus₀ := h0.wMinus 0 le_rfl
  have hx (i : Fin 3) : T.x i 0 = S.x₀ i := h0.x i 0 le_rfl
  have he (i : Fin 3) : T.e i 0 = S.e₀ i := h0.e i 0 le_rfl
  change ((stepWith C S T 3).wPlus 4, (stepWith C S T 3).wMinus 4) = _
  simp only [stepWith, stepPositionsWith, setDegree, if_pos rfl, nextOuterWith, Nat.reduceAdd, Nat.reduceSub,
    if_neg (by decide : (4 : ℕ) ≠ 2), if_neg (by decide : ¬ (2 : ℕ) ≤ 0), if_true, le_refl,
    exteriorMeanForceWith, exteriorForce, exteriorPlus, exteriorMinus,
    powerSeriesConvolutionCoeff, cubeCoeff, Finset.range_one, Finset.sum_singleton,
    tsub_zero, sub_zero, hPlus, hMinus, hx, he, fourthExteriorPositionWith, pow_succ, pow_zero, one_mul]

theorem calculate_agrees_earlier {K : Type*} [Field K] (S : TriangleJetSeed K)
    {m n : ℕ} (h : m ≤ n) : AgreeThrough m (calculate S n) (calculate S m) := by
  simpa only [calculateWith_ofField] using calculateWith_agrees_earlier (TriangleJetScalars.ofField K) S h

set_option maxHeartbeats 8300000 in
/-- The coefficients needed to solve for the resonant second plus
column are independent of the initially supplied value of that column. -/
theorem change_secondPlus_agrees {K : Type*} [Field K] (S : TriangleJetSeed K) (v : Fin 3 → K) :
    let P := calculate { S with x₂ := v } 4
    let Q := calculate S 4
    (∀ i j, j ≤ 1 → P.x i j = Q.x i j ∧ P.e i j = Q.e i j) ∧
    (∀ i j, j ≤ 2 → P.y i j = Q.y i j) ∧
    (∀ j, j ≤ 2 ∨ j = 4 → P.wPlus j = Q.wPlus j ∧ P.wMinus j = Q.wMinus j) := by
  intro P Q
  let S' := { S with x₂ := v }
  have h0 : calculate S' 0 = calculate S 0 := rfl
  have h1 : calculate S' 1 = calculate S 1 := rfl
  have hYr : (calculate S' 2).y = (calculate S 2).y := by
    change (step S' (calculate S' 1) 1).y = (step S (calculate S 1) 1).y
    rw [h1]
    rfl
  have hWPr : (calculate S' 2).wPlus = (calculate S 2).wPlus := by
    change (step S' (calculate S' 1) 1).wPlus = (step S (calculate S 1) 1).wPlus
    rw [h1]
    rfl
  have hWMr : (calculate S' 2).wMinus = (calculate S 2).wMinus := by
    change (step S' (calculate S' 1) 1).wMinus = (step S (calculate S 1) 1).wMinus
    rw [h1]
    rfl
  have hP₁ : AgreeThrough 1 P (calculate S' 1) := calculate_agrees_earlier S' (by decide)
  have hQ₁ : AgreeThrough 1 Q (calculate S 1) := calculate_agrees_earlier S (by decide)
  have hP₂ : AgreeThrough 2 P (calculate S' 2) := calculate_agrees_earlier S' (by decide)
  have hQ₂ : AgreeThrough 2 Q (calculate S 2) := calculate_agrees_earlier S (by decide)
  let A := calculate S' 3
  let B := calculate S 3
  have hA : AgreeThrough 0 A (calculate S' 0) := calculate_agrees_earlier S' (by decide)
  have hB : AgreeThrough 0 B (calculate S 0) := calculate_agrees_earlier S (by decide)
  rw [h0] at hA
  have hAB : AgreeThrough 0 A B := agreement_trans hA (agreement_symm hB)
  have hW₄ (c c' : Fin 3 → ℕ → K) (hC : ∀ i j, j ≤ 0 → c i j = c' i j) (a b : K) :
      nextOuter A c a 3 = nextOuter B c' b 3 := by
    change -(4 * exteriorMeanForce A c 0) / ((4 : K) * (4 - 2)) =
      -(4 * exteriorMeanForce B c' 0) / ((4 : K) * (4 - 2))
    rw [exteriorMeanForce_congr (by decide : 0 ≤ 0) hAB hC]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj
    constructor
    · rw [hP₁.x i j hj, hQ₁.x i j hj, h1]
    · rw [hP₁.e i j hj, hQ₁.e i j hj, h1]
  · intro i j hj
    rw [hP₂.y i j hj, hQ₂.y i j hj, hYr]
  · intro j hj
    rcases hj with h | rfl
    · constructor
      · rw [hP₂.wPlus j h, hQ₂.wPlus j h, hWPr]
      · rw [hP₂.wMinus j h, hQ₂.wMinus j h, hWMr]
    · constructor
      · exact hW₄ (exteriorPlus A) (exteriorPlus B) (fun i _ ht => exteriorPlus_congr hAB i ht) S'.wPlus₂ S.wPlus₂
      · exact hW₄ (exteriorMinus A) (exteriorMinus B) (fun i _ ht => exteriorMinus_congr hAB i ht) S'.wMinus₂ S.wMinus₂

open PowerSeries

/-- Read the actual coefficients and signed reciprocal coefficients from power series. -/
noncomputable def ofPowerSeries {K : Type*} [Field K] (u e : Fin 3 → K⟦X⟧ˣ)
    (x y : Fin 3 → K⟦X⟧) (wPlus wMinus : K⟦X⟧) : TriangleJetCoefficients K where
  x i j := coeff K j (x i)
  y i j := coeff K j (y i)
  wPlus j := coeff K j wPlus
  wMinus j := coeff K j wMinus
  r i j := coeff K j (↑(u i)⁻¹ : K⟦X⟧)
  e i j := coeff K j (↑(e i)⁻¹ : K⟦X⟧)

/-- Read precisely the entries prescribed before running the recurrence. -/
def seed {K : Type*} (P : TriangleJetCoefficients K) : TriangleJetSeed K where
  x₀ i := P.x i 0
  y₀ i := P.y i 0
  wPlus₀ := P.wPlus 0
  wMinus₀ := P.wMinus 0
  r₀ i := P.r i 0
  e₀ i := P.e i 0
  x₂ i := P.x i 2
  wPlus₂ := P.wPlus 2
  wMinus₂ := P.wMinus 2

private theorem ofSeed_seed_agrees {K : Type*} [Zero K] (P : TriangleJetCoefficients K) :
    AgreeThrough 0 (ofSeed P.seed) P := by
  constructor <;> intros
  all_goals
    rename_i j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rfl

private theorem setDegree_self {K : Type*} (f : ℕ → K) (j : ℕ) :
    setDegree f j (f j) = f := by
  funext i
  by_cases hi : i = j
  · subst i; exact if_pos rfl
  · exact if_neg hi

section CoefficientFormulas

variable {K : Type*} [Field K] (u e : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧) (wPlus wMinus : K⟦X⟧)

local notation "T" => ofPowerSeries u e x y wPlus wMinus

private theorem innerForce_ofPowerSeries (p : Fin 3 → K⟦X⟧) (j : ℕ) (i : Fin 3) :
    innerForce T (fun l k => coeff K k (p l)) j i = coeff K j (triangleLiftedForce u p i) := by
  rw [triangleLiftedForce, triangle_weighted_force_coeff_convolution]
  apply Finset.sum_congr rfl
  intro k _
  have h : (fun l => cubeCoeff ((T).r l) (j - k)) =
      fun l => coeff K (j - k) ((↑(u l)⁻¹ : K⟦X⟧) ^ 3) :=
    funext fun l => (powerSeries_coeff_cube_eq_convolution (↑(u l)⁻¹ : K⟦X⟧) (j - k)).symm
  rw [h]

private theorem exteriorPlus_ofPowerSeries (i : Fin 3) (j : ℕ) :
    exteriorPlus T i j = coeff K j (4 * wPlus - x i) := by
  change 4 * coeff K j wPlus - coeff K j (x i) = _
  rw [map_sub, show (4 : K⟦X⟧) = C K 4 from (map_ofNat (C K) 4).symm, coeff_C_mul]

private theorem exteriorMinus_ofPowerSeries (i : Fin 3) (j : ℕ) :
    exteriorMinus T i j = coeff K j (4 * wMinus - (PowerSeries.X : K⟦X⟧) ^ 2 * y i) := by
  change 4 * coeff K j wMinus - (if 2 ≤ j then coeff K (j - 2) (y i) else 0) = _
  rw [map_sub, show (4 : K⟦X⟧) = C K 4 from (map_ofNat (C K) 4).symm, coeff_C_mul, coeff_X_pow_mul']

private theorem exteriorForce_ofPowerSeries (c : Fin 3 → K⟦X⟧) (j : ℕ) (i : Fin 3) :
    exteriorForce T (fun l k => coeff K k (c l)) j i =
      coeff K j (c i * (↑(e i)⁻¹ : K⟦X⟧) ^ 3) := by
  rw [powerSeries_coeff_eq_convolution]
  have h : (fun k => coeff K k ((↑(e i)⁻¹ : K⟦X⟧) ^ 3)) = cubeCoeff ((T).e i) :=
    funext (powerSeries_coeff_cube_eq_convolution (↑(e i)⁻¹ : K⟦X⟧))
  rw [h]
  rfl

private theorem exteriorMeanForce_ofPowerSeries {k : Type*} [Field k] [Algebra k K]
    (c : Fin 3 → K⟦X⟧) (j : ℕ) :
    exteriorMeanForce T (fun l d => coeff K d (c l)) j =
      coeff K j (algebraMap k K⟦X⟧ (3 : k)⁻¹ * (∑ i, c i * (↑(e i)⁻¹ : K⟦X⟧) ^ 3)) := by
  rw [PowerSeries.algebraMap_apply, map_inv₀, map_ofNat, coeff_C_mul, map_sum]
  simp only [exteriorMeanForce, exteriorForce_ofPowerSeries]
  rw [div_eq_mul_inv, mul_comm]

private theorem centeredExteriorForce_ofPowerSeries {k : Type*} [Field k] [Algebra k K]
    (c : Fin 3 → K⟦X⟧) (j : ℕ) (i : Fin 3) :
    centeredExteriorForce T (fun l d => coeff K d (c l)) j i =
      coeff K j (triangleCenteredExteriorForce (k := k) e c i) := by
  simp only [centeredExteriorForce, triangleCenteredExteriorForce, map_sub,
    exteriorForce_ofPowerSeries, exteriorMeanForce_ofPowerSeries (k := k)]

private theorem innerSquare_ofPowerSeries (i : Fin 3) (j : ℕ) :
    innerSquare T i j = coeff K j (triangleEdgeProduct x y i) := by
  rw [triangle_edge_product_eq_circular_differences, powerSeries_coeff_eq_convolution]
  have h (p : Fin 3 → K⟦X⟧) (d : ℕ) :
      coeff K d (triangleCircularDifferences p i) = triangleCircularDifferences (fun l => coeff K d (p l)) i :=
    map_triangle_circular_differences (coeff K d).toAddMonoidHom p i
  simp only [innerSquare, ofPowerSeries, h]

private theorem exteriorSquare_ofPowerSeries (i : Fin 3) (j : ℕ) :
    exteriorSquare T i j = coeff K j ((4 * wPlus - x i) * (4 * wMinus - (PowerSeries.X : K⟦X⟧) ^ 2 * y i)) := by
  rw [powerSeries_coeff_eq_convolution]
  apply convolution_congr
  · intro k _
    exact exteriorPlus_ofPowerSeries u e x y wPlus wMinus i k
  · intro k _
    exact exteriorMinus_ofPowerSeries u e x y wPlus wMinus i k

end CoefficientFormulas

open FiniteLaurentNewtonianSystem

set_option maxRecDepth 5300 in
set_option maxHeartbeats 19400000 in
/-- Exact normalized Newtonian coefficients already satisfy one step
of the recurrence, including both signed reciprocal updates. -/
theorem ofPowerSeries_step_eq {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (I J U : k) (m : ℕ) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let Q := ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus
      step Q.seed Q m = Q := by
  intro t D S P hn Q
  let A := K⟦X⟧
  let d := m + 1
  let cPlus (i : Fin 3) := 4 * P.wPlus - P.x i
  let cMinus (i : Fin 3) := 4 * P.wMinus - (PowerSeries.X : A) ^ 2 * P.y i
  let G (c : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ * (∑ i, c i * (↑(P.e i)⁻¹ : A) ^ 3))
  have hd : d ≠ 0 := Nat.succ_ne_zero m
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hPred : d - 1 = m := by dsimp only [d]; omega
  have hPlus : exteriorPlus Q = fun i j => coeff K j (cPlus i) :=
    funext fun i => funext (exteriorPlus_ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus i)
  have hMinus : exteriorMinus Q = fun i j => coeff K j (cMinus i) :=
    funext fun i => funext (exteriorMinus_ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus i)
  have hExtP (i : Fin 3) (j : ℕ) : centeredExteriorForce Q (exteriorPlus Q) j i =
      coeff K j (triangleCenteredExteriorForce (k := k) P.e cPlus i) := by
    rw [hPlus, centeredExteriorForce_ofPowerSeries (k := k)]
  have hExtM (i : Fin 3) (j : ℕ) : centeredExteriorForce Q (exteriorMinus Q) j i =
      coeff K j (triangleCenteredExteriorForce (k := k) P.e cMinus i) := by
    rw [hMinus, centeredExteriorForce_ofPowerSeries (k := k)]
  have hIntP (i : Fin 3) (j : ℕ) : innerForce Q Q.x j i = coeff K j (triangleLiftedForce P.u P.x i) :=
    innerForce_ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus P.x j i
  have hIntM (i : Fin 3) (j : ℕ) : innerForce Q Q.y j i = coeff K j (triangleLiftedForce P.u P.y i) :=
    innerForce_ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus P.y j i
  have hDenom (h : d ≠ 2) : (d : K) * ((d : K) - 2) ≠ 0 := by
    apply mul_ne_zero hd' (sub_ne_zero.mpr ?_)
    intro he
    apply h
    apply Nat.cast_injective (R := K)
    exact he
  have hJet := CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn
  have hX (i : Fin 3) : nextPlus Q.seed Q m i = Q.x i d := by
    unfold nextPlus
    change (if d = 2 then Q.x i 2 else
      4 * (innerForce Q Q.x m i + (if 4 ≤ d then centeredExteriorForce Q (exteriorPlus Q) (d - 4) i else 0)) /
        ((d : K) * ((d : K) - 2))) = Q.x i d
    by_cases h2 : d = 2
    · rw [if_pos h2, ← h2]
    · rw [if_neg h2, hIntP, hExtP]
      apply (div_eq_iff (hDenom h2)).mpr
      have h := hJet.1 i d (Nat.pos_of_ne_zero hd)
      rw [hPred] at h
      change _ = coeff K d (P.x i) * _
      linear_combination -4 * h
  have hY (i : Fin 3) : nextMinus Q m i = Q.y i d := by
    change 4 * (innerForce Q Q.y m i + (if 2 ≤ d then centeredExteriorForce Q (exteriorMinus Q) (d - 2) i else 0)) /
      (((d : K) + 2) * (d : K)) = Q.y i d
    have he : (d : K) + 2 ≠ 0 := by
      rw [show (2 : K) = ((2 : ℕ) : K) from rfl, ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hIntM, hExtM]
    apply (div_eq_iff (mul_ne_zero he hd')).mpr
    have h := hJet.2.1 i d (Nat.pos_of_ne_zero hd)
    rw [hPred] at h
    change _ = coeff K d (P.y i) * _
    linear_combination -4 * h
  have hOuter (c : Fin 3 → A) (v : A) (C : Fin 3 → ℕ → K) (hc : C = fun i j => coeff K j (c i))
      (h : (1 / 2 : K) ^ 2 * (d : K) * ((d : K) - 2) * coeff K d v =
        if 4 ≤ d then coeff K (d - 4) (G c) else 0) :
      nextOuter Q C (coeff K 2 v) m = coeff K d v := by
    unfold nextOuter
    change (if d = 2 then coeff K 2 v else
      if 4 ≤ d then -(4 * exteriorMeanForce Q C (d - 4)) / ((d : K) * ((d : K) - 2)) else 0) = coeff K d v
    split_ifs with h2 h4
    · rw [← h2]
    · apply (div_eq_iff (hDenom h2)).mpr
      have hG : coeff K (d - 4) (G c) = -exteriorMeanForce Q C (d - 4) := by
        dsimp only [G]
        rw [map_neg, hc, exteriorMeanForce_ofPowerSeries (k := k)]
      rw [if_pos h4, hG] at h
      linear_combination -4 * h
    · rw [if_neg h4] at h
      have he : (1 / 2 : K) ^ 2 * (d : K) * ((d : K) - 2) ≠ 0 := by
        rw [mul_assoc]
        exact mul_ne_zero (pow_ne_zero 2 (by norm_num)) (hDenom h2)
      exact ((mul_eq_zero.mp h).resolve_left he).symm
  have hWPlus : nextOuter Q (exteriorPlus Q) (Q.seed.wPlus₂) m = Q.wPlus d :=
    hOuter cPlus P.wPlus (exteriorPlus Q) hPlus (hJet.2.2.1 d)
  have hWMinus : nextOuter Q (exteriorMinus Q) (Q.seed.wMinus₂) m = Q.wMinus d :=
    hOuter cMinus P.wMinus (exteriorMinus Q) hMinus (hJet.2.2.2.1 d)
  have hPositions : stepPositions Q.seed Q m = Q := by
    simp only [stepPositions, hX, hY, hWPlus, hWMinus, d, setDegree_self]
  have hInner (i : Fin 3) : reciprocalNext (innerSquare Q i) (Q.r i) m = Q.r i d := by
    have h := powerSeries_inverse_square_root_coeff_polynomial ((P.u i : A) ^ 2) (↑(P.u i)⁻¹ : A)
      (signed_unit_mul_inverse_square (P.u i) _ rfl) m
    have hSq : (fun j => coeff K j ((P.u i : A) ^ 2)) = innerSquare Q i := by
      funext j
      rw [P.inner_square i]
      exact (innerSquare_ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus i j).symm
    change Q.r i d = reciprocalNext (fun j => coeff K j ((P.u i : A) ^ 2)) (Q.r i) m at h
    rw [hSq] at h
    exact h.symm
  have hExterior (i : Fin 3) : reciprocalNext (exteriorSquare Q i) (Q.e i) m = Q.e i d := by
    have h := powerSeries_inverse_square_root_coeff_polynomial ((P.e i : A) ^ 2) (↑(P.e i)⁻¹ : A)
      (signed_unit_mul_inverse_square (P.e i) _ rfl) m
    have heSq : (P.e i : A) ^ 2 = cPlus i * cMinus i := by
      have he := P.outer_square i
      rw [hn] at he
      exact he
    have hSq : (fun j => coeff K j ((P.e i : A) ^ 2)) = exteriorSquare Q i := by
      funext j
      rw [heSq]
      exact (exteriorSquare_ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus i j).symm
    change Q.e i d = reciprocalNext (fun j => coeff K j ((P.e i : A) ^ 2)) (Q.e i) m at h
    rw [hSq] at h
    exact h.symm
  simp only [step, hPositions, hInner, hExterior, d, setDegree_self]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 8900000 in
/-- The executable triangular recurrence reproduces every coefficient
of the exact normalized Newtonian data through its requested order. -/
theorem calculate_agrees_ofPowerSeries {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let Q := ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus
      ∀ m, AgreeThrough m (calculate Q.seed m) Q := by
  intro t D S P hn Q m
  induction m with
  | zero => exact ofSeed_seed_agrees Q
  | succ m hm =>
    have h := step_congr Q.seed hm
    have hQ : step Q.seed Q m = Q := ofPowerSeries_step_eq I J U m S P hn
    rw [hQ] at h
    exact h

/-- Every positive potential coefficient computed from an exact
normalized triangular seed vanishes. -/
theorem calculate_potentialCoeff_eq_zero {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (I J U : k) (j : ℕ) (hj : 0 < j) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let Q := ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus
      potentialCoeff (calculate Q.seed (j + 1)) j = 0 := by
  intro t D S P hn Q
  let T := calculate Q.seed (j + 1)
  have h : AgreeThrough (j + 1) T Q := calculate_agrees_ofPowerSeries I J U S P hn (j + 1)
  have hI : (∑ i, T.r i (j + 1)) = ∑ i, Q.r i (j + 1) :=
    Finset.sum_congr rfl (fun i _ => h.r i (j + 1) le_rfl)
  have hE : (∑ i, T.e i j) = ∑ i, Q.e i j :=
    Finset.sum_congr rfl (fun i _ => h.e i j (Nat.le_succ j))
  change (∑ i, T.r i (j + 1)) + (∑ i, T.e i j) = 0
  rw [hI, hE]
  exact (CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn).2.2.2.2.2 j hj


/-- One row of the recurrence evaluated on a supplied coefficient table.
The reciprocal equations use the supplied positions, including the new degree. -/
structure LocalTerms (R : Type*) where
  x : Fin 3 → R
  y : Fin 3 → R
  wPlus : R
  wMinus : R
  r : Fin 3 → R
  e : Fin 3 → R

def localTerms {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) (m : ℕ) : LocalTerms R where
  x := nextPlusWith C S P m
  y := nextMinusWith C P m
  wPlus := nextOuterWith C P (exteriorPlus P) S.wPlus₂ m
  wMinus := nextOuterWith C P (exteriorMinus P) S.wMinus₂ m
  r i := reciprocalNextWith C.half (innerSquare P i) (P.r i) m
  e i := reciprocalNextWith C.half (exteriorSquare P i) (P.e i) m

theorem stepWith_eq_of_localTerms {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) (m : ℕ)
    (hx : ∀ i, (localTerms C S P m).x i = P.x i (m+1))
    (hy : ∀ i, (localTerms C S P m).y i = P.y i (m+1))
    (hp : (localTerms C S P m).wPlus = P.wPlus (m+1))
    (hm : (localTerms C S P m).wMinus = P.wMinus (m+1))
    (hr : ∀ i, (localTerms C S P m).r i = P.r i (m+1))
    (he : ∀ i, (localTerms C S P m).e i = P.e i (m+1)) :
    stepWith C S P m = P := by
  dsimp only [localTerms] at hx hy hp hm hr he
  have hpos : stepPositionsWith C S P m = P := by
    simp only [stepPositionsWith,hx,hy,hp,hm,setDegree_self]
  simp only [stepWith,hpos,hr,he,setDegree_self]


/-- The potential uses the new inner reciprocals and the previous exterior
reciprocals. The new outer positions and outer reciprocals are unnecessary. -/
theorem stepWith_potential_of_innerTerms {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) (j : ℕ)
    (hx : ∀ i, (localTerms C S P j).x i = P.x i (j+1))
    (hy : ∀ i, (localTerms C S P j).y i = P.y i (j+1))
    (hr : ∀ i, (localTerms C S P j).r i = P.r i (j+1)) :
    (stepWith C S P j).potentialCoeff j = P.potentialCoeff j := by
  dsimp only [localTerms] at hx hy hr
  let Q := stepPositionsWith C S P j
  have qx : Q.x = P.x := by simp only [Q,stepPositionsWith,hx,setDegree_self]
  have qy : Q.y = P.y := by simp only [Q,stepPositionsWith,hy,setDegree_self]
  have sq (i : Fin 3) : innerSquare Q i = innerSquare P i := by simp only [innerSquare,qx,qy]
  have ri (i : Fin 3) : (stepWith C S P j).r i (j+1) = P.r i (j+1) := by
    change (if j+1=j+1 then reciprocalNextWith C.half (innerSquare Q i) (P.r i) j else P.r i (j+1)) = _
    rw [if_pos rfl,sq,hr]
  have ei (i : Fin 3) : (stepWith C S P j).e i j = P.e i j := by simp [stepWith,setDegree]
  simp only [potentialCoeff,ri,ei]

end TriangleJetCoefficients

end SaariVerification
