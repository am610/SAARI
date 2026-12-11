import SaariVerification.FiniteTriangleJetCalculator
import SaariVerification.FiniteTriangleSecondPlusSeed
import SaariVerification.FiniteTriangleExteriorSeed

namespace SaariVerification

open PowerSeries
open scoped BigOperators PowerSeries LaurentSeries

namespace TriangleJetSeed

private def recoveryInertia {K : Type*} [CommRing K] (T : TriangleJetCoefficients K) : K :=
  let outerMoment := T.wPlus 0 * T.wMinus 4 + T.wPlus 2 * T.wMinus 2 + T.wPlus 4 * T.wMinus 0
  Neg.neg (12 * outerMoment + (∑ i, (T.x i 0 * T.y i 2 + T.x i 1 * T.y i 1)))

private def recoveryPotentialWith {K : Type*} [CommRing K] (half threeEighths : K)
    (r : Fin 3 → K) (T : TriangleJetCoefficients K) : K :=
  let dx (i : Fin 3) (j : ℕ) := triangleCircularDifferences (fun l => T.x l j) i
  let dy (i : Fin 3) (j : ℕ) := triangleCircularDifferences (fun l => T.y l j) i
  let b₁ (i : Fin 3) := dx i 0 * dy i 1 + dx i 1 * dy i 0
  let b₂ (i : Fin 3) := dx i 0 * dy i 2 + dx i 1 * dy i 1
  let R (i : Fin 3) := -half * r i ^ 3 * b₂ i + threeEighths * r i ^ 5 * b₁ i ^ 2
  Neg.neg (2 * ((∑ i, R i) + (∑ i, T.e i 1)))

private def recoveryPotential {K : Type*} [Field K] (r : Fin 3 → K) (T : TriangleJetCoefficients K) : K :=
  recoveryPotentialWith (1 / 2) (3 / 8) r T

def secondPlusDeterminant {K : Type*} [CommRing K] (y r : Fin 3 → K) : K :=
  let F := triangleWeightedForce (fun i => r i ^ 3) y
  (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2)

private def solveSecondPlusWith {K : Type*} [CommRing K]
    (dInv : K) (y F : Fin 3 → K) (b c : K) : Fin 3 → K :=
  let u := y 0 - y 2
  let v := y 1 - y 2
  let w := F 0 - F 2
  let z := F 1 - F 2
  let x₀ := (b * z - v * c) * dInv
  let x₁ := (u * c - b * w) * dInv
  ![x₀, x₁, -x₀ - x₁]

private def solveSecondPlus {K : Type*} [Field K] (y F : Fin 3 → K) (b c : K) : Fin 3 → K :=
  let u := y 0 - y 2
  let v := y 1 - y 2
  let w := F 0 - F 2
  let z := F 1 - F 2
  let d := u * z - v * w
  let x₀ := (b * z - v * c) / d
  let x₁ := (u * c - b * w) / d
  ![x₀, x₁, -x₀ - x₁]

/-- Solve the degree-two plus column from the two conserved pairings.
The input degree-two plus column is ignored in this computation. -/
def recoverSecondPlus {K : Type*} [Field K] (S : TriangleJetSeed K) : Fin 3 → K :=
  let T := TriangleJetCoefficients.calculate { S with x₂ := fun _ => 0 } 4
  solveSecondPlus S.y₀ (triangleWeightedForce (fun i => S.r₀ i ^ 3) S.y₀)
    (recoveryInertia T) (recoveryPotential S.r₀ T)

/-- Initialize all resonant coefficients from the exterior center,
its signed reciprocal lengths, and the normalized angular value. -/
def ofExterior {K : Type*} [Field K] (x y r e : Fin 3 → K) (a b ℓ : K) : TriangleJetSeed K :=
  let B := ∑ i, x i * y i
  let S : TriangleJetSeed K :=
    { x₀ := x
      y₀ := y
      wPlus₀ := a / 4
      wMinus₀ := b / 4
      r₀ := r
      e₀ := e
      x₂ := fun _ => 0
      wPlus₂ := ℓ / (3 * b)
      wMinus₂ := (-ℓ - B) / (3 * a) }
  { S with x₂ := S.recoverSecondPlus }

def recoverSecondPlusFromCoefficients {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (dInv : R) (S : TriangleJetSeed R) (T : TriangleJetCoefficients R) : Fin 3 → R :=
  solveSecondPlusWith dInv S.y₀ (triangleWeightedForce (fun i => S.r₀ i ^ 3) S.y₀)
    (recoveryInertia T) (recoveryPotentialWith C.half C.threeEighths S.r₀ T)

/-- Recover the resonant plus coefficient in a coefficient ring with the
inverse of the constant pairing determinant supplied. -/
def recoverSecondPlusWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (dInv : R) (S : TriangleJetSeed R) : Fin 3 → R :=
  S.recoverSecondPlusFromCoefficients C dInv (TriangleJetCoefficients.calculateWith C { S with x₂ := fun _ => 0 } 4)

/-- The exterior seed before solving for the resonant second plus column. -/
def exteriorInitialWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv : R) : TriangleJetSeed R :=
  let B := ∑ i, x i * y i
  { x₀ := x
    y₀ := y
    wPlus₀ := a * C.quarter
    wMinus₀ := b * C.quarter
    r₀ := r
    e₀ := e
    x₂ := fun _ => 0
    wPlus₂ := ℓ * (C.third * bInv)
    wMinus₂ := (-ℓ - B) * (C.third * aInv) }

/-- The exterior seed as a ring calculation. All required inverses are parameters. -/
def ofExteriorWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) : TriangleJetSeed R :=
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  { S with x₂ := S.recoverSecondPlusWith C dInv }

-- These are the entries read by the inertia and potential pairings.
private def recoveryRowsWith {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) : TriangleJetCoefficients R :=
  let x₁ := TriangleJetCoefficients.firstPositionWith S.r₀ S.x₀ (C.plus 1)
  let y₁ := TriangleJetCoefficients.firstPositionWith S.r₀ S.y₀ (C.minus 1)
  let y₂ := TriangleJetCoefficients.secondMinusPositionWith C S
  let e₁ := TriangleJetCoefficients.firstExteriorReciprocalWith C S
  let w₄ := TriangleJetCoefficients.fourthExteriorPositionWith C S
  { x := fun i j => if j = 0 then S.x₀ i else if j = 1 then x₁ i else 0
    y := fun i j => if j = 0 then S.y₀ i else if j = 1 then y₁ i else if j = 2 then y₂ i else 0
    wPlus := fun j => if j = 0 then S.wPlus₀ else if j = 2 then S.wPlus₂ else if j = 4 then w₄.1 else 0
    wMinus := fun j => if j = 0 then S.wMinus₀ else if j = 2 then S.wMinus₂ else if j = 4 then w₄.2 else 0
    r := fun _ _ => 0
    e := fun i j => if j = 1 then e₁ i else 0 }

/-- Initialize the second plus column using the explicit low-order rows. -/
def ofExteriorWithExplicitPrefix {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) : TriangleJetSeed R :=
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv (recoveryRowsWith C S) }

private theorem recoveryRowsWith_pairings {R : Type*} [CommRing R]
    (C : TriangleJetScalars R) (S₀ : TriangleJetSeed R) :
    let Q := TriangleJetCoefficients.calculateWith C S₀ 4
    let T := recoveryRowsWith C S₀
    recoveryInertia Q = recoveryInertia T ∧
      recoveryPotentialWith C.half C.threeEighths S₀.r₀ Q =
        recoveryPotentialWith C.half C.threeEighths S₀.r₀ T := by
  let Q := TriangleJetCoefficients.calculateWith C S₀ 4
  let T := recoveryRowsWith C S₀
  have h0 := TriangleJetCoefficients.calculateWith_agrees_earlier C S₀ (m := 0) (n := 4) (by decide)
  have h1 := TriangleJetCoefficients.calculateWith_agrees_earlier C S₀ (m := 1) (n := 4) (by decide)
  have h2 := TriangleJetCoefficients.calculateWith_agrees_earlier C S₀ (m := 2) (n := 4) (by decide)
  have hx0 (i : Fin 3) : Q.x i 0 = T.x i 0 := h0.x i 0 le_rfl
  have hy0 (i : Fin 3) : Q.y i 0 = T.y i 0 := h0.y i 0 le_rfl
  have hx1 (i : Fin 3) : Q.x i 1 = T.x i 1 :=
    (h1.x i 1 le_rfl).trans (TriangleJetCoefficients.calculateWith_firstPlus C S₀ i)
  have hy1 (i : Fin 3) : Q.y i 1 = T.y i 1 :=
    (h1.y i 1 le_rfl).trans (TriangleJetCoefficients.calculateWith_firstMinus C S₀ i)
  have hy2 (i : Fin 3) : Q.y i 2 = T.y i 2 :=
    (h2.y i 2 le_rfl).trans (TriangleJetCoefficients.calculateWith_secondMinus C S₀ i)
  have he1 (i : Fin 3) : Q.e i 1 = T.e i 1 :=
    (h1.e i 1 le_rfl).trans (TriangleJetCoefficients.calculateWith_firstExteriorReciprocal C S₀ i)
  have wp0 : Q.wPlus 0 = T.wPlus 0 := h0.wPlus 0 le_rfl
  have wm0 : Q.wMinus 0 = T.wMinus 0 := h0.wMinus 0 le_rfl
  have wp2 : Q.wPlus 2 = T.wPlus 2 := h2.wPlus 2 le_rfl
  have wm2 : Q.wMinus 2 = T.wMinus 2 := h2.wMinus 2 le_rfl
  have h4 := TriangleJetCoefficients.calculateWith_fourthExteriorPosition C S₀
  have wp4 : Q.wPlus 4 = T.wPlus 4 := congrArg Prod.fst h4
  have wm4 : Q.wMinus 4 = T.wMinus 4 := congrArg Prod.snd h4
  change recoveryInertia Q = recoveryInertia T ∧
    recoveryPotentialWith C.half C.threeEighths S₀.r₀ Q =
      recoveryPotentialWith C.half C.threeEighths S₀.r₀ T
  constructor
  · simp only [recoveryInertia, hx0, hx1, hy1, hy2, wp0, wm0, wp2, wm2, wp4, wm4]
  · simp only [recoveryPotentialWith, hx0, hy0, hx1, hy1, hy2, he1]

private theorem recoverSecondPlusWith_eq_recoveryRowsWith {R : Type*} [CommRing R]
    (C : TriangleJetScalars R) (S : TriangleJetSeed R) (dInv : R) :
    S.recoverSecondPlusWith C dInv = S.recoverSecondPlusFromCoefficients C dInv (recoveryRowsWith C S) := by
  let S₀ := { S with x₂ := fun _ => 0 }
  let Q := TriangleJetCoefficients.calculateWith C S₀ 4
  let T := recoveryRowsWith C S₀
  have h := recoveryRowsWith_pairings C S₀
  have hI : recoveryInertia Q = recoveryInertia T := h.1
  have hP : recoveryPotentialWith C.half C.threeEighths S.r₀ Q =
      recoveryPotentialWith C.half C.threeEighths S.r₀ T := h.2
  change S.recoverSecondPlusFromCoefficients C dInv Q = S.recoverSecondPlusFromCoefficients C dInv T
  rw [recoverSecondPlusFromCoefficients, recoverSecondPlusFromCoefficients, hI, hP]


def inertiaRecoveryValue {R : Type*} [CommRing R] (T : TriangleJetCoefficients R) : R := recoveryInertia T

def potentialRecoveryValue {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (T : TriangleJetCoefficients R) : R :=
  recoveryPotentialWith C.half C.threeEighths S.r₀ T

def recoverFromPairings {R : Type*} [CommRing R] (S : TriangleJetSeed R) (d b c : R) : Fin 3 → R :=
  solveSecondPlusWith d S.y₀ (triangleWeightedForce (fun i => S.r₀ i ^ 3) S.y₀) b c

/-- A centered column with both prescribed pairings is the recovered column
whenever the supplied determinant inverse is exact. -/
theorem recoverFromPairings_of_checked_values {R : Type*} [CommRing R]
    (S : TriangleJetSeed R) (d b c : R) (x : Fin 3 → R)
    (hd : secondPlusDeterminant S.y₀ S.r₀ * d = 1)
    (hx : x 2 = -x 0 - x 1)
    (hb : ∑ i, S.y₀ i * x i = b)
    (hc : ∑ i, triangleWeightedForce (fun j => S.r₀ j ^ 3) S.y₀ i * x i = c) :
    recoverFromPairings S d b c = x := by
  let y := S.y₀
  let F := triangleWeightedForce (fun j => S.r₀ j ^ 3) y
  let D := (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2)
  change D * d = 1 at hd
  change ∑ i, y i * x i = b at hb
  change ∑ i, F i * x i = c at hc
  rw [Fin.sum_univ_three,hx] at hb hc
  have p : (b * (F 1 - F 2) - (y 1 - y 2) * c) * d = x 0 := by
    rw [← hb,← hc]
    calc
      _ = x 0 * (D * d) := by dsimp only [D]; ring
      _ = _ := by rw [hd,mul_one]
  have q : ((y 0 - y 2) * c - b * (F 0 - F 2)) * d = x 1 := by
    rw [← hb,← hc]
    calc
      _ = x 1 * (D * d) := by dsimp only [D]; ring
      _ = _ := by rw [hd,mul_one]
  funext i
  fin_cases i
  · exact p
  · exact q
  · change -((b * (F 1 - F 2) - (y 1 - y 2) * c) * d) -
        (((y 0 - y 2) * c - b * (F 0 - F 2)) * d) = x 2
    rw [p,q,hx]

theorem recoverFromPairings_eq {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (d : R) (T : TriangleJetCoefficients R) :
    recoverSecondPlusFromCoefficients C d S T =
      recoverFromPairings S d (inertiaRecoveryValue T) (potentialRecoveryValue C S T) := rfl

/-- Insert the two fourth-order exterior positions used in the inertia pairing. -/
def withFourthPositions {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (P : TriangleJetCoefficients R) : TriangleJetCoefficients R :=
  let w := TriangleJetCoefficients.fourthExteriorPositionWith C S
  { P with
    wPlus := fun j => if j=4 then w.1 else P.wPlus j
    wMinus := fun j => if j=4 then w.2 else P.wMinus j }

/-- The resonance uses the checked first row, second minus position, and
the two second exterior positions. These entries do not require the second plus position. -/
theorem recoverSecondPlusWith_of_prefix_terms {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (d : R) (P : TriangleJetCoefficients R)
    (h : TriangleJetCoefficients.AgreeThrough 1 P (TriangleJetCoefficients.calculateWith C S 1))
    (hy : ∀ i, (TriangleJetCoefficients.localTerms C S P 1).y i = P.y i 2)
    (hp : (TriangleJetCoefficients.localTerms C S P 1).wPlus = P.wPlus 2)
    (hm : (TriangleJetCoefficients.localTerms C S P 1).wMinus = P.wMinus 2) :
    S.recoverSecondPlusWith C d = S.recoverSecondPlusFromCoefficients C d (withFourthPositions C S P) := by
  have h0 := TriangleJetCoefficients.calculateWith_agrees_earlier C S (m := 0) (n := 1) (by decide)
  have hx0 (i : Fin 3) : P.x i 0 = S.x₀ i := (h.x i 0 (by decide)).trans (h0.x i 0 le_rfl)
  have hy0 (i : Fin 3) : P.y i 0 = S.y₀ i := (h.y i 0 (by decide)).trans (h0.y i 0 le_rfl)
  have wp0 : P.wPlus 0 = S.wPlus₀ := (h.wPlus 0 (by decide)).trans (h0.wPlus 0 le_rfl)
  have wm0 : P.wMinus 0 = S.wMinus₀ := (h.wMinus 0 (by decide)).trans (h0.wMinus 0 le_rfl)
  have hx1 (i : Fin 3) := (h.x i 1 le_rfl).trans (TriangleJetCoefficients.calculateWith_firstPlus C S i)
  have hy1 (i : Fin 3) := (h.y i 1 le_rfl).trans (TriangleJetCoefficients.calculateWith_firstMinus C S i)
  have he1 (i : Fin 3) := (h.e i 1 le_rfl).trans (TriangleJetCoefficients.calculateWith_firstExteriorReciprocal C S i)
  have h2 := TriangleJetCoefficients.stepWith_congr C S h
  have hy2 (i : Fin 3) : P.y i 2 = TriangleJetCoefficients.secondMinusPositionWith C S i :=
    (hy i).symm.trans ((h2.y i 2 le_rfl).trans (TriangleJetCoefficients.calculateWith_secondMinus C S i))
  have wp2 : P.wPlus 2 = S.wPlus₂ := hp.symm
  have wm2 : P.wMinus 2 = S.wMinus₂ := hm.symm
  rw [recoverSecondPlusWith_eq_recoveryRowsWith]
  simp only [recoverSecondPlusFromCoefficients,recoveryInertia,recoveryPotentialWith,recoveryRowsWith,
    withFourthPositions,hx0,hy0,hx1,hy1,hy2,he1,wp0,wm0,wp2,wm2, if_true, if_false,
    show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide]

theorem ofExteriorWithExplicitPrefix_eq {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) :
    ofExteriorWithExplicitPrefix C x y r e a b ℓ aInv bInv dInv =
      ofExteriorWith C x y r e a b ℓ aInv bInv dInv := by
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  change { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv (recoveryRowsWith C S) } =
    { S with x₂ := S.recoverSecondPlusWith C dInv }
  rw [recoverSecondPlusWith_eq_recoveryRowsWith]

private def interiorSeed {R : Type*} [CommRing R] (S : TriangleJetSeed R) : TriangleJetSeed R :=
  { S with e₀ := 0, wPlus₀ := 0, wMinus₀ := 0, wPlus₂ := 0, wMinus₂ := 0 }

private def recoveryBaseline {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R) :
    TriangleJetCoefficients R :=
  recoveryRowsWith C (interiorSeed S)

/-- The dependence on the exterior data is affine in the exterior forces
and the degree-four exterior moment. The baseline uses only inner data. -/
def recoverSecondPlusFromExteriorTerms {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (dInv moment : R) (force : Fin 3 → R) : Fin 3 → R :=
  let B := recoveryBaseline C S
  let mean := (∑ i, force i) * C.third
  let innerForce := triangleWeightedForce (fun i => S.r₀ i ^ 3) S.x₀
  let x₁ := TriangleJetCoefficients.firstPositionWith S.r₀ S.x₀ (C.plus 1)
  let inertia := recoveryInertia B -
    (12 * moment + C.minus 2 * ∑ i, S.x₀ i * (force i - mean))
  let potential := recoveryPotentialWith C.half C.threeEighths S.r₀ B -
    2 * C.half * ∑ i, (C.minus 2 * innerForce i + x₁ i) * force i
  solveSecondPlusWith dInv S.y₀ (triangleWeightedForce (fun i => S.r₀ i ^ 3) S.y₀) inertia potential

theorem recoverSecondPlusFromExteriorTerms_affine {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (dInv moment : R) (force : Fin 3 → R) (i : Fin 3) :
    let value := recoverSecondPlusFromExteriorTerms C S dInv
    let baseline := value 0 0 i
    value moment force i = baseline + moment * (value 1 0 i - baseline) +
      ∑ j, force j * (value 0 (fun k => if k = j then 1 else 0) i - baseline) := by
  fin_cases i <;>
    simp [recoverSecondPlusFromExteriorTerms, solveSecondPlusWith, Fin.sum_univ_three] <;> ring

theorem recoverSecondPlusWith_eq_exteriorTerms {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (dInv : R) :
    S.recoverSecondPlusWith C dInv =
      let w₄ := TriangleJetCoefficients.fourthExteriorPositionWith C S
      let moment := S.wPlus₀ * w₄.2 + S.wPlus₂ * S.wMinus₂ + w₄.1 * S.wMinus₀
      let force (i : Fin 3) := (4 * S.wMinus₀) * S.e₀ i ^ 3
      recoverSecondPlusFromExteriorTerms C S dInv moment force := by
  let T := recoveryRowsWith C S
  let B := recoveryBaseline C S
  let w₄ := TriangleJetCoefficients.fourthExteriorPositionWith C S
  let moment := S.wPlus₀ * w₄.2 + S.wPlus₂ * S.wMinus₂ + w₄.1 * S.wMinus₀
  let force (i : Fin 3) := (4 * S.wMinus₀) * S.e₀ i ^ 3
  let mean := (∑ i, force i) * C.third
  let F := triangleWeightedForce (fun i => S.r₀ i ^ 3) S.x₀
  let x₁ := TriangleJetCoefficients.firstPositionWith S.r₀ S.x₀ (C.plus 1)
  have hY (i : Fin 3) : T.y i 2 = B.y i 2 + (force i - mean) * C.minus 2 := by
    simp [T, B, recoveryRowsWith, recoveryBaseline, interiorSeed, TriangleJetCoefficients.secondMinusPositionWith,
      TriangleJetCoefficients.firstInnerReciprocalWith, force, mean]
    ring
  have hE (i : Fin 3) : T.e i 1 = C.half * x₁ i * force i := by
    change TriangleJetCoefficients.firstExteriorReciprocalWith C S i = _
    simp only [TriangleJetCoefficients.firstExteriorReciprocalWith, x₁, force]
    ring
  have hBExt (i : Fin 3) : B.e i 1 = 0 := by
    simp [B, recoveryBaseline, interiorSeed, recoveryRowsWith, TriangleJetCoefficients.firstExteriorReciprocalWith]
  have hB₀ : B.wPlus 0 = 0 ∧ B.wMinus 0 = 0 ∧ B.wPlus 2 = 0 ∧ B.wMinus 2 = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hX₀ (i : Fin 3) : T.x i 0 = B.x i 0 := rfl
  have hX₁ (i : Fin 3) : T.x i 1 = B.x i 1 := rfl
  have hY₀ (i : Fin 3) : T.y i 0 = B.y i 0 := rfl
  have hY₁ (i : Fin 3) : T.y i 1 = B.y i 1 := rfl
  have hMoment : T.wPlus 0 * T.wMinus 4 + T.wPlus 2 * T.wMinus 2 + T.wPlus 4 * T.wMinus 0 = moment := rfl
  have hInertia : recoveryInertia T = recoveryInertia B -
      (12 * moment + C.minus 2 * ∑ i, S.x₀ i * (force i - mean)) := by
    rw [recoveryInertia, recoveryInertia, hMoment]
    simp only [hB₀.1, hB₀.2.1, hB₀.2.2.1, hB₀.2.2.2, zero_mul, mul_zero, add_zero,
      hY, hX₀, hX₁, hY₁, show ∀ i, B.x i 0 = S.x₀ i from fun _ => rfl, Fin.sum_univ_three]
    ring
  have hDelta (i : Fin 3) : triangleCircularDifferences (fun j => T.y j 2) i =
      triangleCircularDifferences (fun j => B.y j 2) i +
        C.minus 2 * triangleCircularDifferences force i := by
    fin_cases i <;> simp [triangleCircularDifferences, hY] <;> ring
  have hDot : (∑ i, S.r₀ i ^ 3 * triangleCircularDifferences S.x₀ i * triangleCircularDifferences force i) =
      -(∑ i, F i * force i) := by
    simp [F, Fin.sum_univ_three, triangleCircularDifferences, triangleWeightedForce]
    ring
  have hPotential : recoveryPotentialWith C.half C.threeEighths S.r₀ T =
      recoveryPotentialWith C.half C.threeEighths S.r₀ B -
        2 * C.half * ∑ i, (C.minus 2 * F i + x₁ i) * force i := by
    simp only [recoveryPotentialWith, hDelta, hX₀, hX₁, hY₀, hY₁, hE, hBExt,
      show ∀ i, B.x i 0 = S.x₀ i from fun _ => rfl, Fin.sum_univ_three] at ⊢ hDot
    linear_combination 2 * C.half * C.minus 2 * hDot
  rw [recoverSecondPlusWith_eq_recoveryRowsWith]
  change solveSecondPlusWith dInv S.y₀ (triangleWeightedForce (fun i => S.r₀ i ^ 3) S.y₀)
    (recoveryInertia T) (recoveryPotentialWith C.half C.threeEighths S.r₀ T) =
    recoverSecondPlusFromExteriorTerms C S dInv moment force
  rw [hInertia, hPotential]
  rfl

theorem recoverSecondPlusFromCoefficients_eq_of_agree {R : Type*} [CommRing R] (S : TriangleJetSeed R)
    (C : TriangleJetScalars R) (dInv : R) {T Q : TriangleJetCoefficients R}
    (h : TriangleJetCoefficients.AgreeThrough 4 T Q) :
    S.recoverSecondPlusFromCoefficients C dInv T = S.recoverSecondPlusFromCoefficients C dInv Q := by
  simp only [recoverSecondPlusFromCoefficients, recoveryInertia, recoveryPotentialWith,
    h.x _ 0 (by decide), h.x _ 1 (by decide), h.y _ 0 (by decide), h.y _ 1 (by decide), h.y _ 2 (by decide),
    h.wPlus 0 (by decide), h.wPlus 2 (by decide), h.wPlus 4 (by decide),
    h.wMinus 0 (by decide), h.wMinus 2 (by decide), h.wMinus 4 (by decide), h.e _ 1 (by decide)]

theorem recoverSecondPlusFromCoefficients_eq_of_prefix {R : Type*} [CommRing R]
    (S : TriangleJetSeed R) (C : TriangleJetScalars R) (dInv : R) {T Q : TriangleJetCoefficients R}
    (h : TriangleJetCoefficients.AgreeThrough 2 T Q)
    (hPlus : T.wPlus 4 = Q.wPlus 4) (hMinus : T.wMinus 4 = Q.wMinus 4) :
    S.recoverSecondPlusFromCoefficients C dInv T = S.recoverSecondPlusFromCoefficients C dInv Q := by
  simp only [recoverSecondPlusFromCoefficients, recoveryInertia, recoveryPotentialWith,
    h.x _ 0 (by decide), h.x _ 1 (by decide), h.y _ 0 (by decide), h.y _ 1 (by decide), h.y _ 2 (by decide),
    h.wPlus 0 (by decide), h.wPlus 2 (by decide), hPlus,
    h.wMinus 0 (by decide), h.wMinus 2 (by decide), hMinus, h.e _ 1 (by decide)]

theorem recoverSecondPlusWith_ofField {K : Type*} [Field K] (S : TriangleJetSeed K) :
    S.recoverSecondPlusWith (TriangleJetScalars.ofField K) (secondPlusDeterminant S.y₀ S.r₀)⁻¹ =
      S.recoverSecondPlus := by
  rw [recoverSecondPlusWith, recoverSecondPlus, TriangleJetCoefficients.calculateWith_ofField]
  simp only [recoverSecondPlusFromCoefficients, recoveryPotential, TriangleJetScalars.ofField, solveSecondPlusWith, solveSecondPlus,
    secondPlusDeterminant, div_eq_mul_inv]

theorem ofExteriorWith_ofField {K : Type*} [Field K] (x y r e : Fin 3 → K) (a b ℓ : K) :
    ofExteriorWith (TriangleJetScalars.ofField K) x y r e a b ℓ a⁻¹ b⁻¹ (secondPlusDeterminant y r)⁻¹ =
      ofExterior x y r e a b ℓ := by
  let C := TriangleJetScalars.ofField K
  have hQuarter : C.quarter = (4 : K)⁻¹ := one_div _
  have hThird (c : K) : C.third * c⁻¹ = (3 * c)⁻¹ := by
    change (1 / 3 : K) * c⁻¹ = _
    rw [one_div, mul_inv_rev, mul_comm]
  change ofExteriorWith C x y r e a b ℓ a⁻¹ b⁻¹ (secondPlusDeterminant y r)⁻¹ = _
  simp only [ofExteriorWith, exteriorInitialWith, ofExterior, hQuarter, hThird, div_eq_mul_inv]
  congr 1
  exact recoverSecondPlusWith_ofField _

theorem ofExteriorWith_eq_of_scalar_values {R : Type*} [CommRing R] (C B : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R)
    (h₂ : C.half = B.half) (h₃ : C.third = B.third) (h₄ : C.quarter = B.quarter)
    (h₈ : C.threeEighths = B.threeEighths)
    (hp : ∀ d, 0 < d → d ≤ 4 → C.plus d = B.plus d)
    (hm : ∀ d, 0 < d → d ≤ 4 → C.minus d = B.minus d) :
    ofExteriorWith C x y r e a b ℓ aInv bInv dInv = ofExteriorWith B x y r e a b ℓ aInv bInv dInv := by
  have hRec (S : TriangleJetSeed R) :
      S.recoverSecondPlusWith C dInv = S.recoverSecondPlusWith B dInv := by
    unfold recoverSecondPlusWith recoverSecondPlusFromCoefficients
    rw [TriangleJetCoefficients.calculateWith_eq_of_scalar_values C B _ 4 h₂ h₃ hp hm, h₂, h₈]
  simp only [ofExteriorWith, exteriorInitialWith, h₃, h₄, hRec]

set_option maxHeartbeats 10400000 in
/-- Recovery preserves the bound on the resonant second plus coefficient
when the product of the exterior second coefficients meets the same bound. -/
theorem recoverSecondPlusWith_bounded {R : Type*} [CommRing R] (G : RingDegreeFiltration R)
    {c d bp bm : ℤ} (hd : 0 ≤ d) (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (C : TriangleJetScalars R) (hC : TriangleJetCoefficients.BoundedScalars G C)
    (hEighth : G.bounded C.threeEighths 0) (dInv : R) (hInv : G.bounded dInv 0)
    (S : TriangleJetSeed R) (hS : TriangleJetCoefficients.BoundedSeed G c d S)
    (hPlus : G.bounded S.wPlus₂ bp) (hMinus : G.bounded S.wMinus₂ bm) (hPair : bp + bm ≤ d) :
    ∀ i, G.bounded (S.recoverSecondPlusWith C dInv i) d := by
  let S₀ : TriangleJetSeed R := { S with x₂ := fun _ => 0 }
  let T := TriangleJetCoefficients.calculateWith C S₀ 4
  have hs : TriangleJetCoefficients.BoundedSeed G c d S₀ :=
    ⟨hS.x₀, hS.y₀, hS.wPlus₀, hS.wMinus₀, hS.r₀, hS.e₀, fun _ => G.zero _, hS.wPlus₂, hS.wMinus₂⟩
  have hT := TriangleJetCoefficients.calculateWith_bounded G hd hc hc₂ hc₄ C hC S₀ hs 4
  have hFourth := TriangleJetCoefficients.calculateWith_fourth_center_bounded G hd hc hc₂ hc₄ C hC S₀ hs
  have hW₀ : G.bounded (T.wPlus 0) 0 := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.wPlus 0 (by decide)
  have hV₀ : G.bounded (T.wMinus 0) (2 * c) := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.wMinus 0 (by decide)
  have hW₂ : G.bounded (T.wPlus 2) bp := hPlus
  have hV₂ : G.bounded (T.wMinus 2) bm := hMinus
  have hX₀ (i : Fin 3) : G.bounded (T.x i 0) 0 := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.x i 0 (by decide)
  have hX₁ (i : Fin 3) : G.bounded (T.x i 1) 0 := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.x i 1 (by decide)
  have hY₀ (i : Fin 3) : G.bounded (T.y i 0) 0 := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.y i 0 (by decide)
  have hY₁ (i : Fin 3) : G.bounded (T.y i 1) 0 := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.y i 1 (by decide)
  have hY₂ (i : Fin 3) : G.bounded (T.y i 2) d := by
    simpa [TriangleJetCoefficients.jetLevel] using hT.y i 2 (by decide)
  have hE₁ (i : Fin 3) : G.bounded (T.e i 1) d := by
    have he := hT.e i 1 (by decide)
    exact G.mono hc₂ (by simpa [TriangleJetCoefficients.jetLevel] using he)
  have hI : G.bounded (recoveryInertia T) d := by
    unfold recoveryInertia
    apply G.neg
    apply G.add
    · have h₁ := G.mul_le hW₀ hFourth.2 (by omega : 0 + -c ≤ d)
      have h₂ := G.mul_le hW₂ hV₂ hPair
      have h₃ := G.mul_le hFourth.1 hV₀ (by omega : -3 * c + 2 * c ≤ d)
      exact G.mul_le (G.natCast 12) (G.add (G.add h₁ h₂) h₃) (by omega)
    · apply G.sum
      intro i _
      exact G.add (G.mul_le (hX₀ i) (hY₂ i) (by omega)) (G.mul_le (hX₁ i) (hY₁ i) (by omega))
  have hDiff (v : Fin 3 → R) (g : ℤ) (hv : ∀ i, G.bounded (v i) g) (i : Fin 3) :
      G.bounded (triangleCircularDifferences v i) g := by
    fin_cases i
    · exact G.sub (hv 1) (hv 0)
    · exact G.sub (hv 2) (hv 1)
    · exact G.sub (hv 0) (hv 2)
  have hU : G.bounded (recoveryPotentialWith C.half C.threeEighths S.r₀ T) d := by
    unfold recoveryPotentialWith
    apply G.neg
    have hA (i : Fin 3) : G.bounded
        (triangleCircularDifferences (fun l => T.x l 0) i * triangleCircularDifferences (fun l => T.y l 1) i +
          triangleCircularDifferences (fun l => T.x l 1) i * triangleCircularDifferences (fun l => T.y l 0) i) 0 :=
      G.add (G.mul_le (hDiff _ _ hX₀ i) (hDiff _ _ hY₁ i) (by omega))
        (G.mul_le (hDiff _ _ hX₁ i) (hDiff _ _ hY₀ i) (by omega))
    have hB (i : Fin 3) : G.bounded
        (triangleCircularDifferences (fun l => T.x l 0) i * triangleCircularDifferences (fun l => T.y l 2) i +
          triangleCircularDifferences (fun l => T.x l 1) i * triangleCircularDifferences (fun l => T.y l 1) i) d :=
      G.add (G.mul_le (hDiff _ _ hX₀ i) (hDiff _ _ hY₂ i) (by omega))
        (G.mul_le (hDiff _ _ hX₁ i) (hDiff _ _ hY₁ i) (by omega))
    have hSum := G.sum Finset.univ (fun i => T.e i 1) d (fun i _ => hE₁ i)
    apply G.mul_le (G.natCast 2) _ (by omega : 0 + d ≤ d)
    apply G.add _ hSum
    apply G.sum
    intro i _
    have h₃ : G.bounded (S.r₀ i ^ 3) 0 := by simpa using G.pow (hS.r₀ i) 3
    have h₅ : G.bounded (S.r₀ i ^ 5) 0 := by simpa using G.pow (hS.r₀ i) 5
    have hA₂ := G.pow (hA i) 2
    exact G.add (G.mul_le (c := d) (G.mul_le (c := 0) (G.neg hC.half) h₃ (by omega)) (hB i) (by omega))
      (G.mul_le (c := d) (G.mul_le (c := 0) hEighth h₅ (by omega)) hA₂ (by norm_num; omega))
  let F := triangleWeightedForce (fun j => S.r₀ j ^ 3) S.y₀
  have hF (i : Fin 3) : G.bounded (F i) 0 := by
    simpa only [zero_add] using TriangleJetCoefficients.weightedForce_bounded G
      (u := 0) (v := 0) (fun j => S.r₀ j ^ 3) S.y₀ (fun j => by simpa using G.pow (hS.r₀ j) 3) hS.y₀ i
  have h₀ : G.bounded
      ((recoveryInertia T * (F 1 - F 2) - (S.y₀ 1 - S.y₀ 2) * recoveryPotentialWith C.half C.threeEighths S.r₀ T) * dInv) d :=
    G.mul_le (G.sub (G.mul_le (c := d) hI (G.sub (hF 1) (hF 2)) (by omega))
      (G.mul_le (c := d) (G.sub (hS.y₀ 1) (hS.y₀ 2)) hU (by omega))) hInv (by omega)
  have h₁ : G.bounded
      (((S.y₀ 0 - S.y₀ 2) * recoveryPotentialWith C.half C.threeEighths S.r₀ T - recoveryInertia T * (F 0 - F 2)) * dInv) d :=
    G.mul_le (G.sub (G.mul_le (c := d) (G.sub (hS.y₀ 0) (hS.y₀ 2)) hU (by omega))
      (G.mul_le (c := d) hI (G.sub (hF 0) (hF 2)) (by omega))) hInv (by omega)
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact G.sub (G.neg h₀) h₁

section Specialization

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

private theorem map_recoveryInertia (T : TriangleJetCoefficients R) :
    f (recoveryInertia T) = recoveryInertia (T.map f) := by
  simp only [recoveryInertia, map_neg, map_add, map_mul, map_ofNat, map_sum, TriangleJetCoefficients.map,
    Function.comp_apply]

private theorem map_recoveryPotentialWith (half threeEighths : R) (r : Fin 3 → R)
    (T : TriangleJetCoefficients R) :
    f (recoveryPotentialWith half threeEighths r T) =
      recoveryPotentialWith (f half) (f threeEighths) (f ∘ r) (T.map f) := by
  have h (p : Fin 3 → ℕ → R) (j : ℕ) (i : Fin 3) :
      f (triangleCircularDifferences (fun l => p l j) i) =
        triangleCircularDifferences (fun l => f (p l j)) i :=
    map_triangle_circular_differences f.toAddMonoidHom (fun l => p l j) i
  simp only [recoveryPotentialWith, map_neg, map_add, map_mul, map_ofNat, map_sum, map_pow,
    h, TriangleJetCoefficients.map, Function.comp_apply]

private theorem map_solveSecondPlusWith (dInv : R) (y F : Fin 3 → R) (b c : R) :
    f ∘ solveSecondPlusWith dInv y F b c =
      solveSecondPlusWith (f dInv) (f ∘ y) (f ∘ F) (f b) (f c) := by
  funext i
  fin_cases i
  · change f ((b * (F 1 - F 2) - (y 1 - y 2) * c) * dInv) = _
    simp only [map_mul, map_sub]
    rfl
  · change f (((y 0 - y 2) * c - b * (F 0 - F 2)) * dInv) = _
    simp only [map_mul, map_sub]
    rfl
  · change f (-((b * (F 1 - F 2) - (y 1 - y 2) * c) * dInv) -
      ((y 0 - y 2) * c - b * (F 0 - F 2)) * dInv) = _
    simp only [map_mul, map_sub, map_neg]
    rfl

private theorem map_interiorSeed (T : TriangleJetSeed R) :
    (interiorSeed T).map f = interiorSeed (T.map f) := by
  have h : f ∘ (0 : Fin 3 → R) = 0 := funext fun _ => map_zero f
  simp only [interiorSeed, TriangleJetSeed.map, h, map_zero]

private theorem map_recoveryBaselineInertia (C : TriangleJetScalars R) (T : TriangleJetSeed R) :
    f (recoveryInertia (recoveryBaseline C T)) = recoveryInertia (recoveryBaseline (C.map f) (T.map f)) := by
  unfold recoveryBaseline
  rw [← (recoveryRowsWith_pairings C (interiorSeed T)).1, map_recoveryInertia,
    TriangleJetCoefficients.map_calculateWith, map_interiorSeed]
  exact (recoveryRowsWith_pairings (C.map f) (interiorSeed (T.map f))).1

private theorem map_recoveryBaselinePotential (C : TriangleJetScalars R) (T : TriangleJetSeed R) :
    f (recoveryPotentialWith C.half C.threeEighths T.r₀ (recoveryBaseline C T)) =
      recoveryPotentialWith (f C.half) (f C.threeEighths) (f ∘ T.r₀) (recoveryBaseline (C.map f) (T.map f)) := by
  change f (recoveryPotentialWith C.half C.threeEighths (interiorSeed T).r₀
    (recoveryRowsWith C (interiorSeed T))) = _
  rw [← (recoveryRowsWith_pairings C (interiorSeed T)).2, map_recoveryPotentialWith,
    TriangleJetCoefficients.map_calculateWith, map_interiorSeed]
  exact (recoveryRowsWith_pairings (C.map f) (interiorSeed (T.map f))).2

theorem map_recoverSecondPlusFromExteriorTerms (C : TriangleJetScalars R) (T : TriangleJetSeed R)
    (dInv moment : R) (force : Fin 3 → R) :
    f ∘ recoverSecondPlusFromExteriorTerms C T dInv moment force =
      recoverSecondPlusFromExteriorTerms (C.map f) (T.map f) (f dInv) (f moment) (f ∘ force) := by
  have hPower : (f ∘ fun i => T.r₀ i ^ 3) = fun i => f (T.r₀ i) ^ 3 := funext fun i => map_pow f _ _
  have hForce (v : Fin 3 → R) : f ∘ triangleWeightedForce (fun i => T.r₀ i ^ 3) v =
      triangleWeightedForce (fun i => f (T.r₀ i) ^ 3) (f ∘ v) := by
    funext i
    rw [Function.comp_apply, map_triangle_weighted_force, hPower]
  unfold recoverSecondPlusFromExteriorTerms
  rw [map_solveSecondPlusWith, hForce]
  simp only [map_recoveryBaselineInertia, map_recoveryBaselinePotential, TriangleJetScalars.map,
    TriangleJetSeed.map, TriangleJetCoefficients.firstPositionWith, map_triangle_weighted_force,
    Function.comp_apply, map_sum, map_mul, map_sub, map_add, map_pow, map_ofNat, hPower]

theorem map_recoverSecondPlusWith (C : TriangleJetScalars R) (dInv : R) (S₀ : TriangleJetSeed R) :
    f ∘ S₀.recoverSecondPlusWith C dInv = (S₀.map f).recoverSecondPlusWith (C.map f) (f dInv) := by
  have hF : f ∘ triangleWeightedForce (fun i => S₀.r₀ i ^ 3) S₀.y₀ =
      triangleWeightedForce (fun i => (f (S₀.r₀ i)) ^ 3) (f ∘ S₀.y₀) := by
    funext i
    rw [Function.comp_apply, map_triangle_weighted_force]
    congr 1
    funext l
    exact map_pow f _ _
  have hSeed : ({ S₀ with x₂ := fun _ => 0 } : TriangleJetSeed R).map f =
      { S₀.map f with x₂ := fun _ => 0 } := by
    have hZero : (f ∘ fun _ : Fin 3 => (0 : R)) = fun _ => 0 := funext fun _ => map_zero f
    simp only [TriangleJetSeed.map, hZero]
  unfold recoverSecondPlusWith recoverSecondPlusFromCoefficients
  rw [map_solveSecondPlusWith, hF,
    map_recoveryInertia, map_recoveryPotentialWith, TriangleJetCoefficients.map_calculateWith, hSeed]
  rfl

theorem map_ofExteriorWith (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) :
    (ofExteriorWith C x y r e a b ℓ aInv bInv dInv).map f =
      ofExteriorWith (C.map f) (f ∘ x) (f ∘ y) (f ∘ r) (f ∘ e)
        (f a) (f b) (f ℓ) (f aInv) (f bInv) (f dInv) := by
  have hUpdate (P : TriangleJetSeed R) (v : Fin 3 → R) :
      ({ P with x₂ := v } : TriangleJetSeed R).map f = { P.map f with x₂ := f ∘ v } := rfl
  have hBase (P : TriangleJetSeed R) : f ∘ P.recoverSecondPlusWith C dInv =
      (P.map f).recoverSecondPlusWith (C.map f) (f dInv) := map_recoverSecondPlusWith f C dInv P
  have hZero : (f ∘ fun _ : Fin 3 => (0 : R)) = fun _ => 0 := funext fun _ => map_zero f
  simp only [ofExteriorWith, exteriorInitialWith, hUpdate, hBase, TriangleJetSeed.map, TriangleJetScalars.map,
    map_mul, map_sub, map_neg, map_sum, hZero, Function.comp_apply]

end Specialization

end TriangleJetSeed

/-- Only the even coefficients contribute to the fourth exterior
pairing when the first and third plus coefficients vanish. -/
theorem powerSeries_coeff_four_mul_of_odd_zero {K : Type*} [Field K] (f g : K⟦X⟧)
    (h₁ : coeff K 1 f = 0) (h₃ : coeff K 3 f = 0) :
    coeff K 4 (f * g) = coeff K 0 f * coeff K 4 g + coeff K 2 f * coeff K 2 g + coeff K 4 f * coeff K 0 g := by
  rw [powerSeries_coeff_eq_convolution]
  norm_num [powerSeriesConvolutionCoeff, Finset.sum_range_succ, h₁, h₃, add_assoc]

open FiniteLaurentNewtonianSystem

set_option maxRecDepth 4900 in
set_option maxHeartbeats 17600000 in
/-- Recovery from the initial data gives the exact resonant plus coefficient
of a normalized triangle whenever the two pairings are independent. -/
theorem TriangleJetSeed.recoverSecondPlus_eq_ofPowerSeries {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let Q := TriangleJetCoefficients.ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus
      let y₀ := constantCoeff K ∘ P.y
      let FY := triangleNewtonForce (fun i => constantCoeff K (P.u i : K⟦X⟧)) y₀
      (y₀ 0 - y₀ 2) * (FY 1 - FY 2) - (y₀ 1 - y₀ 2) * (FY 0 - FY 2) ≠ 0 →
      Q.seed.recoverSecondPlus = Q.seed.x₂ := by
  intro t D S P hn Q y₀ FY hd
  let A := K⟦X⟧
  let ρ := constantCoeff K
  let T := TriangleJetCoefficients.calculate { Q.seed with x₂ := fun _ => 0 } 4
  let β (i : Fin 3) := ρ (P.u i : A)
  let dx := triangleCircularDifferences P.x
  let dy := triangleCircularDifferences P.y
  let b := -(12 * coeff K 4 (P.wPlus * P.wMinus) +
    ∑ i, (ρ (P.x i) * coeff K 2 (P.y i) + coeff K 1 (P.x i) * coeff K 1 (P.y i)))
  let B₁ (i : Fin 3) := ρ (dx i) * coeff K 1 (dy i) + coeff K 1 (dx i) * ρ (dy i)
  let B₂ (i : Fin 3) := ρ (dx i) * coeff K 2 (dy i) + coeff K 1 (dx i) * coeff K 1 (dy i)
  let R (i : Fin 3) := -(1 / 2 : K) * (β i)⁻¹ ^ 3 * B₂ i + (3 / 8 : K) * (β i)⁻¹ ^ 5 * (B₁ i) ^ 2
  let c := -2 * ((∑ i, R i) + (∑ i, coeff K 1 (↑(P.e i)⁻¹ : A)))
  have hMatch : TriangleJetCoefficients.AgreeThrough 4 (TriangleJetCoefficients.calculate Q.seed 4) Q :=
    TriangleJetCoefficients.calculate_agrees_ofPowerSeries I J U S P hn 4
  have hCmp := TriangleJetCoefficients.change_secondPlus_agrees Q.seed (fun _ => 0)
  have hX (i : Fin 3) (j : ℕ) (hj : j ≤ 1) : T.x i j = coeff K j (P.x i) :=
    (hCmp.1 i j hj).1.trans (hMatch.x i j (by omega))
  have hY (i : Fin 3) (j : ℕ) (hj : j ≤ 2) : T.y i j = coeff K j (P.y i) :=
    (hCmp.2.1 i j hj).trans (hMatch.y i j (by omega))
  have hE (i : Fin 3) : T.e i 1 = coeff K 1 (↑(P.e i)⁻¹ : A) :=
    (hCmp.1 i 1 le_rfl).2.trans (hMatch.e i 1 (by decide))
  have hWP (j : ℕ) (hj : j ≤ 2 ∨ j = 4) : T.wPlus j = coeff K j P.wPlus :=
    (hCmp.2.2 j hj).1.trans (hMatch.wPlus j (by omega))
  have hWM (j : ℕ) (hj : j ≤ 2 ∨ j = 4) : T.wMinus j = coeff K j P.wMinus :=
    (hCmp.2.2 j hj).2.trans (hMatch.wMinus j (by omega))
  have hJet := CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn
  have hp₁ : coeff K 1 P.wPlus = 0 := by
    have h : (1 / 2 : K) ^ 2 * 1 * (1 - 2) * coeff K 1 P.wPlus = 0 := by
      simpa only [Nat.cast_one, if_neg (by decide : ¬ 4 ≤ (1 : ℕ))] using hJet.2.2.1 1
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hp₃ : coeff K 3 P.wPlus = 0 := by
    have h : (1 / 2 : K) ^ 2 * 3 * (3 - 2) * coeff K 3 P.wPlus = 0 := hJet.2.2.1 3
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hMoment : T.wPlus 0 * T.wMinus 4 + T.wPlus 2 * T.wMinus 2 + T.wPlus 4 * T.wMinus 0 =
      coeff K 4 (P.wPlus * P.wMinus) := by
    rw [hWP 0 (Or.inl (by decide)), hWP 2 (Or.inl le_rfl), hWP 4 (Or.inr rfl),
      hWM 0 (Or.inl (by decide)), hWM 2 (Or.inl le_rfl), hWM 4 (Or.inr rfl)]
    exact (powerSeries_coeff_four_mul_of_odd_zero P.wPlus P.wMinus hp₁ hp₃).symm
  have hB : TriangleJetSeed.recoveryInertia T = b := by
    dsimp only [TriangleJetSeed.recoveryInertia, b]
    rw [hMoment]
    simp only [hX _ 0 (by decide), hX _ 1 le_rfl, hY _ 2 le_rfl, hY _ 1 (by decide),
      coeff_zero_eq_constantCoeff_apply, ρ]
  have hx (i : Fin 3) (j : ℕ) (hj : j ≤ 1) :
      triangleCircularDifferences (fun l => T.x l j) i = coeff K j (dx i) := by
    rw [show (fun l => T.x l j) = (fun l => coeff K j (P.x l)) from funext fun l => hX l j hj]
    exact (map_triangle_circular_differences (coeff K j).toAddMonoidHom P.x i).symm
  have hy (i : Fin 3) (j : ℕ) (hj : j ≤ 2) :
      triangleCircularDifferences (fun l => T.y l j) i = coeff K j (dy i) := by
    rw [show (fun l => T.y l j) = (fun l => coeff K j (P.y l)) from funext fun l => hY l j hj]
    exact (map_triangle_circular_differences (coeff K j).toAddMonoidHom P.y i).symm
  have hRecip (i : Fin 3) : Q.seed.r₀ i = (β i)⁻¹ := by
    change coeff K 0 (↑(P.u i)⁻¹ : A) = _
    rw [coeff_zero_eq_constantCoeff_apply, map_units_inv]
  have hC : TriangleJetSeed.recoveryPotential Q.seed.r₀ T = c := by
    dsimp only [TriangleJetSeed.recoveryPotential, TriangleJetSeed.recoveryPotentialWith, c, R, B₁, B₂]
    simp only [hRecip, hx _ 0 (by decide), hx _ 1 le_rfl, hy _ 0 (by decide), hy _ 1 (by decide),
      hy _ 2 le_rfl, hE, coeff_zero_eq_constantCoeff_apply, ρ, neg_mul]
  have hy₀ : Q.seed.y₀ = y₀ := funext fun i => coeff_zero_eq_constantCoeff_apply (P.y i)
  have hF : triangleWeightedForce (fun i => Q.seed.r₀ i ^ 3) Q.seed.y₀ = FY := by
    simp only [hRecip, hy₀]
    funext i
    fin_cases i <;> simp only [FY, triangleWeightedForce, triangleNewtonForce, β, ρ, div_eq_mul_inv, inv_pow]
  let u := y₀ 0 - y₀ 2
  let v := y₀ 1 - y₀ 2
  let w := FY 0 - FY 2
  let z := FY 1 - FY 2
  let d := u * z - v * w
  have hs : Q.seed.x₂ 0 = (b * z - v * c) / d ∧ Q.seed.x₂ 1 = (u * c - b * w) / d ∧
      Q.seed.x₂ 2 = -Q.seed.x₂ 0 - Q.seed.x₂ 1 := by
    simpa only [Q, TriangleJetCoefficients.seed, TriangleJetCoefficients.ofPowerSeries,
      b, c, R, B₁, B₂, β, dx, dy, ρ, u, v, w, z, d, FY, y₀] using
      CenteredTriangle.second_plus_seed (1 / 2 : K) I J U S P hn hd
  change TriangleJetSeed.solveSecondPlus Q.seed.y₀ (triangleWeightedForce (fun i => Q.seed.r₀ i ^ 3) Q.seed.y₀)
    (TriangleJetSeed.recoveryInertia T) (TriangleJetSeed.recoveryPotential Q.seed.r₀ T) = Q.seed.x₂
  rw [hF, hy₀, hB, hC]
  funext i
  fin_cases i
  · exact hs.1.symm
  · exact hs.2.1.symm
  · change -((b * z - v * c) / d) - (u * c - b * w) / d = Q.seed.x₂ 2
    rw [← hs.1, ← hs.2.1]
    exact hs.2.2.symm

private theorem triangleJetSeed_eq {K : Type*} {P Q : TriangleJetSeed K}
    (hx : P.x₀ = Q.x₀) (hy : P.y₀ = Q.y₀) (hwP : P.wPlus₀ = Q.wPlus₀) (hwM : P.wMinus₀ = Q.wMinus₀)
    (hr : P.r₀ = Q.r₀) (he : P.e₀ = Q.e₀) (hx₂ : P.x₂ = Q.x₂)
    (hvP : P.wPlus₂ = Q.wPlus₂) (hvM : P.wMinus₂ = Q.wMinus₂) : P = Q := by
  cases P
  cases Q
  simp_all

set_option maxRecDepth 4600 in
set_option maxHeartbeats 15300000 in
/-- Exterior geometry and angular momentum initialize the exact seed
of a normalized noncubic triangular end. -/
theorem TriangleJetSeed.ofExterior_eq_exact_seed {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) (hI : I ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let x := ρ ∘ P.x
      let y := ρ ∘ P.y
      let β (i : Fin 3) := ρ (P.u i : K⟦X⟧)
      let F := triangleNewtonForce β y
      let a := 4 * ρ P.wPlus
      let b := 4 * ρ P.wMinus
      let ℓ := -(algebraMap k K J) / 2
      let Q := TriangleJetCoefficients.ofPowerSeries P.u P.e P.x P.y P.wPlus P.wMinus
      (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2) ≠ 0 →
      TriangleJetSeed.ofExterior x y (fun i => (β i)⁻¹) (fun i => (ρ (P.e i : K⟦X⟧))⁻¹) a b ℓ = Q.seed := by
  intro t ρ D S P hn x y β F a b ℓ Q hd
  obtain ⟨_, _, _, hvP, hvM⟩ := CenteredTriangle.exterior_seed I J U hI S P hn
  let V : TriangleJetSeed K :=
    { x₀ := x
      y₀ := y
      wPlus₀ := a / 4
      wMinus₀ := b / 4
      r₀ := fun i => (β i)⁻¹
      e₀ := fun i => (ρ (P.e i : K⟦X⟧))⁻¹
      x₂ := fun _ => 0
      wPlus₂ := ℓ / (3 * b)
      wMinus₂ := (-ℓ - ∑ i, x i * y i) / (3 * a) }
  have hV : V = { Q.seed with x₂ := fun _ => 0 } := by
    apply triangleJetSeed_eq
    · exact funext fun i => (coeff_zero_eq_constantCoeff_apply (P.x i)).symm
    · exact funext fun i => (coeff_zero_eq_constantCoeff_apply (P.y i)).symm
    · change 4 * ρ P.wPlus / 4 = coeff K 0 P.wPlus
      rw [coeff_zero_eq_constantCoeff_apply]
      ring
    · change 4 * ρ P.wMinus / 4 = coeff K 0 P.wMinus
      rw [coeff_zero_eq_constantCoeff_apply]
      ring
    · funext i
      change (β i)⁻¹ = coeff K 0 (↑(P.u i)⁻¹ : K⟦X⟧)
      rw [coeff_zero_eq_constantCoeff_apply, map_units_inv]
    · funext i
      change (ρ (P.e i : K⟦X⟧))⁻¹ = coeff K 0 (↑(P.e i)⁻¹ : K⟦X⟧)
      rw [coeff_zero_eq_constantCoeff_apply, map_units_inv]
    · rfl
    · exact hvP.symm
    · exact hvM.symm
  have hRecover : Q.seed.recoverSecondPlus = Q.seed.x₂ :=
    TriangleJetSeed.recoverSecondPlus_eq_ofPowerSeries I J U S P hn hd
  have hIgnore : TriangleJetSeed.recoverSecondPlus { Q.seed with x₂ := fun _ => 0 } = Q.seed.recoverSecondPlus := rfl
  change { V with x₂ := V.recoverSecondPlus } = Q.seed
  rw [hV, hIgnore, hRecover]

end SaariVerification
