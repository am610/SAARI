import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import SaariVerification.RectangleSymbolicInertia
import SaariVerification.RectangleClearedTable
import SaariVerification.RectangleCoefficientTimeScaling
import SaariVerification.CoefficientMagnitude

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial
open RectangleCoefficientState RectangleCoefficientScalars

noncomputable section

private def halfWidth : ℤ[X] := 1 - X ^ 2
private def halfHeight : ℤ[X] := 2 * X
private def halfDiagonal : ℤ[X] := 1 + X ^ 2

/-- A common denominator for all scalar inverses through the order-ten
rectangle certificate. Its factors are independent of the velocity. -/
def denominator : ℤ[X] := (Nat.factorial 11 : ℤ[X]) * (2 * halfWidth) *
  (2 * halfHeight) * (2 * halfDiagonal)

abbrev CoefficientRing := Localization.Away denominator

theorem eval₂_denominator {R : Type*} [CommRing R] (f : ℤ →+* R) (t : R) :
    denominator.eval₂ f t = (Nat.factorial 11 : R) *
      (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)) := by
  simp [denominator, halfWidth, halfHeight, halfDiagonal]

theorem denominator_ne_zero_of_physical (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    denominator.eval₂ (Int.castRingHom ℂ) (t : ℂ) ≠ 0 := by
  rw [eval₂_denominator]
  have h : 0 < (Nat.factorial 11 : ℝ) *
      (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)) := by
    have hWidth : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ht (sub_pos.mpr ht₁)]
    positivity
  exact_mod_cast h.ne'

private def invFactor (p : ℤ[X]) (hp : p ∣ denominator) : CoefficientRing :=
  ↑((IsLocalization.Away.isUnit_of_dvd (S := CoefficientRing) denominator hp).unit⁻¹)

private theorem invFactor_mul (p : ℤ[X]) (hp : p ∣ denominator) :
    invFactor p hp * algebraMap ℤ[X] CoefficientRing p = 1 := by
  let h := IsLocalization.Away.isUnit_of_dvd (S := CoefficientRing) denominator hp
  change (↑(h.unit⁻¹) : CoefficientRing) * _ = 1
  calc
    _ = (↑(h.unit⁻¹) : CoefficientRing) * ↑h.unit :=
      congrArg (fun z => (↑(h.unit⁻¹) : CoefficientRing) * z) h.unit_spec.symm
    _ = 1 := Units.inv_mul h.unit

private theorem algebraMap_cofactor (p q : ℤ[X]) (hp : p * q = denominator) :
    algebraMap ℤ[X] CoefficientRing q = algebraMap ℤ[X] CoefficientRing denominator * invFactor p ⟨q, hp.symm⟩ := by
  let f := algebraMap ℤ[X] CoefficientRing
  let pInv := invFactor p ⟨q, hp.symm⟩
  have h := invFactor_mul p ⟨q, hp.symm⟩
  change pInv * f p = 1 at h
  calc
    f q = (pInv * f p) * f q := by rw [h, one_mul]
    _ = f (p * q) * pInv := by rw [map_mul]; ring
    _ = _ := congrArg (fun z => f z * pInv) hp

/-- Map the localized coefficients to any field in which the common
denominator has nonzero value. -/
def specialize {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) : CoefficientRing →+* K :=
  IsLocalization.Away.lift denominator (g := eval₂RingHom f t) (isUnit_iff_ne_zero.mpr ht)

@[simp] theorem specialize_algebraMap {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (p : ℤ[X]) :
    specialize f t ht (algebraMap ℤ[X] CoefficientRing p) = p.eval₂ f t :=
  IsLocalization.Away.lift_eq _ _ _

private theorem specialize_invFactor {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (p : ℤ[X]) (hp : p ∣ denominator) :
    specialize f t ht (invFactor p hp) = (p.eval₂ f t)⁻¹ := by
  have h := congrArg (specialize f t ht) (invFactor_mul p hp)
  rw [map_mul, specialize_algebraMap, map_one] at h
  exact (inv_eq_of_mul_eq_one_left h).symm

private theorem natCast_dvd_denominator (n : ℕ) (hn : 0 < n ∧ n ≤ 11) : (n : ℤ[X]) ∣ denominator := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn.1 hn.2
  refine ⟨(k : ℤ[X]) * (2 * halfWidth) * (2 * halfHeight) * (2 * halfDiagonal), ?_⟩
  unfold denominator
  rw [hk, Nat.cast_mul]
  ring

private def integerInverse (n : ℕ) : CoefficientRing :=
  if hn : 0 < n ∧ n ≤ 11 then invFactor (n : ℤ[X]) (natCast_dvd_denominator n hn) else 0

private def integerCofactor (n : ℕ) : ℤ[X] :=
  if 0 < n ∧ n ≤ 11 then
    (Nat.factorial 11 / n : ℕ) * (2 * halfWidth) * (2 * halfHeight) * (2 * halfDiagonal)
  else 0

private theorem integerCofactor_eq (n : ℕ) : algebraMap ℤ[X] CoefficientRing (integerCofactor n) =
    algebraMap ℤ[X] CoefficientRing denominator * integerInverse n := by
  by_cases hn : 0 < n ∧ n ≤ 11
  · rw [integerCofactor, if_pos hn, integerInverse, dif_pos hn]
    apply algebraMap_cofactor
    have h : (n : ℤ[X]) * (Nat.factorial 11 / n : ℕ) = (Nat.factorial 11 : ℤ[X]) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_factorial hn.1 hn.2)]
    unfold denominator
    rw [← h]
    ring
  · simp [integerCofactor, integerInverse, hn]

private theorem specialize_integerInverse {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (n : ℕ) (hn : 0 < n ∧ n ≤ 11) :
    specialize f t ht (integerInverse n) = (n : K)⁻¹ := by
  rw [integerInverse, dif_pos hn, specialize_invFactor, eval₂_natCast]

private theorem radius_dvd (j : Fin 3) :
    (![2 * halfWidth, 2 * halfHeight, 2 * halfDiagonal] : Fin 3 → ℤ[X]) j ∣ denominator := by
  fin_cases j
  · refine ⟨(Nat.factorial 11 : ℤ[X]) * (2 * halfHeight) * (2 * halfDiagonal), ?_⟩
    change denominator = (2 * halfWidth) * _
    unfold denominator
    ring
  · refine ⟨(Nat.factorial 11 : ℤ[X]) * (2 * halfWidth) * (2 * halfDiagonal), ?_⟩
    change denominator = (2 * halfHeight) * _
    unfold denominator
    ring
  · refine ⟨(Nat.factorial 11 : ℤ[X]) * (2 * halfWidth) * (2 * halfHeight), ?_⟩
    change denominator = (2 * halfDiagonal) * _
    unfold denominator
    ring

private def radiusInverse (j : Fin 3) : CoefficientRing :=
  invFactor ((![2 * halfWidth, 2 * halfHeight, 2 * halfDiagonal] : Fin 3 → ℤ[X]) j) (radius_dvd j)

private def radiusCofactor : Fin 3 → ℤ[X] :=
  ![(Nat.factorial 11 : ℤ[X]) * (2 * halfHeight) * (2 * halfDiagonal),
    (Nat.factorial 11 : ℤ[X]) * (2 * halfWidth) * (2 * halfDiagonal),
    (Nat.factorial 11 : ℤ[X]) * (2 * halfWidth) * (2 * halfHeight)]

private theorem radiusCofactor_eq (j : Fin 3) : algebraMap ℤ[X] CoefficientRing (radiusCofactor j) =
    algebraMap ℤ[X] CoefficientRing denominator * radiusInverse j := by
  unfold radiusInverse
  apply algebraMap_cofactor
  fin_cases j <;> simp [radiusCofactor, denominator] <;> ring

private def inverseRadius (i j : Fin 4) : CoefficientRing :=
  rectangleReciprocal (radiusInverse 0) (radiusInverse 1) (radiusInverse 2) (i, j)

private def pairCofactor (i j : Fin 4) : ℤ[X] :=
  rectangleReciprocal (radiusCofactor 0) (radiusCofactor 1) (radiusCofactor 2) (i, j)

private theorem pairCofactor_eq (i j : Fin 4) : algebraMap ℤ[X] CoefficientRing (pairCofactor i j) =
    algebraMap ℤ[X] CoefficientRing denominator * inverseRadius i j := by
  fin_cases i <;> fin_cases j <;> simp [pairCofactor, inverseRadius, rectangleReciprocal, radiusCofactor_eq]

private theorem specialize_inverseRadius {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (i j : Fin 4) :
    specialize f t ht (inverseRadius i j) =
      (rectangleReciprocal (2 * (1 - t ^ 2)) (2 * (2 * t)) (2 * (1 + t ^ 2)) (i, j))⁻¹ := by
  fin_cases i <;> fin_cases j <;>
    simp [inverseRadius, rectangleReciprocal, radiusInverse, specialize_invFactor,
      halfWidth, halfHeight, halfDiagonal]

private def scalars : RectangleCoefficientScalars CoefficientRing where
  half := integerInverse 2
  initialInverseCube i j := inverseRadius i j ^ 3
  inverseCubeStep n i j := integerInverse (n + 1) * inverseRadius i j ^ 2
  positionStep n := integerInverse (n + 1) * integerInverse (n + 2)

/-- The scalar cofactors for the denominator-cleared integer recurrence. -/
def integerClearedScalars : RectangleCoefficientScalars ℤ[X] where
  half := integerCofactor 2
  initialInverseCube i j := pairCofactor i j ^ 3
  inverseCubeStep n i j := integerCofactor (n + 1) * pairCofactor i j ^ 2
  positionStep n := integerCofactor (n + 1) * integerCofactor (n + 2)

/-- The cleared cofactors computed directly in the evaluation ring. -/
def clearedScalarsAt {R : Type*} [CommRing R] (t : R) : RectangleCoefficientScalars R :=
  let h := 2 * (1 - t ^ 2)
  let k := 2 * (2 * t)
  let g := 2 * (1 + t ^ 2)
  let integer (n : ℕ) := if 0 < n ∧ n ≤ 11 then (Nat.factorial 11 / n : ℕ) * h * k * g else 0
  let pair (i j : Fin 4) := rectangleReciprocal
    ((Nat.factorial 11 : R) * k * g) ((Nat.factorial 11 : R) * h * g) ((Nat.factorial 11 : R) * h * k) (i, j)
  ⟨integer 2, fun i j => pair i j ^ 3, fun n i j => integer (n + 1) * pair i j ^ 2,
    fun n => integer (n + 1) * integer (n + 2)⟩

/-- The cleared cofactors computed at an integer evaluation base. -/
abbrev integerClearedScalarsAt (t : ℤ) : RectangleCoefficientScalars ℤ := clearedScalarsAt t

theorem integerClearedScalars_eval (t : ℤ) : integerClearedScalars.map (evalRingHom t) = integerClearedScalarsAt t := by
  let h := 2 * (1 - t ^ 2)
  let k := 2 * (2 * t)
  let g := 2 * (1 + t ^ 2)
  have hInt (n : ℕ) : (integerCofactor n).eval t =
      if 0 < n ∧ n ≤ 11 then (Nat.factorial 11 / n : ℕ) * h * k * g else 0 := by
    by_cases hn : 0 < n ∧ n ≤ 11 <;>
      simp [integerCofactor, h, k, g, halfWidth, halfHeight, halfDiagonal, hn]
  have hPair (i j : Fin 4) : (pairCofactor i j).eval t = rectangleReciprocal
      ((Nat.factorial 11 : ℤ) * k * g) ((Nat.factorial 11 : ℤ) * h * g) ((Nat.factorial 11 : ℤ) * h * k) (i, j) := by
    fin_cases i <;> fin_cases j <;>
      simp [pairCofactor, radiusCofactor, rectangleReciprocal, h, k, g, halfWidth, halfHeight, halfDiagonal]
  simp only [integerClearedScalars, integerClearedScalarsAt, clearedScalarsAt, RectangleCoefficientScalars.map, coe_evalRingHom,
    eval_mul, eval_pow, hInt, hPair]
  rfl

theorem integerClearedScalars_eval₂ {R : Type*} [CommRing R] (t : R) :
    integerClearedScalars.map (eval₂RingHom (Int.castRingHom R) t) = clearedScalarsAt t := by
  let h := 2 * (1 - t ^ 2)
  let k := 2 * (2 * t)
  let g := 2 * (1 + t ^ 2)
  let f := eval₂RingHom (Int.castRingHom R) t
  have hInt (n : ℕ) : f (integerCofactor n) =
      if 0 < n ∧ n ≤ 11 then (Nat.factorial 11 / n : ℕ) * h * k * g else 0 := by
    by_cases hn : 0 < n ∧ n ≤ 11 <;>
      simp [integerCofactor, f, h, k, g, halfWidth, halfHeight, halfDiagonal, hn, eval₂_mul]
  have hPair (i j : Fin 4) : f (pairCofactor i j) = rectangleReciprocal
      ((Nat.factorial 11 : R) * k * g) ((Nat.factorial 11 : R) * h * g) ((Nat.factorial 11 : R) * h * k) (i, j) := by
    fin_cases i <;> fin_cases j <;>
      simp [pairCofactor, radiusCofactor, rectangleReciprocal, f, h, k, g, halfWidth, halfHeight, halfDiagonal, eval₂_mul]
  change integerClearedScalars.map f = _
  simp only [integerClearedScalars, clearedScalarsAt, RectangleCoefficientScalars.map, map_mul, map_pow, hInt, hPair]
  rfl

/-- Uniform absolute coefficient bounds for the cofactors of the
integer rectangle recurrence. -/
theorem integerClearedScalars_size :
    let M := CoefficientMagnitude.integerPolynomial
    M.size denominator ≤ 2 ^ 32 ∧ M.size integerClearedScalars.half ≤ 2 ^ 32 ∧
      (∀ i j, M.size (integerClearedScalars.initialInverseCube i j) ≤ 2 ^ 90) ∧
      (∀ n i j, M.size (integerClearedScalars.inverseCubeStep n i j) ≤ 2 ^ 92) ∧
      (∀ n, M.size (integerClearedScalars.positionStep n) ≤ 2 ^ 64) := by
  intro M
  have hX : M.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X
  have hXX : M.size ((X : ℤ[X]) ^ 2) ≤ 1 := (M.pow_le _ _).trans (by simpa using Nat.pow_le_pow_left hX 2)
  have hh : M.size (2 * halfWidth) ≤ 4 :=
    (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) ((M.sub_le _ _).trans (Nat.add_le_add M.one hXX)))
  have hk : M.size (2 * halfHeight) ≤ 4 :=
    (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) ((M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) hX)))
  have hg : M.size (2 * halfDiagonal) ≤ 4 :=
    (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) ((M.add _ _).trans (Nat.add_le_add M.one hXX)))
  have hTriple (w : ℕ) (hw : w ≤ Nat.factorial 11) :
      M.size ((w : ℤ[X]) * (2 * halfWidth) * (2 * halfHeight) * (2 * halfDiagonal)) ≤ 2 ^ 32 := by
    have h₁ := (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le w) hh)
    have h₂ := (M.mul _ _).trans (Nat.mul_le_mul h₁ hk)
    have h₃ := (M.mul _ _).trans (Nat.mul_le_mul h₂ hg)
    exact h₃.trans ((Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right 4 hw))).trans (by decide))
  have hInt (n : ℕ) : M.size (integerCofactor n) ≤ 2 ^ 32 := by
    by_cases hn : 0 < n ∧ n ≤ 11
    · simpa only [integerCofactor, if_pos hn] using hTriple (Nat.factorial 11 / n) (Nat.div_le_self _ _)
    · rw [integerCofactor, if_neg hn, M.zero]
      exact Nat.zero_le _
  have hDouble (x y : ℤ[X]) (hx : M.size x ≤ 4) (hy : M.size y ≤ 4) :
      M.size ((Nat.factorial 11 : ℤ[X]) * x * y) ≤ 2 ^ 30 :=
    ((M.mul _ _).trans (Nat.mul_le_mul ((M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le _) hx)) hy)).trans (by decide)
  have hRadius (j : Fin 3) : M.size (radiusCofactor j) ≤ 2 ^ 30 := by
    fin_cases j
    · exact hDouble _ _ hk hg
    · exact hDouble _ _ hh hg
    · exact hDouble _ _ hh hk
  have hPair (i j : Fin 4) : M.size (pairCofactor i j) ≤ 2 ^ 30 := by
    fin_cases i <;> fin_cases j <;> simp [pairCofactor, rectangleReciprocal, M.zero]
    all_goals exact hRadius _
  refine ⟨hTriple _ le_rfl, hInt 2, ?_, ?_, ?_⟩
  · intro i j
    exact ((M.pow_le _ _).trans (Nat.pow_le_pow_left (hPair i j) _)).trans (by decide)
  · intro n i j
    exact ((M.mul _ _).trans (Nat.mul_le_mul (hInt (n + 1))
      ((M.pow_le _ _).trans (Nat.pow_le_pow_left (hPair i j) _)))).trans (by decide)
  · intro n
    exact ((M.mul _ _).trans (Nat.mul_le_mul (hInt (n + 1)) (hInt (n + 2)))).trans (by decide)

private theorem integerClearedScalars_map : integerClearedScalars.map (algebraMap ℤ[X] CoefficientRing) =
    clearedScalars (algebraMap ℤ[X] CoefficientRing denominator) scalars := by
  simp only [integerClearedScalars, RectangleCoefficientScalars.map, clearedScalars, scalars,
    integerCofactor_eq, pairCofactor_eq, map_mul, map_pow, mul_pow]
  congr 1
  · funext n i j
    ring
  · funext n
    ring

private theorem compute_eq_of_scalars {R : Type*} [CommRing R] (x v : RectanglePositionLayer R)
    (c c' : RectangleCoefficientScalars R) (n : ℕ) (hHalf : c.half = c'.half)
    (hInitial : c.initialInverseCube = c'.initialInverseCube)
    (hCube : ∀ k < n, c.inverseCubeStep k = c'.inverseCubeStep k)
    (hPosition : ∀ k < n, c.positionStep k = c'.positionStep k) :
    compute x v c n = compute x v c' n := by
  induction n with
  | zero =>
    ext k i j
    · rw [compute_zero_position, compute_zero_position]
    · rw [compute_zero_inverseCube, compute_zero_inverseCube, hInitial]
  | succ n ih =>
    have he := ih (fun k hk => hCube k (Nat.lt_succ_of_lt hk))
      (fun k hk => hPosition k (Nat.lt_succ_of_lt hk))
    ext k i j
    · rw [compute_succ_position, compute_succ_position, he]
      simp only [nextPosition, hPosition n (Nat.lt_succ_self n)]
    · rw [compute_succ_inverseCube, compute_succ_inverseCube, he]
      simp only [nextInverseCube, hHalf, hCube n (Nat.lt_succ_self n)]

/-- Inertia polynomials with coefficients in the localized integer
polynomial ring used by the exact rectangle certificate. -/
def inertiaPolynomial (n : ℕ) : MvPolynomial (Fin 4) CoefficientRing :=
  let a := MvPolynomial.C (algebraMap ℤ[X] CoefficientRing halfWidth)
  let b := MvPolynomial.C (algebraMap ℤ[X] CoefficientRing halfHeight)
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  (computeTable x v (scalars.map MvPolynomial.C) n).toState.inertiaCoefficient n

set_option maxHeartbeats 3500000 in
/-- The same localized polynomial specializes to each admissible
complex or modular rectangle through order ten. -/
theorem specialize_inertiaPolynomial {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (n : ℕ) (hn : n ≤ 10) (v : Fin 4 → K) :
    MvPolynomial.eval₂ (specialize f t ht) v (inertiaPolynomial n) =
      MvPolynomial.eval v (rationalRectangleInertiaPolynomial t n) := by
  let e := MvPolynomial.eval₂Hom (specialize f t ht) v
  let p : MvPolynomial (Fin 4) CoefficientRing := MvPolynomial.C (algebraMap ℤ[X] CoefficientRing halfWidth)
  let q : MvPolynomial (Fin 4) CoefficientRing := MvPolynomial.C (algebraMap ℤ[X] CoefficientRing halfHeight)
  let x := rectangleInitialPosition p q
  let w := rectangleInitialVelocity p q (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  let r (i j : Fin 4) := rectangleReciprocal (2 * (1 - t ^ 2)) (2 * (2 * t)) (2 * (1 + t ^ 2)) (i, j)
  change e ((computeTable x w (scalars.map MvPolynomial.C) n).toState.inertiaCoefficient n) = _
  rw [computeTable_toState, inertiaCoefficient_map, compute_map]
  rw [rationalRectangleInertiaPolynomial, eval_rectangleInertiaPolynomial]
  have hX : (fun a i => e (x a i)) = rectangleInitialPosition (1 - t ^ 2) (2 * t) := by
    funext a i
    fin_cases a <;> fin_cases i <;>
      simp [e, x, p, q, halfWidth, halfHeight, rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun a i => e (w a i)) =
      rectangleInitialVelocity (1 - t ^ 2) (2 * t) (v 0) (v 1) (v 2) (v 3) := by
    funext a i
    fin_cases a <;> fin_cases i <;>
      simp [e, w, p, q, halfWidth, halfHeight, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign]
  have hC : (scalars.map MvPolynomial.C).map e = scalars.map (specialize f t ht) := by
    cases scalars
    simp only [RectangleCoefficientScalars.map, e, MvPolynomial.eval₂Hom_C]
  rw [hX, hV, hC]
  congr 1
  apply compute_eq_of_scalars _ _ _ (ofDistances r)
  · change specialize f t ht (integerInverse 2) = _
    rw [specialize_integerInverse f t ht 2 (by decide)]
    rfl
  · funext i j
    simp only [RectangleCoefficientScalars.map, scalars, ofDistances, map_pow, specialize_inverseRadius, r]
  · intro k hk
    funext i j
    simp only [RectangleCoefficientScalars.map, scalars, ofDistances, map_mul, map_pow,
      specialize_inverseRadius, specialize_integerInverse f t ht (k + 1) (by omega),
      Nat.cast_add, Nat.cast_one, mul_inv, inv_pow, r]
  · intro k hk
    simp only [RectangleCoefficientScalars.map, scalars, ofDistances, map_mul,
      specialize_integerInverse f t ht (k + 1) (by omega), specialize_integerInverse f t ht (k + 2) (by omega),
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_inv]

/-- The numerator recurrence runs over integer polynomials in the
rectangle parameter and the four velocity modes. -/
def integerInertiaPolynomial (n : ℕ) : MvPolynomial (Fin 4) ℤ[X] :=
  let a := MvPolynomial.C halfWidth
  let b := MvPolynomial.C halfHeight
  let d := MvPolynomial.C denominator
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  (computeClearedTable d x v (integerClearedScalars.map MvPolynomial.C) n).toState.clearedInertiaCoefficient d n

set_option maxHeartbeats 3600000 in
theorem integerInertiaPolynomial_map (n : ℕ) :
    MvPolynomial.map (algebraMap ℤ[X] CoefficientRing) (integerInertiaPolynomial n) =
      MvPolynomial.C (algebraMap ℤ[X] CoefficientRing denominator) ^ (5 * (n - 1)) * inertiaPolynomial n := by
  let f := algebraMap ℤ[X] CoefficientRing
  let F : MvPolynomial (Fin 4) ℤ[X] →+* MvPolynomial (Fin 4) CoefficientRing := MvPolynomial.map f
  let a : MvPolynomial (Fin 4) ℤ[X] := MvPolynomial.C halfWidth
  let b : MvPolynomial (Fin 4) ℤ[X] := MvPolynomial.C halfHeight
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
  let d : MvPolynomial (Fin 4) ℤ[X] := MvPolynomial.C denominator
  let D : MvPolynomial (Fin 4) CoefficientRing := MvPolynomial.C (f denominator)
  change F ((computeClearedTable d x v (integerClearedScalars.map MvPolynomial.C) n).toState.clearedInertiaCoefficient d n) = _
  rw [computeClearedTable_toState, clearedInertiaCoefficient_map, computeCleared_map]
  have hFD : F d = D := MvPolynomial.map_C _ _
  have hX : (fun j i => F (x j i)) = rectangleInitialPosition (MvPolynomial.C (f halfWidth))
      (MvPolynomial.C (f halfHeight)) := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [F, x, a, b, rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun j i => F (v j i)) = rectangleInitialVelocity (MvPolynomial.C (f halfWidth))
      (MvPolynomial.C (f halfHeight)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [F, v, a, b, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign]
  have hC : (integerClearedScalars.map MvPolynomial.C).map F = (integerClearedScalars.map f).map MvPolynomial.C := by
    cases integerClearedScalars
    simp only [RectangleCoefficientScalars.map, F, MvPolynomial.map_C]
  have hMap : (clearedScalars (f denominator) scalars).map MvPolynomial.C =
      clearedScalars D (scalars.map MvPolynomial.C) := by
    cases scalars
    simp only [RectangleCoefficientScalars.map, clearedScalars, map_mul, map_pow, D]
  rw [hFD, hX, hV, hC, integerClearedScalars_map, hMap, clearedInertiaCoefficient_computeCleared]
  simp only [inertiaPolynomial, computeTable_toState]
  rfl

/-- A root of the rational rectangle test also annihilates the
integer-coefficient recurrence. The displayed denominator power gives
the exact relation between the two computations. -/
theorem specialize_integerInertiaPolynomial {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (n : ℕ) (hn : n ≤ 10) (v : Fin 4 → K) :
    MvPolynomial.eval₂ (eval₂RingHom f t) v (integerInertiaPolynomial n) =
      (denominator.eval₂ f t) ^ (5 * (n - 1)) * MvPolynomial.eval v (rationalRectangleInertiaPolynomial t n) := by
  have hComp : (specialize f t ht).comp (algebraMap ℤ[X] CoefficientRing) = eval₂RingHom f t :=
    RingHom.ext (specialize_algebraMap f t ht)
  rw [← hComp, ← MvPolynomial.eval₂_map, integerInertiaPolynomial_map]
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, specialize_algebraMap,
    specialize_inertiaPolynomial f t ht n hn v]

set_option maxHeartbeats 3500000 in
/-- The integer recurrence also specializes with a supplied constant
force factor. This permits a time rescaling before substituting the
squared checkerboard velocities. -/
theorem specialize_integerClearedInertiaWithForce {K : Type*} [Field K] (f : ℤ →+* K) (t : K)
    (ht : denominator.eval₂ f t ≠ 0) (n : ℕ) (hn : n ≤ 10) (x v : RectanglePositionLayer K) (force : K) :
    let e := eval₂RingHom f t
    let D := e denominator
    let r (i j : Fin 4) := rectangleReciprocal (2 * (1 - t ^ 2)) (2 * (2 * t)) (2 * (1 + t ^ 2)) (i, j)
    (computeClearedTable D x v (scalarsWithForce (integerClearedScalars.map e) force) n).toState.clearedInertiaCoefficient D n =
      D ^ (5 * (n - 1)) * (compute x v (scalarsWithForce (ofDistances r) force) n).inertiaCoefficient n := by
  intro e D r
  let ev := specialize f t ht
  let c := scalars.map ev
  let c' := ofDistances r
  have hD : ev (algebraMap ℤ[X] CoefficientRing denominator) = D := specialize_algebraMap f t ht _
  have hMap : integerClearedScalars.map e = (integerClearedScalars.map (algebraMap ℤ[X] CoefficientRing)).map ev := by
    cases integerClearedScalars
    simp only [RectangleCoefficientScalars.map, ev, specialize_algebraMap]
    rfl
  have hClear : (clearedScalars (algebraMap ℤ[X] CoefficientRing denominator) scalars).map ev =
      clearedScalars D c := by
    change _ = clearedScalars D (scalars.map ev)
    cases scalars
    simp only [RectangleCoefficientScalars.map, clearedScalars, map_mul, map_pow, hD]
  have hForce : scalarsWithForce (clearedScalars D c) force = clearedScalars D (scalarsWithForce c force) := by
    cases c
    simp only [scalarsWithForce, clearedScalars]
    congr 1
    funext i j
    ring
  rw [computeClearedTable_toState, hMap, integerClearedScalars_map, hClear, hForce,
    clearedInertiaCoefficient_computeCleared]
  have hCompute : compute x v (scalarsWithForce c force) n = compute x v (scalarsWithForce c' force) n := by
    apply compute_eq_of_scalars
    · change ev (integerInverse 2) = (2 : K)⁻¹
      exact specialize_integerInverse f t ht 2 (by decide)
    · funext i j
      simp only [c, c', RectangleCoefficientScalars.map, scalarsWithForce, scalars, ofDistances, map_pow,
        ev, specialize_inverseRadius, r]
    · intro k hk
      funext i j
      simp only [c, c', RectangleCoefficientScalars.map, scalarsWithForce, scalars, ofDistances, map_mul, map_pow,
        ev, specialize_inverseRadius, specialize_integerInverse f t ht (k + 1) (by omega),
        Nat.cast_add, Nat.cast_one, mul_inv, inv_pow, r]
    · intro k hk
      simp only [c, c', RectangleCoefficientScalars.map, scalarsWithForce, scalars, ofDistances, map_mul,
        ev, specialize_integerInverse f t ht (k + 1) (by omega), specialize_integerInverse f t ht (k + 2) (by omega),
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_inv]
  rw [hCompute]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
