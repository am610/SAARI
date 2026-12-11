import SaariVerification.RectangleTwoSquareRecurrence
import SaariVerification.RectangleRecurrenceBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

private noncomputable abbrev M := CoefficientMagnitude.integerPolynomial

private noncomputable def firstMagnitude (p : ℤ[X]) (P : ℕ) (hp : coefficientAbsSum p ≤ P ^ 2) :=
  M.squareExtension p P hp

private noncomputable def twoSquareMagnitude (p q : ℤ[X]) (P Q : ℕ)
    (hp : coefficientAbsSum p ≤ P ^ 2) (hq : coefficientAbsSum q ≤ Q ^ 2) : CoefficientMagnitude (TwoSquareRing p q) :=
  (firstMagnitude p P hp).squareExtension (SquareExtension.C q) Q (by
    rw [firstMagnitude, CoefficientMagnitude.squareExtension_C_size]
    exact hq)

private theorem twoSquareMagnitude_C (p q : ℤ[X]) (P Q : ℕ)
    (hp : coefficientAbsSum p ≤ P ^ 2) (hq : coefficientAbsSum q ≤ Q ^ 2) (r : ℤ[X]) :
    (twoSquareMagnitude p q P Q hp hq).size (twoSquareEmbed p q r) = coefficientAbsSum r := by
  simp [twoSquareMagnitude, firstMagnitude, twoSquareEmbed]
  rfl

def twoSquareScalarBounds (U : ℕ) : ScalarMagnitudeBounds := ⟨2 ^ 32, 2 ^ 32, U ^ 2 * 2 ^ 90, 2 ^ 92, 2 ^ 64⟩

def twoSquareInertiaBound (P Q U n : ℕ) : ℕ :=
  inertiaMagnitudeBound (twoSquareScalarBounds U).denominator
    (computeMagnitudeBounds (twoSquareScalarBounds U) 2 (3 * max P Q) n) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem twoSquareRemainder_magnitude_le (p q τ : ℤ[X]) (P Q U : ℕ)
    (hp : coefficientAbsSum p ≤ P ^ 2) (hq : coefficientAbsSum q ≤ Q ^ 2) (hτ : coefficientAbsSum τ ≤ U)
    (i j : Fin 4) (n : ℕ) :
    (twoSquareMagnitude p q P Q hp hq).size (integerTwoSquareRemainder p q τ i j n) ≤ twoSquareInertiaBound P Q U n := by
  let L := twoSquareMagnitude p q P Q hp hq
  let E := twoSquareEmbed p q
  let a := E (1 - X ^ 2)
  let b := E (2 * X)
  let v := (SquareExtension.C SquareExtension.root : TwoSquareRing p q)
  let w := (SquareExtension.root : TwoSquareRing p q)
  let V := max P Q
  let c := scalarsWithForce (integerClearedScalars.map E) (E τ ^ 2)
  have hE (r : ℤ[X]) : L.size (E r) = coefficientAbsSum r := twoSquareMagnitude_C p q P Q hp hq r
  have hX : M.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X
  have hXX : M.size ((X : ℤ[X]) ^ 2) ≤ 1 := by
    rw [pow_two]
    exact (M.mul X X).trans (Nat.mul_le_mul hX hX)
  have ha : L.size a ≤ 2 := by
    change L.size (E (1 - X ^ 2)) ≤ _
    rw [hE]
    exact (M.sub_le _ _).trans (Nat.add_le_add M.one hXX)
  have hb : L.size b ≤ 2 := by
    change L.size (E (2 * X)) ≤ _
    rw [hE]
    exact (M.mul _ _).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul (M.natCast_le 2) hX)
  have hXa (k : Fin 4) : L.size (rectangleX a k) ≤ 2 := by
    fin_cases k <;> simp [rectangleX, L.neg, ha]
  have hYb (k : Fin 4) : L.size (rectangleY b k) ≤ 2 := by
    fin_cases k <;> simp [rectangleY, L.neg, hb]
  have hSign (k : Fin 4) : L.size (rectangleSign k) ≤ 1 := by
    fin_cases k <;> simp [rectangleSign, L.neg, L.one]
  have hPos (k : Fin 2) (l : Fin 4) : L.size (rectangleInitialPosition a b k l) ≤ 2 := by
    fin_cases k
    · exact hXa l
    · exact hYb l
  have hRootP : L.size v ≤ P := by
    change (twoSquareMagnitude p q P Q hp hq).size (SquareExtension.C SquareExtension.root) ≤ P
    rw [twoSquareMagnitude, CoefficientMagnitude.squareExtension_C_size, firstMagnitude]
    exact M.squareExtension_root_le p P hp
  have hRootQ : L.size w ≤ Q := CoefficientMagnitude.squareExtension_root_le _ _ _ _
  have hMode (k : Fin 4) : L.size (twoVelocityModes i j v w k) ≤ V := by
    unfold twoVelocityModes
    split_ifs
    · exact hRootP.trans (le_max_left _ _)
    · exact hRootQ.trans (le_max_right _ _)
    · rw [L.zero]; exact Nat.zero_le _
  have hVel (k : Fin 2) (l : Fin 4) : L.size (twoModeVelocity a b v w i j k l) ≤ 3 * V := by
    fin_cases k
    · change L.size (twoVelocityModes i j v w 0 * rectangleY b l + twoVelocityModes i j v w 2 * rectangleSign l) ≤ _
      apply (L.add _ _).trans
      have h := Nat.add_le_add ((L.mul _ _).trans (Nat.mul_le_mul (hMode 0) (hYb l)))
        ((L.mul _ _).trans (Nat.mul_le_mul (hMode 2) (hSign l)))
      exact h.trans (by omega)
    · change L.size (twoVelocityModes i j v w 1 * rectangleX a l + twoVelocityModes i j v w 3 * rectangleSign l) ≤ _
      apply (L.add _ _).trans
      have h := Nat.add_le_add ((L.mul _ _).trans (Nat.mul_le_mul (hMode 1) (hXa l)))
        ((L.mul _ _).trans (Nat.mul_le_mul (hMode 3) (hSign l)))
      exact h.trans (by omega)
  obtain ⟨hDen, hHalf, hInitial, hCube, hStep⟩ := integerClearedScalars_size
  have hInitial' (i j : Fin 4) : L.size (c.initialInverseCube i j) ≤ (twoSquareScalarBounds U).initialCube := by
    change L.size ((E τ) ^ 2 * E (integerClearedScalars.initialInverseCube i j)) ≤ U ^ 2 * 2 ^ 90
    apply (L.mul _ _).trans
    apply Nat.mul_le_mul
    · apply (L.pow_le _ 2).trans
      rw [hE]
      exact Nat.pow_le_pow_left hτ 2
    · rw [hE]
      exact hInitial i j
  change L.size ((computeClearedTable (E denominator) (rectangleInitialPosition a b)
    (twoModeVelocity a b v w i j) c n).toState.clearedInertiaCoefficient (E denominator) n) ≤ _
  rw [computeClearedTable_toState]
  refine clearedInertiaCoefficient_magnitude_le L (twoSquareScalarBounds U) (E denominator)
    (rectangleInitialPosition a b) (twoModeVelocity a b v w i j) c 2 (3 * V) ?_ hPos hVel hInitial' ?_ ?_ ?_ n
  · simpa only [hE, twoSquareScalarBounds] using hDen
  · simpa only [c, scalarsWithForce, RectangleCoefficientScalars.map, hE, twoSquareScalarBounds] using hHalf
  · intro k i j
    simpa only [c, scalarsWithForce, RectangleCoefficientScalars.map, hE, twoSquareScalarBounds] using hCube k i j
  · intro k
    simpa only [c, scalarsWithForce, RectangleCoefficientScalars.map, hE, twoSquareScalarBounds] using hStep k

theorem twoSquareRemainder_coefficients_bound (p q τ : ℤ[X]) (P Q U : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) (hp : coefficientAbsSum p ≤ P ^ 2) (hq : coefficientAbsSum q ≤ Q ^ 2)
    (hτ : coefficientAbsSum τ ≤ U) (i j : Fin 4) (n : ℕ) :
    let a := integerTwoSquareRemainder p q τ i j n
    coefficientAbsSum a.constant.constant ≤ twoSquareInertiaBound P Q U n ∧
      coefficientAbsSum a.constant.linear ≤ twoSquareInertiaBound P Q U n ∧
      coefficientAbsSum a.linear.constant ≤ twoSquareInertiaBound P Q U n ∧
      coefficientAbsSum a.linear.linear ≤ twoSquareInertiaBound P Q U n := by
  intro a
  have h := twoSquareRemainder_magnitude_le p q τ P Q U hp hq hτ i j n
  change (coefficientAbsSum a.constant.constant + coefficientAbsSum a.constant.linear * P) +
    (coefficientAbsSum a.linear.constant + coefficientAbsSum a.linear.linear * P) * Q ≤ _ at h
  have hw (n : ℕ) : n ≤ n * P := by simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ P from hP)
  have hz (n : ℕ) : n ≤ n * Q := by simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ Q from hQ)
  exact ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h),
    (hw _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans h)),
    (Nat.le_add_right _ _).trans ((hz _).trans ((Nat.le_add_left _ _).trans h)),
    (hw _).trans ((Nat.le_add_left _ _).trans ((hz _).trans ((Nat.le_add_left _ _).trans h)))⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate
