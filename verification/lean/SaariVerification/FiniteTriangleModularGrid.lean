import SaariVerification.CoefficientListReplay
import SaariVerification.FiniteTriangleModularPotentialReplay
import SaariVerification.FiniteTriangleResultantObstruction
import SaariVerification.PolynomialSampleReplay

namespace SaariVerification

open Polynomial
open scoped BigOperators

private def residueSamples (p count offset : ℕ) : Finset (ZMod p) :=
  Finset.univ.image fun i : Fin count => ((i.val + offset : ℕ) : ZMod p)

private theorem residueSamples_card (p count offset : ℕ) (hp : count + offset ≤ p) :
    (residueSamples p count offset).card = count := by
  unfold residueSamples
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have hi := i.isLt; omega),
      ZMod.val_natCast_of_lt (by have hj := j.isLt; omega)] at he
  exact Fin.ext (Nat.add_right_cancel he)

namespace TriangleExteriorPolynomialData

/-- The coefficient rows must give the same potential on the finite grid. -/
def PotentialGridCheck (p : ℕ) (D : TriangleExteriorPolynomialData (ZMod p))
    (j : ℕ) (rows : List (List (ZMod p))) : Prop :=
  ∀ h : Fin (j + 2), ∀ ℓ : Fin (j + 1),
    D.modularPotentialValue p (((h.val + 1 : ℕ) : ZMod p)) (ℓ.val : ZMod p) j =
      hornerCoefficients (ℓ.val : ZMod p) (rows.map (hornerCoefficients ((h.val + 1 : ℕ) : ZMod p)))

set_option maxHeartbeats 9700000 in
/-- A verified grid determines the actual specialization of the angular
potential polynomial. -/
theorem potentialPolynomial_map_eq_of_grid {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f : R →+* ZMod p)
    (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0)
    (hC : TriangleJetScalars.AgreeThrough (max 4 (j + 1)) (C.map f) (TriangleJetScalars.ofField (ZMod p)))
    (hField : j + 2 < p) (rows : List (List (ZMod p)))
    (hRows : rows.length ≤ j + 1) (hColumns : ∀ w ∈ rows, w.length ≤ j + 2)
    (hGrid : PotentialGridCheck p (P.mapValues f) j rows) :
    (P.potentialPolynomial C j).map (Polynomial.mapRingHom f) = bivariateOfCoefficientRows rows := by
  let hValues := residueSamples p (j + 2) 1
  let lValues := residueSamples p (j + 1) 0
  have hH : j + 1 < hValues.card := by
    simpa only [hValues, residueSamples_card p (j + 2) 1 (by omega)] using Nat.lt_succ_self (j + 1)
  have hL : j < lValues.card := by
    simpa only [lValues, residueSamples_card p (j + 1) 0 (by omega)] using Nat.lt_succ_self j
  have hDeg : (bivariateOfCoefficientRows rows).natDegree ≤ j :=
    natDegree_polynomialOfCoefficients_le _ _ (by simpa only [List.length_map] using hRows)
  apply bivariate_eq_of_sample_values _ _ hValues lValues j (j + 1) hH hL
    (natDegree_map_le.trans (potentialPolynomial_angularDegree_le C P j)) hDeg
  · intro i
    rw [coeff_map]
    refine natDegree_map_le.trans ?_
    by_cases hi : (P.potentialPolynomial C j).coeff i = 0
    · simp [hi]
    · have hh := potentialPolynomial_totalDegree_le C P j hj i hi
      omega
  · intro i
    rw [coeff_bivariateOfCoefficientRows]
    apply natDegree_polynomialOfCoefficients_le
    by_cases hi : i < rows.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hColumns _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (le_of_not_gt hi)]
      simp
  · intro h hh l hl
    obtain ⟨hi, _, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨li, _, rfl⟩ := Finset.mem_image.mp hl
    let v := ((hi.val + 1 : ℕ) : ZMod p)
    let w := (li.val : ZMod p)
    have hv : v ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      change (((hi.val + 1 : ℕ) : ZMod p) : ZMod p).val = (0 : ZMod p).val at he
      rw [ZMod.val_natCast_of_lt (by have hv := hi.isLt; omega), ZMod.val_zero] at he
      omega
    let u := Units.mk0 v hv
    have hHom : (evalRingHom v).comp (Polynomial.mapRingHom f) = eval₂RingHom f (u : ZMod p) := by
      apply RingHom.ext
      intro q
      exact (eval_map f v : (q.map f).eval v = q.eval₂ f v)
    change ((P.potentialPolynomial C j).map (Polynomial.mapRingHom f)).eval₂ (evalRingHom v) w =
      (bivariateOfCoefficientRows rows).eval₂ (evalRingHom v) w
    rw [eval₂_map, hHom, potentialPolynomial_eval₂_eq_modularPotentialValue p hp _ _ _ _ _ _ hj hC,
      eval_bivariateOfCoefficientRows]
    exact hGrid hi li

/-- Replay the angular determinant at one scale value. -/
def angularResultantValue (p : ℕ) [Fact p.Prime] (j : ℕ) (left right : List (List (ZMod p))) (x : ZMod p) :
    ZMod p :=
  fieldDeterminantWithInv (zmodFermatInverse p) (2 + j)
    (shiftedCoefficientMatrix (left.map (hornerCoefficients x)) (right.map (hornerCoefficients x)) 2 j)

/-- The resultant coefficient list is checked at one more point than its degree. -/
def ResultantGridCheck (p : ℕ) [Fact p.Prime] (j bound : ℕ)
    (left right : List (List (ZMod p))) (resultant : List (ZMod p)) : Prop :=
  ∀ h : Fin (bound + 1), angularResultantValue p j left right (h.val : ZMod p) =
    hornerCoefficients (h.val : ZMod p) resultant

set_option maxHeartbeats 10200000 in
theorem angularResultant_map_eq_of_grid {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f : R →+* ZMod p)
    (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j bound : ℕ)
    (hBound : (P.angularResultant C j).natDegree ≤ bound) (hField : bound < p)
    (left right : List (List (ZMod p))) (resultant : List (ZMod p))
    (hl : (P.potentialPolynomial C 2).map (Polynomial.mapRingHom f) = bivariateOfCoefficientRows left)
    (hr : (P.potentialPolynomial C j).map (Polynomial.mapRingHom f) = bivariateOfCoefficientRows right)
    (hLength : resultant.length ≤ bound + 1) (hGrid : ResultantGridCheck p j bound left right resultant) :
    (P.angularResultant C j).map f = polynomialOfCoefficients resultant := by
  let hValues := residueSamples p (bound + 1) 0
  have hCard : bound < hValues.card := by
    simpa only [hValues, residueSamples_card p (bound + 1) 0 (by omega)] using Nat.lt_succ_self bound
  have he :
      (P.angularResultant C j).map f =
        (polynomialSylvesterMatrix (bivariateOfCoefficientRows left) (bivariateOfCoefficientRows right) 2 j).det := by
    unfold angularResultant
    change Polynomial.mapRingHom f (polynomialSylvesterMatrix (P.potentialPolynomial C 2)
      (P.potentialPolynomial C j) 2 j).det = _
    rw [RingHom.map_det, polynomialSylvesterMatrix_map, hl, hr]
  apply polynomial_eq_of_sample_values _ _ hValues bound hCard (natDegree_map_le.trans hBound)
    (natDegree_polynomialOfCoefficients_le _ _ hLength)
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  let w := (i.val : ZMod p)
  change ((P.angularResultant C j).map f).eval w = _
  rw [he, eval_polynomialOfCoefficients]
  change evalRingHom w (polynomialSylvesterMatrix (bivariateOfCoefficientRows left)
    (bivariateOfCoefficientRows right) 2 j).det = _
  rw [RingHom.map_det, polynomialSylvesterMatrix_map]
  simp only [bivariateOfCoefficientRows, map_polynomialOfCoefficients, List.map_map, Function.comp_def,
    coe_evalRingHom, eval_polynomialOfCoefficients, ← shiftedCoefficientMatrix_eq]
  exact (fieldDeterminantWithInv_eq _ (zmodFermatInverse_eq p hp) _ _).symm.trans (hGrid i)

end TriangleExteriorPolynomialData

end SaariVerification
