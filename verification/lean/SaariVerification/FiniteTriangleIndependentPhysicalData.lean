import SaariVerification.FiniteTriangleIndependentPhysicalShape
import SaariVerification.FiniteTrianglePhysicalFactoredData

namespace SaariVerification.IndependentPhysicalShape

open TriangleCoefficient TriangleExteriorPolynomialData.Factored

noncomputable section

variable {R : Type*} [CommRing R]

def slopeFactors (f : A →+* R) (q : R) := factors (f chartRatio) (f chartOrdinate) q

/-- The independent conic coefficients with the reciprocal of the combined
slope denominator supplied as a separate input. -/
def slopeData (f : A →+* R) (q di : R) : TriangleExteriorPolynomialData R :=
  data (f ∘ column plusEdge) (f ∘ column minusEdge) (f ∘ reciprocals)
    (f (1+plusEdge)) (f invDifference) (f invPairing) (f (scalar (1/4))) (slopeFactors f q) di

private theorem difference_base (r d : R) : r+1+d-r = 1+d := by ring

private theorem mapped_sub {S : Type*} [CommRing S] (f : R →+* S) (a b : R) :
    f (a-b) = f a - f b := map_sub f _ _

private theorem difference02 : column plusEdge 2 - column plusEdge 0 = 1+plusEdge := by
  exact difference_base _ _

private theorem difference12 : column plusEdge 2 - column plusEdge 1 = plusEdge := by
  exact add_sub_cancel_left _ _

private theorem map_pairing {S : Type*} [CommRing S] (g : R →+* S) (y r : Fin 3 → R) :
    g (TriangleJetSeed.secondPlusDeterminant y r) =
      TriangleJetSeed.secondPlusDeterminant (g ∘ y) (g ∘ r) := by
  simp [TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, Function.comp_def]

theorem map_slopeData {R T : Type*} [CommRing R] [CommRing T]
    (f : A →+* R) (g : R →+* T) (q di : R) :
    (slopeData f q di).mapValues g = slopeData (g.comp f) (g q) (g di) := by
  unfold slopeData
  rw [map_data]
  have h : g ∘ slopeFactors f q = slopeFactors (g.comp f) (g q) :=
    funext fun i => map_factors g _ _ _ i
  rw [h]
  rfl

theorem slopeData_specialize {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    let f := evaluate a ha
    let p := terminalColumns true a
    let den := denominator (slopeFactors f q)
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      den ≠ 0 ∧ slopeData f q den⁻¹ = conicFieldData p.1 p.2.1 p.2.2 q := by
  intro f p den hg
  have hp := evaluate_columns a ha
  change p = (f ∘ column plusEdge, f ∘ column minusEdge, f ∘ reciprocals) at hp
  rw [hp] at hg ⊢
  let x := f ∘ column plusEdge
  let y := f ∘ column minusEdge
  let z := f ∘ reciprocals
  have hd : x 2 - x 0 = f (1+plusEdge) := (mapped_sub f _ _).symm.trans (congrArg f difference02)
  have he : x 2 - x 1 = f plusEdge := (mapped_sub f _ _).symm.trans (congrArg f difference12)
  have h₁ := congrArg f difference_inverse_eq
  rw [map_mul, map_one, ← hd] at h₁
  have hi : f invDifference = (x 2-x 0)⁻¹ := (inv_eq_of_mul_eq_one_right h₁).symm
  have ht := congrArg f chart_ratio_eq
  rw [map_mul, hi, ← he] at ht
  have ht' : f chartRatio = ((x 2-x 0)/(x 2-x 1))⁻¹ := by rw [← ht, inv_div, div_eq_mul_inv]
  have ho := congrArg f chart_ordinate_eq
  rw [map_mul, hi] at ho
  have ho' : f chartOrdinate = x 2 / (x 2-x 0) := by rw [div_eq_mul_inv]; exact ho.symm
  have hpair := congrArg f pairing_inverse_eq
  rw [map_mul, map_one, map_pairing] at hpair
  have hpi : f invPairing = (TriangleJetSeed.secondPlusDeterminant y z)⁻¹ := (inv_eq_of_mul_eq_one_right hpair).symm
  have hr : f.comp scalar = Rat.castHom K := Subsingleton.elim _ _
  have hquarter : f (scalar (1/4)) = (1/4 : K) := by
    change (f.comp scalar) (1/4) = _
    rw [hr, map_div₀, map_one, map_ofNat]
  have hf := specialize x y z q hg
  change denominator (slopeFactors f q) ≠ 0 ∧ slopeData f q (denominator (slopeFactors f q))⁻¹ = conicFieldData x y z q
  unfold slopeData slopeFactors
  rw [ht',ho',← hd,hi,hpi,hquarter]
  exact hf

end
end SaariVerification.IndependentPhysicalShape
