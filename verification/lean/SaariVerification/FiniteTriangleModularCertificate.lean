import SaariVerification.FiniteTriangleModularGrid

namespace SaariVerification

open Polynomial

/-- Exact residue data and coefficient lists for the two-stage finite
triangle resultant certificate. -/
structure TriangleModularCertificate (p : ℕ) where
  data : TriangleExteriorPolynomialData (ZMod p)
  jetTwo : List (List (ZMod p))
  jetFour : List (List (ZMod p))
  jetSix : List (List (ZMod p))
  resultantFour : List (ZMod p)
  resultantSix : List (ZMod p)
  bezoutFour : List (ZMod p)
  bezoutSix : List (ZMod p)

namespace TriangleModularCertificate

variable {p : ℕ}

def CoefficientBounds (W : TriangleModularCertificate p) : Prop :=
  W.jetTwo.length ≤ 3 ∧ W.jetTwo.all (fun r => decide (r.length ≤ 4)) = true ∧
    W.jetFour.length ≤ 5 ∧ W.jetFour.all (fun r => decide (r.length ≤ 6)) = true ∧
    W.jetSix.length ≤ 7 ∧ W.jetSix.all (fun r => decide (r.length ≤ 8)) = true ∧
    W.resultantFour.length ≤ 15 ∧ W.resultantSix.length ≤ 21 ∧ W.resultantFour.getD 14 0 ≠ 0

def BezoutCheck (W : TriangleModularCertificate p) : Prop :=
  ∀ i : Fin (max (W.resultantFour.length + W.bezoutFour.length)
      (W.resultantSix.length + W.bezoutSix.length) + 1),
    coefficientConvolution W.resultantFour W.bezoutFour i.val +
      coefficientConvolution W.resultantSix W.bezoutSix i.val = if i.val = 0 then 1 else 0

structure Verified [Fact p.Prime] (W : TriangleModularCertificate p) : Prop where
  dimensions : W.CoefficientBounds
  jetTwo : TriangleExteriorPolynomialData.PotentialGridCheck p W.data 2 W.jetTwo
  jetFour : TriangleExteriorPolynomialData.PotentialGridCheck p W.data 4 W.jetFour
  jetSix : TriangleExteriorPolynomialData.PotentialGridCheck p W.data 6 W.jetSix
  four : TriangleExteriorPolynomialData.ResultantGridCheck p 4 14 W.jetTwo W.jetFour W.resultantFour
  six : TriangleExteriorPolynomialData.ResultantGridCheck p 6 20 W.jetTwo W.jetSix W.resultantSix
  bezout : W.BezoutCheck

private theorem coefficientBounds_from_all {F : Type*} (rows : List (List F)) (n : ℕ)
    (h : rows.all (fun r => decide (r.length ≤ n)) = true) :
    ∀ w ∈ rows, w.length ≤ n := by
  intro w hw
  exact of_decide_eq_true ((List.all_eq_true.mp h) w hw)

private theorem prefix_restrict {F : Type*} [CommRing F] {C B : TriangleJetScalars F}
    (h : TriangleJetScalars.AgreeThrough 7 C B) (m : ℕ) (hm : m ≤ 7) :
    TriangleJetScalars.AgreeThrough m C B :=
  ⟨h.half, h.third, h.quarter, h.threeEighths, fun d hd hl => h.plus d hd (hl.trans hm),
    fun d hd hl => h.minus d hd (hl.trans hm)⟩

set_option maxHeartbeats 9200000 in
/-- Every matrix entry and coprimality witness in a verified certificate
is linked to the specialized generic recurrence. -/
theorem Verified.resultantObstruction_ne_zero {R : Type*} [CommRing R] [Fact p.Prime]
    (hp : 20 < p) (W : TriangleModularCertificate p) (hW : W.Verified)
    (f : R →+* ZMod p) (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (hData : P.mapValues f = W.data)
    (hScalars : TriangleJetScalars.AgreeThrough 7 (C.map f) (TriangleJetScalars.ofField (ZMod p))) :
    f (P.resultantObstruction C) ≠ 0 := by
  have hp₂ : 2 < p := by omega
  obtain ⟨hL₂, hW₂, hL₄, hW₄, hL₆, hW₆, hG₄, hG₆, hLead⟩ := hW.dimensions
  have h₂ := TriangleExteriorPolynomialData.potentialPolynomial_map_eq_of_grid p hp₂ f C P 2 (by decide)
    (prefix_restrict hScalars _ (by decide)) (by omega) W.jetTwo hL₂
    (coefficientBounds_from_all _ _ hW₂) (hData.symm ▸ hW.jetTwo)
  have h₄ := TriangleExteriorPolynomialData.potentialPolynomial_map_eq_of_grid p hp₂ f C P 4 (by decide)
    (prefix_restrict hScalars _ (by decide)) (by omega) W.jetFour hL₄
    (coefficientBounds_from_all _ _ hW₄) (hData.symm ▸ hW.jetFour)
  have h₆ := TriangleExteriorPolynomialData.potentialPolynomial_map_eq_of_grid p hp₂ f C P 6 (by decide)
    (prefix_restrict hScalars _ (by decide)) (by omega) W.jetSix hL₆
    (coefficientBounds_from_all _ _ hW₆) (hData.symm ▸ hW.jetSix)
  have hh₄ := TriangleExteriorPolynomialData.angularResultant_map_eq_of_grid p hp₂ f C P 4 14
    (P.angularResultant_four_degree C) (by omega) W.jetTwo W.jetFour W.resultantFour h₂ h₄ hG₄ hW.four
  have hh₆ := TriangleExteriorPolynomialData.angularResultant_map_eq_of_grid p hp₂ f C P 6 20
    (P.angularResultant_six_degree C) hp W.jetTwo W.jetSix W.resultantSix h₂ h₆ hG₆ hW.six
  apply P.resultantObstruction_ne_zero_of_coprime f C
  · rw [hh₄]
    apply le_antisymm (natDegree_polynomialOfCoefficients_le _ _ hG₄)
    apply le_natDegree_of_ne_zero
    rwa [coeff_polynomialOfCoefficients]
  · rw [hh₄, hh₆]
    exact coprime_of_bezout_coefficients _ _ _ _ hW.bezout

end TriangleModularCertificate

end SaariVerification
