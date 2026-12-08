import SaariVerification.FiniteTriangleIndependentIntegerGrid
import SaariVerification.TriangleJetReplayTable

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open Polynomial TriangleCoefficient TriangleJetCoefficients
noncomputable section

/-- A precomputed coefficient vector in the profile generator. Each of
its twelve entries is a polynomial in the slope with an integer numerator. -/
def polynomialVector (denMinusOne : ℕ) (rows : List (List ℤ)) : B :=
  let cs (i : Fin 12) := rows.getD i.val []
  let n : ProfileSlope.Digits coefficients radix radius :=
    { poly := DenseMonicQuotient.ofFn fun i => polynomialOfCoefficients (cs i)
      sample := ScalarVectorPolynomialModel.ofVector coefficients
        (DenseMonicQuotient.ofFn fun i => hornerCoefficients radix (cs i))
      bound := ∑ i, ((cs i).map Int.natAbs).sum * radius^i.val
      sampled := by
        apply DenseMonicQuotient.ext
        intro i
        change (DenseMonicQuotient.map _ _ (DenseMonicQuotient.ofFn _)).coeffs i = (DenseMonicQuotient.ofFn (h := coefficients) _).coeffs i
        simp only [DenseMonicQuotient.map_coeffs,DenseMonicQuotient.coeffs_ofFn,coe_evalRingHom,eval_polynomialOfCoefficients]
      bounded := by
        unfold ProfilePolynomialWeight.size ProfilePolynomialWeight.weight
        simp only [DenseMonicQuotient.coeffs_ofFn]
        exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (coefficientAbsSum_polynomialOfCoefficients_le _)) }
  ProfileSlope.mk ⟨n,denMinusOne+1,Nat.succ_ne_zero _⟩

def entry (exponent denMinusOne : ℕ) (rows : List (List ℤ)) : Frac :=
  PowerDenominatorFraction.mk den (polynomialVector denMinusOne rows,exponent)

def scalars := (TriangleJetScalars.ofField ℚ).map rational

def seedAt (s t : Fin 7) : TriangleJetSeed Frac :=
  let h : ℚ := s.val+1
  let hi := rational h⁻¹
  TriangleJetSeed.ofExteriorWithPrefixReplay scalars conic.x conic.y conic.innerReciprocal
    (fun i => conic.exteriorFactor i*hi) conic.a ((rational h)^2*conic.bScale) (rational (t.val : ℚ))
    conic.aInv (hi^2*conic.bScaleInv) conic.pairingInv

theorem row_eq {K : Type*} (x y : Row K)
    (hx : x.x = y.x) (hy : x.y = y.y) (hp : x.wPlus = y.wPlus) (hm : x.wMinus = y.wMinus)
    (hr : x.r = y.r) (he : x.e = y.e) : x = y := by
  cases x; cases y; congr

theorem replay_of_rows (s t : Fin 7) (table : Array (Row Frac)) (n : ℕ)
    (h0 : (ofReplayTable table).rowAt 0 = (ofSeed (seedAt s t)).rowAt 0)
    (hs : ∀ m < n, (ofReplayTable table).rowAt (m+1) =
      (stepWith scalars (seedAt s t) (ofReplayTable table) m).rowAt (m+1)) :
    AgreeThrough n (ofReplayTable table) (calculateWith scalars (seedAt s t) n) :=
  replayWithTable_agrees_of_rows scalars (seedAt s t) table n h0 hs

theorem cell_of_replay (i : Fin 4) (s t : Fin 7) (table : Array (Row Frac))
    (h : AgreeThrough (i.val+3) (ofReplayTable table) (calculateWith scalars (seedAt s t) (i.val+3)))
    (hv : multiplierValue i * ((rational ((s.val : ℚ)+1))^(i.val+3) *
      (ofReplayTable table).potentialCoeff (i.val+2)) = rhs i s t) : lhs i s t = rhs i s t := by
  have he : (ofReplayTable table).potentialCoeff (i.val+2) =
      (calculateWith scalars (seedAt s t) (i.val+3)).potentialCoeff (i.val+2) := by
    simp only [potentialCoeff, h.r _ _ (by omega : i.val+2+1 ≤ i.val+3), h.e _ _ (by omega : i.val+2 ≤ i.val+3)]
  change multiplierValue i * ((rational ((s.val : ℚ)+1))^(i.val+3) *
    (ofReplayTable (calculateWithReplayTable scalars (seedAt s t) (i.val+2+1))).potentialCoeff (i.val+2)) = _
  rw [potentialCoeff_replayWith_ring_eq]
  rw [he] at hv
  exact hv
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
