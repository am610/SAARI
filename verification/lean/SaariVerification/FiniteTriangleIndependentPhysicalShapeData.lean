import SaariVerification.DenseMonicQuotient
import SaariVerification.FiniteTrianglePhysicalJetMultipliers

namespace SaariVerification.IndependentPhysicalShape

open Polynomial TriangleCoefficient

def relation : Fin 12 → ℚ := ![1,6,13,10,-5,-14,-13,-14,-5,10,13,6]
def A := DenseMonicQuotient relation
instance : CommRing A := inferInstanceAs (CommRing (DenseMonicQuotient relation))
instance : DecidableEq A := inferInstanceAs (DecidableEq (DenseMonicQuotient relation))
def root : A := DenseMonicQuotient.root (h := relation)
def scalar : ℚ →+* A := DenseMonicQuotient.C (h := relation)
private def coeffs (n : ℕ) (rows : Fin 12 → ℤ) : A :=
  DenseMonicQuotient.ofFn (h := relation) fun k => (rows k : ℚ) / n

def plusEdge : A := coeffs 3 ![166,712,938,12,-920,-700,-938,-700,435,940,506,92]
def minusEdge : A := coeffs 3 ![-256,-1024,-1280,-6,1289,1006,1316,952,-624,-1312,-704,-128]
def invDifference : A := coeffs 3 ![-61,-250,-317,-6,317,250,329,238,-156,-328,-176,-32]
def invPairing : A := coeffs 54 ![525,2399,3362,80,-3189,-2355,-3255,-2520,1464,3277,1771,322]
def chartRatio : A := coeffs 3 ![64,250,317,6,-317,-250,-329,-238,156,328,176,32]
def chartOrdinate : A := coeffs 9 ![67,250,317,6,-317,-250,-329,-238,156,328,176,32]

def column (d : A) : Fin 3 → A :=
  let k := -scalar (1/3) * (2+d)
  ![k,k+1,k+1+d]
def reciprocals : Fin 3 → A := triangleNormalizedReciprocals root
def weight {R : Type*} [CommRing R] (a : R) (i : Fin 3) : R :=
  let z := triangleNormalizedReciprocals a
  z i ^ 3 * (z (i+1) ^ 3 - z (i+2) ^ 3)

set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

theorem minus_edge_eq : weight root 0 * minusEdge = weight root 1 := by decide +kernel
theorem plus_edge_eq : (root^2 * minusEdge) * plusEdge = 1 := by decide +kernel
theorem difference_inverse_eq : (1+plusEdge) * invDifference = 1 := by decide +kernel
theorem pairing_inverse_eq : TriangleJetSeed.secondPlusDeterminant (column minusEdge) reciprocals * invPairing = 1 := by
  decide +kernel
theorem chart_ratio_eq : plusEdge * invDifference = chartRatio := by decide +kernel
theorem chart_ordinate_eq : column plusEdge 2 * invDifference = chartOrdinate := by decide +kernel


end SaariVerification.IndependentPhysicalShape
