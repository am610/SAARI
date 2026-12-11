import SaariVerification.FiniteTriangleGoldenPhysicalMultiplier
import SaariVerification.FiniteTriangleGoldenPotentialSample

namespace SaariVerification.GoldenNumeratorSlopeChecks

open Polynomial TriangleCoefficient GoldenConicPolynomials PhysicalJetGrid
open NewtonianTrajectory.RectangleCertificate

def factors {R : Type*} [CommRing R] (third a q : R) : Fin 7 → R :=
  let t := a-1
  let z := third*a
  ![q,q-1,q-t,q^2-t,q^2-2*q+t,q^2-2*t*q+t,
    q^4-4*z*q^3+(-2*t+4*z*(1+t))*q^2-4*z*t*q+t^2]

def multiplierModel {R : Type*} [CommRing R] (third a q : R) (i : Fin 4) : R :=
  (integerClearing false i : R) * ∏ k : Fin 7, factors third a q k ^ denominatorOrders false i k

theorem map_model {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b a q : R) (i : Fin 4) :
    f (multiplierModel b a q i) = multiplierModel (f b) (f a) (f q) i := by
  have hf (k : Fin 7) : f (factors b a q k) = factors (f b) (f a) (f q) k := by
    fin_cases k <;> simp [factors, map_ofNat]
  simp only [multiplierModel, map_mul, map_natCast, map_prod, map_pow, hf]

theorem model_eq {K : Type*} [Field K] [CharZero K] (a q : K) (i : Fin 4)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    multiplierModel (1/3 : K) a q i = multiplier false i a q := by
  obtain ⟨hφ, ht⟩ := triangleGoldenAngular_parameters a ha
  have hs : a+1 ≠ 0 := by
    intro h
    have hh : a = -1 := by linear_combination h
    rw [hh] at hφ
    norm_num at hφ
  have hz : triangleChartZNum false a / triangleChartDen false a = (1/3 : K)*a := by
    change (1+2*a)/(3*(a+1)) = _
    field_simp [hs]
    linear_combination -3*hφ
  unfold multiplierModel multiplier
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  congr 1
  fin_cases k <;> simp [factors, finiteTriangleScaleBoundaryFactor, ht, hz] <;> ring

def physicalValue (i : Fin 4) (s t : Fin 7) : Shape :=
  let ν : ℚ →+* Shape := SparseSquareExtension.C
  let h : ℚ := s.val+1
  multiplierModel (ν (1/3)) phi 2 i * ((ν h)^(i.val+3) *
    goldenConicPotentialReplay ν phi 2 (ν h) (ν h⁻¹) (invertShape sampleDenominator) (ν (t.val : ℚ)) (i.val+2))

def numeratorValue (i : Fin 4) (s t : Fin 7) : Shape :=
  let ν : ℚ →+* Shape := SparseSquareExtension.C
  let h := ν ((s.val : ℚ)+1)
  h^(i.val%2) * archive false i phi 2 h (ν (t.val : ℚ))

end SaariVerification.GoldenNumeratorSlopeChecks
