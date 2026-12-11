import SaariVerification.RectangleZeroPCriticalFactorNorm
import SaariVerification.RectangleZeroPCriticalSingleFactor
import SaariVerification.RectangleZeroPCriticalWitness.Sample0
import SaariVerification.RectangleZeroPCriticalWitness.Sample1
import SaariVerification.RectangleZeroPCriticalWitness.Sample2
import SaariVerification.RectangleZeroPCriticalWitness.Sample3

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2Norm

open Polynomial RectangleCertificates ZeroPCriticalFactorRing

private instance : Fact (1 < 229) := ⟨by decide⟩

private abbrev Z := ZMod 229
private abbrev E := SparseSquareExtension Z (86 : Z)
private def h : Fin 1 → Z := ![214]
private abbrev D := DenseMonicQuotient h
private def u : Z := 15
private def a : Z := 62
private def b : Z := 110
private def c : Z := 102
private def v : Z := 205

private theorem replayObstruction :
    zeroPCriticalSparseObstructionAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r = (⟨146, 9⟩ : E) := by
  unfold zeroPCriticalSparseObstructionAt
  have h0 := ZeroPCriticalFactor2At0.replay6
  have h1 : zeroPRatioSparseRemainderAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r 1 6 =
      ZeroPCriticalFactor2At1.expected6 := ZeroPCriticalFactor2At1.replay6
  have h2 : zeroPRatioSparseRemainderAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r 2 6 =
      ZeroPCriticalFactor2At2.expected6 := ZeroPCriticalFactor2At2.replay6
  have h3 : zeroPRatioSparseRemainderAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r 3 6 =
      ZeroPCriticalFactor2At3.expected6 := ZeroPCriticalFactor2At3.replay6
  have h4 := ZeroPCriticalFactor2At0.replay8
  have h5 : zeroPRatioSparseRemainderAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r 1 8 =
      ZeroPCriticalFactor2At1.expected8 := ZeroPCriticalFactor2At1.replay8
  have h6 : zeroPRatioSparseRemainderAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r 2 8 =
      ZeroPCriticalFactor2At2.expected8 := ZeroPCriticalFactor2At2.replay8
  have h7 : zeroPRatioSparseRemainderAt ZeroPCriticalFactor2At0.param ZeroPCriticalFactor2At0.r 3 8 =
      ZeroPCriticalFactor2At3.expected8 := ZeroPCriticalFactor2At3.replay8
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

private theorem hDisc : ratioDiscriminant a b c = (86 : Z) := by decide +kernel

private theorem hRatio : SquareExtension.map (RingHom.id Z) hDisc (criticalRatio a b c v) =
    SparseSquareExtension.toSquareExtension ZeroPCriticalFactor2At0.r := by
  simp only [criticalRatio, map_mul, map_sub, SquareExtension.map_root, SquareExtension.map_C, RingHom.id_apply]
  decide +kernel

theorem criticalNorm_eq : criticalObstructionNorm u a b c v = (152 : Z) := by
  have hw := criticalObstructionNorm_eq_of_sparse_value u a b c v (86 : Z) hDisc
    ZeroPCriticalFactor2At0.r (⟨146, 9⟩ : E) hRatio replayObstruction
  exact hw.trans (by decide +kernel)

private noncomputable def ev : ℤ[X] →+* Z := eval₂RingHom (Int.castRingHom Z) u
private def C : Z →+* D := DenseMonicQuotient.C

private theorem rootValue : DenseMonicQuotient.root (h := h) = C u := by
  rw [DenseMonicQuotient.root_eq_constant_of_linear]
  exact congrArg C (by decide +kernel : -h 0 = u)

private theorem evaluation_comp : evaluation h = C.comp ev := by
  apply Polynomial.ringHom_ext
  · intro n
    simp only [evaluation, ev, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact (map_intCast C n).symm
  · simp only [evaluation, ev, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, rootValue]

private theorem evFirst : ev zeroPRatioFirst = a := by
  rw [ev, coe_eval₂RingHom, zeroPRatioFirst, eval₂_polynomialOfCoefficients]
  decide +kernel

private theorem evMiddle : ev zeroPRatioMiddle = b := by
  rw [middle_eq_coefficients, ev, coe_eval₂RingHom, eval₂_polynomialOfCoefficients]
  decide +kernel

private theorem evLast : ev zeroPRatioLast = c := by
  rw [last_eq_coefficients, ev, coe_eval₂RingHom, eval₂_polynomialOfCoefficients]
  decide +kernel

private theorem hInverse : evaluation h zeroPCriticalUnit * C v = 1 := by
  calc
    _ = C ((2 * a) * v) := by
      simp only [evaluation_comp, RingHom.comp_apply, zeroPCriticalUnit, map_mul, evFirst, map_ofNat]
    _ = _ := by rw [show (2 * a) * v = 1 from by decide +kernel, map_one]

theorem parameterIsUnit : IsUnit (parameterFactorReduction 229 (factor h) zeroPCriticalUnit) :=
  parameterUnit_of_model_inverse h (C v) hInverse

theorem normIsUnit : IsUnit ((IsLocalization.Away.lift zeroPCriticalUnit
    (g := parameterFactorReduction 229 (factor h)) parameterIsUnit : ZeroPCriticalLocalization →+* _)
      zeroPCriticalLocalizedNorm) := by
  apply localizedNormUnit_of_model_inverse h (C v) hInverse
  have hX : ev X = u := eval₂_X _ _
  simp only [evaluation_comp, RingHom.comp_apply, evFirst, evMiddle, evLast, hX]
  rw [← criticalObstructionNorm_map, criticalNorm_eq]
  exact (isUnit_iff_exists_inv.mpr ⟨(113 : Z), by decide +kernel⟩).map C

private theorem evDenominatorInverse : ev zeroPCriticalUnit * v = 1 := by
  simp only [zeroPCriticalUnit, map_mul, map_ofNat, evFirst]
  decide +kernel

private theorem evUnit : IsUnit (ev zeroPCriticalUnit) :=
  isUnit_iff_exists_inv.mpr ⟨v, evDenominatorInverse⟩

private theorem evNormUnit : IsUnit ((IsLocalization.Away.lift zeroPCriticalUnit (g := ev) evUnit :
    ZeroPCriticalLocalization →+* Z) zeroPCriticalLocalizedNorm) := by
  rw [zeroPCriticalLocalizedNorm_map ev evUnit v evDenominatorInverse]
  have hX : ev X = u := eval₂_X _ _
  rw [hX, evFirst, evMiddle, evLast, criticalNorm_eq]
  exact isUnit_iff_exists_inv.mpr ⟨113, by decide +kernel⟩

private theorem evCriticalZero : ev zeroPCriticalParameter = 0 := by
  rw [ev, coe_eval₂RingHom, zeroPCriticalParameter, eval₂_polynomialOfCoefficients]
  decide +kernel

theorem critical_false
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hCritical : zeroPCriticalParameter.eval₂ (Int.castRingHom ℂ) (t : ℂ) = 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False :=
  zeroP_critical_false_of_single_unit ev evCriticalZero evUnit evNormUnit t ht ht₁ B C₀ Q hB hCritical hTests

#print axioms critical_false
#print axioms criticalNorm_eq
#print axioms parameterIsUnit
#print axioms normIsUnit

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2Norm
