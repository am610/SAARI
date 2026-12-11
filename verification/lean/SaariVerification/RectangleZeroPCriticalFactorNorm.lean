import SaariVerification.RectangleZeroPCriticalNorm
import SaariVerification.RectangleZeroPCriticalFactorRing
import SaariVerification.RectangleZeroPSparseReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

variable {R : Type*} [CommRing R] [DecidableEq R]

noncomputable def zeroPCriticalSparseObstructionAt (u r : R) : R :=
  let v (n : ℕ) (x : R) := zeroPRatioSparseRemainderAt u r x n
  let a := scaledCubicCoefficients (v 6 0) (v 6 1) (v 6 2) (v 6 3)
  let b := scaledCubicCoefficients (v 8 0) (v 8 1) (v 8 2) (v 8 3)
  quadraticCubicObstruction (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (b 3)

theorem zeroPCriticalSparseObstructionAt_eq (u r : R) :
    zeroPCriticalSparseObstructionAt u r = zeroPCriticalObstructionAt u r := by
  simp only [zeroPCriticalSparseObstructionAt, zeroPCriticalObstructionAt, zeroPRatioSparseRemainderAt_eq]

theorem criticalObstructionNorm_eq_of_sparse_value (u a b c inv disc : R)
    (hd : ratioDiscriminant a b c = disc) (r w : SparseSquareExtension R disc)
    (hr : SquareExtension.map (RingHom.id R) hd (criticalRatio a b c inv) = SparseSquareExtension.toSquareExtension r)
    (hw : zeroPCriticalSparseObstructionAt (SparseSquareExtension.C u) r = w) :
    criticalObstructionNorm u a b c inv = w.constant ^ 2 - disc * w.linear ^ 2 := by
  let f : RatioExtension a b c →+* SquareExtension R disc := SquareExtension.map (RingHom.id R) hd
  let e : SparseSquareExtension R disc →+* SquareExtension R disc := SparseSquareExtension.toSquareExtension
  let v : RatioExtension a b c := zeroPCriticalObstructionAt (SquareExtension.C u) (criticalRatio a b c inv)
  have h₁ : f v = zeroPCriticalObstructionAt (SquareExtension.C u) (e r) := by
    have h := zeroPCriticalObstructionAt_map f (SquareExtension.C u) (criticalRatio a b c inv)
    have hu : f (SquareExtension.C u) = SquareExtension.C u := SquareExtension.map_C (RingHom.id R) hd u
    change f (criticalRatio a b c inv) = e r at hr
    rw [hu, hr] at h
    exact h
  have h₂ : e w = zeroPCriticalObstructionAt (SquareExtension.C u) (e r) := by
    rw [zeroPCriticalSparseObstructionAt_eq] at hw
    have h := zeroPCriticalObstructionAt_map e (SparseSquareExtension.C u) r
    rwa [hw, show e (SparseSquareExtension.C u) = SquareExtension.C u from rfl] at h
  have he : f v = e w := h₁.trans h₂.symm
  have hc : v.constant = w.constant := congrArg SquareExtension.constant he
  have hl : v.linear = w.linear := congrArg SquareExtension.linear he
  calc
    criticalObstructionNorm u a b c inv = v.constant ^ 2 - ratioDiscriminant a b c * v.linear ^ 2 := rfl
    _ = w.constant ^ 2 - disc * w.linear ^ 2 := by rw [hc, hl, hd]

namespace ZeroPCriticalFactorRing

open Polynomial

variable {p d : ℕ} [Fact (1 < p)] [NeZero p]

theorem parameterUnit_of_model_inverse (h : Fin (d + 1) → ZMod p) (v : DenseMonicQuotient h)
    (hv : evaluation h zeroPCriticalUnit * v = 1) :
    IsUnit (parameterFactorReduction p (factor h) zeroPCriticalUnit) := by
  rw [← rootToReduction_evaluation h]
  exact (isUnit_iff_exists_inv.mpr ⟨v, hv⟩).map (rootToReduction h)

theorem localizedNormUnit_of_model_inverse (h : Fin (d + 1) → ZMod p) (v : DenseMonicQuotient h)
    (hv : evaluation h zeroPCriticalUnit * v = 1)
    (hNorm : IsUnit (criticalObstructionNorm (evaluation h X) (evaluation h zeroPRatioFirst)
      (evaluation h zeroPRatioMiddle) (evaluation h zeroPRatioLast) v)) :
    IsUnit ((IsLocalization.Away.lift zeroPCriticalUnit (g := parameterFactorReduction p (factor h))
      (parameterUnit_of_model_inverse h v hv) : ZeroPCriticalLocalization →+* _) zeroPCriticalLocalizedNorm) := by
  let A := AdjoinRoot ((factor h).map (Int.castRingHom (ZMod p)))
  let e : DenseMonicQuotient h →+* A := rootToReduction h
  let f : ℤ[X] →+* A := parameterFactorReduction p (factor h)
  have he (a : ℤ[X]) : e (evaluation h a) = f a :=
    RingHom.congr_fun (rootToReduction_evaluation h) a
  have hfv : f zeroPCriticalUnit * e v = 1 := by
    rw [← he, ← map_mul, hv, map_one]
  let hU : IsUnit (f zeroPCriticalUnit) := parameterUnit_of_model_inverse h v hv
  change IsUnit ((IsLocalization.Away.lift zeroPCriticalUnit (g := f) hU :
    ZeroPCriticalLocalization →+* A) zeroPCriticalLocalizedNorm)
  rw [zeroPCriticalLocalizedNorm_map f hU (e v) hfv]
  simpa only [criticalObstructionNorm_map, he] using hNorm.map e

end ZeroPCriticalFactorRing
end SaariVerification.NewtonianTrajectory.RectangleCertificate
