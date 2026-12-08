import SaariVerification.DenseMonicQuotient
import SaariVerification.LocalizedModularCoprimality
import SaariVerification.SignedPolynomialEvaluation
import SaariVerification.RectangleZeroPRatioQuadratic

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactorRing

open Polynomial RectangleCertificates

variable {p d : ℕ} [Fact (1 < p)] [NeZero p]

/-- The monic integer lift of a modular parameter factor. -/
noncomputable def factor (h : Fin (d + 1) → ZMod p) : ℤ[X] :=
  polynomialOfCoefficients (List.ofFn (fun i => ((h i).val : ℤ)) ++ [1])

omit [Fact (1 < p)] in
theorem factor_map (h : Fin (d + 1) → ZMod p) :
    (factor h).map (Int.castRingHom (ZMod p)) = DenseMonicQuotient.modulus h := by
  rw [factor, map_polynomialOfCoefficients, DenseMonicQuotient.modulus_eq_coefficients]
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, map_one, Function.comp_def]
  have he : (fun i => (Int.castRingHom (ZMod p)) ((h i).val : ℤ)) = h := by
    funext i
    change (((h i).val : ℤ) : ZMod p) = h i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [he]

noncomputable def rootToReduction (h : Fin (d + 1) → ZMod p) :
    DenseMonicQuotient h →+* AdjoinRoot ((factor h).map (Int.castRingHom (ZMod p))) :=
  let H := (factor h).map (Int.castRingHom (ZMod p))
  let lift := AdjoinRoot.lift (AdjoinRoot.of H) (AdjoinRoot.root H)
    (show (DenseMonicQuotient.modulus h).eval₂ (AdjoinRoot.of H) (AdjoinRoot.root H) = 0 by
      rw [← factor_map h]
      exact AdjoinRoot.eval₂_root H)
  lift.comp DenseMonicQuotient.toAdjoinRoot

@[simp] theorem rootToReduction_root (h : Fin (d + 1) → ZMod p) :
    rootToReduction h DenseMonicQuotient.root = AdjoinRoot.root ((factor h).map (Int.castRingHom (ZMod p))) := by
  simp only [rootToReduction, RingHom.comp_apply, DenseMonicQuotient.toAdjoinRoot_root, AdjoinRoot.lift_root]

noncomputable def evaluation (h : Fin (d + 1) → ZMod p) : ℤ[X] →+* DenseMonicQuotient h :=
  eval₂RingHom (Int.castRingHom _) DenseMonicQuotient.root

theorem rootToReduction_evaluation (h : Fin (d + 1) → ZMod p) :
    (rootToReduction h).comp (evaluation h) = parameterFactorReduction p (factor h) := by
  let H := (factor h).map (Int.castRingHom (ZMod p))
  apply Polynomial.ringHom_ext
  · intro c
    change rootToReduction h (evaluation h (C c)) = AdjoinRoot.mk H ((C c).map (Int.castRingHom (ZMod p)))
    simp only [evaluation, coe_eval₂RingHom, eval₂_C, map_C, AdjoinRoot.mk_C]
    change rootToReduction h (c : DenseMonicQuotient h) = AdjoinRoot.of H (c : ZMod p)
    rw [map_intCast, map_intCast]
  · change rootToReduction h (evaluation h X) = AdjoinRoot.mk H (X.map (Int.castRingHom (ZMod p)))
    simp only [evaluation, coe_eval₂RingHom, eval₂_X, rootToReduction_root, map_X, AdjoinRoot.root]
    rfl

/-- Horner evaluation uses the single-step reduction for multiplication
by the distinguished parameter. -/
def horner (h : Fin (d + 1) → ZMod p) : List ℤ → DenseMonicQuotient h
  | [] => 0
  | c :: cs => (c : DenseMonicQuotient h) + DenseMonicQuotient.mulX (horner h cs)

omit [NeZero p] in
theorem evaluation_coefficients (h : Fin (d + 1) → ZMod p) (cs : List ℤ) :
    evaluation h (polynomialOfCoefficients cs) = horner h cs := by
  change (polynomialOfCoefficients cs).eval₂ (Int.castRingHom (DenseMonicQuotient h)) DenseMonicQuotient.root = _
  rw [eval₂_polynomialOfCoefficients]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [evaluateCoefficients, horner, ih, DenseMonicQuotient.root_mul_eq_mulX]
    rfl

def middleCoefficients : List ℤ := [0, 0, 0, 0, 0, 96, 0, -480, 0, 960, 0, -960, 0, 480, 0, -96]

def lastCoefficients : List ℤ := [0, 0, -6, 0, -12, 48, 12, -144, 36, 672, 0, -352, -36, 304, -12, -16, 12, 0, 6]

theorem middle_eq_coefficients : zeroPRatioMiddle = polynomialOfCoefficients middleCoefficients := by
  simp only [zeroPRatioMiddle, middleCoefficients, polynomialOfCoefficients, Polynomial.C_eq_intCast]
  norm_num [Polynomial.C_eq_intCast]
  ring

theorem last_eq_coefficients : zeroPRatioLast = polynomialOfCoefficients lastCoefficients := rfl

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactorRing
