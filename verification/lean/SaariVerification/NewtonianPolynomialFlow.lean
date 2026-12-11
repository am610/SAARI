import SaariVerification.PolynomialFlowUniqueness
import SaariVerification.SignedDistances
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
The negative powers in Newton's equations are polynomial after adjoining
the reciprocal lengths as state variables. The identity principle for a
polynomial flow then supplies the prime ideal of signed-distance relations.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- Coordinates x, y, vx, vy and one reciprocal length for every ordered
    pair of body labels. Diagonal reciprocal coordinates are zero. -/
abbrev PhaseIndex (ι : Type*) := (Fin 4 × ι) ⊕ (ι × ι)

def phaseValue (t : ℝ) : PhaseIndex ι → ℂ
  | .inl (k, i) => ((![q.x t i, q.y t i, q.vx t i, q.vy t i] : Fin 4 → ℝ) k : ℂ)
  | .inr (i, j) => ((newtonDistance (q.x t) (q.y t) i j)⁻¹ : ℝ)

private def coord (k : Fin 4) (i : ι) : PhasePolynomial (PhaseIndex ι) :=
  MvPolynomial.X (.inl (k, i))

private def invDist (i j : ι) : PhasePolynomial (PhaseIndex ι) :=
  MvPolynomial.X (.inr (i, j))

private def accelerationPoly (k : Fin 4) (i : ι) : PhasePolynomial (PhaseIndex ι) :=
  ∑ j, (coord k j - coord k i) * invDist i j ^ 3

private def reciprocalDerivativePoly (i j : ι) : PhasePolynomial (PhaseIndex ι) :=
  -((coord 0 i - coord 0 j) * (coord 2 i - coord 2 j) +
    (coord 1 i - coord 1 j) * (coord 3 i - coord 3 j)) * invDist i j ^ 3

/-- Newton's equations as a polynomial vector field in phase space with
    the reciprocal distances adjoined. -/
def phaseVectorField : PhaseIndex ι → PhasePolynomial (PhaseIndex ι)
  | .inl (k, i) => (![coord 2 i, coord 3 i, accelerationPoly 0 i, accelerationPoly 1 i] :
      Fin 4 → PhasePolynomial (PhaseIndex ι)) k
  | .inr (i, j) => reciprocalDerivativePoly i j

/-- Evaluation of the phase vector field in real coordinates. -/
def phaseRealVectorField (s : PhaseIndex ι → ℝ) (e : PhaseIndex ι) : ℝ :=
  (MvPolynomial.aeval (fun i => (s i : ℂ)) (phaseVectorField e)).re

theorem eval_phaseVectorField_ofReal (s : PhaseIndex ι → ℝ) (e : PhaseIndex ι) :
    MvPolynomial.aeval (fun i => (s i : ℂ)) (phaseVectorField e) =
      (phaseRealVectorField s e : ℂ) := by
  suffices h : (MvPolynomial.aeval (fun i => (s i : ℂ)) (phaseVectorField e)).im = 0 by
    exact Complex.ext rfl (by simpa using h)
  rcases e with ⟨k, i⟩ | ⟨i, j⟩
  · fin_cases k <;> simp [phaseVectorField, coord, accelerationPoly, invDist,
      Complex.im_sum, Complex.mul_im, ← Complex.ofReal_pow]
  · simp [phaseVectorField, reciprocalDerivativePoly, coord, invDist, Complex.mul_im,
      ← Complex.ofReal_pow]

/-- Evaluating a polynomial at the complex embedding of real coordinates
    gives a smooth function of the real coordinates. -/
theorem contDiff_aeval_ofReal (p : PhasePolynomial (PhaseIndex ι)) :
    ContDiff ℝ 1 (fun s : PhaseIndex ι → ℝ => MvPolynomial.aeval (fun i => (s i : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using (contDiff_const :
      ContDiff ℝ 1 (fun _ : PhaseIndex ι → ℝ => c))
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp =>
    have he : ContDiff ℝ 1 (fun s : PhaseIndex ι → ℝ => (s i : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul he

theorem contDiff_phaseRealVectorField :
    ContDiff ℝ 1 (phaseRealVectorField (ι := ι)) := by
  apply contDiff_pi.mpr
  intro i
  exact Complex.reCLM.contDiff.comp (contDiff_aeval_ofReal (phaseVectorField i))

theorem phaseRealVectorField_position (s : PhaseIndex ι → ℝ) (i : ι) :
    phaseRealVectorField s (.inl (0, i)) = s (.inl (2, i)) ∧
    phaseRealVectorField s (.inl (1, i)) = s (.inl (3, i)) := by
  constructor <;> simp [phaseRealVectorField, phaseVectorField, coord]

theorem phaseRealVectorField_velocity (s : PhaseIndex ι → ℝ) (i : ι) :
    (phaseRealVectorField s (.inl (2, i)) =
      ∑ j, (s (.inl (0, j)) - s (.inl (0, i))) * (s (.inr (i, j))) ^ 3) ∧
    (phaseRealVectorField s (.inl (3, i)) =
      ∑ j, (s (.inl (1, j)) - s (.inl (1, i))) * (s (.inr (i, j))) ^ 3) := by
  constructor <;> simp [phaseRealVectorField, phaseVectorField, accelerationPoly, coord,
    invDist, Complex.re_sum, Complex.mul_re, ← Complex.ofReal_pow]

theorem ofReal_hasDerivAt {f : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt f a t) :
    HasDerivAt (fun τ => (f τ : ℂ)) (a : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

private theorem eval_accelerationPoly (t : ℝ) (i : ι) :
    (MvPolynomial.aeval (q.phaseValue t) (accelerationPoly 0 i) =
      (newtonAcceleration (q.x t) (q.y t) (q.x t) i : ℂ)) ∧
    (MvPolynomial.aeval (q.phaseValue t) (accelerationPoly 1 i) =
      (newtonAcceleration (q.x t) (q.y t) (q.y t) i : ℂ)) := by
  constructor <;>
    simp [accelerationPoly, coord, invDist, phaseValue, newtonAcceleration, div_eq_mul_inv, inv_pow]

/-- The physical trajectory solves the polynomial phase equations. -/
theorem hasDerivAt_phaseValue {t : ℝ} (ht : t ∈ times) (e : PhaseIndex ι) :
    HasDerivAt (fun τ => q.phaseValue τ e)
      (MvPolynomial.aeval (q.phaseValue t) (phaseVectorField e)) t := by
  rcases e with ⟨k, i⟩ | ⟨i, j⟩
  · fin_cases k
    · simpa [phaseValue, phaseVectorField, coord] using ofReal_hasDerivAt (q.dx t ht i)
    · simpa [phaseValue, phaseVectorField, coord] using ofReal_hasDerivAt (q.dy t ht i)
    · simpa [phaseValue, phaseVectorField, (q.eval_accelerationPoly t i).1] using
        ofReal_hasDerivAt (q.dvx t ht i)
    · simpa [phaseValue, phaseVectorField, (q.eval_accelerationPoly t i).2] using
        ofReal_hasDerivAt (q.dvy t ht i)
  · apply (ofReal_hasDerivAt (q.hasDerivAt_invDistance ht i j)).congr_deriv
    simp [phaseValue, phaseVectorField, reciprocalDerivativePoly, coord, invDist, pairDot,
      div_eq_mul_inv, inv_pow]
    ring

private def signedLengthPoly (i j : ι) : PhasePolynomial (PhaseIndex ι) :=
  ((coord 0 i - coord 0 j) ^ 2 + (coord 1 i - coord 1 j) ^ 2) * invDist i j

private def signedLengthSubstitution : DistancePolynomial ι →ₐ[ℂ] PhasePolynomial (PhaseIndex ι) :=
  MvPolynomial.aeval (fun (e : ι × ι) => signedLengthPoly e.1 e.2)

private theorem evaluated_signedLengthSubstitution (t : ℝ) :
    (MvPolynomial.aeval (q.phaseValue t)).comp signedLengthSubstitution =
      q.signedDistanceEvaluation t := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, signedLengthSubstitution, MvPolynomial.aeval_X,
    signedDistanceEvaluation, signedLengthPoly, coord, invDist,
    map_mul, map_add, map_sub, map_pow]
  simp only [phaseValue, Matrix.cons_val_zero, Matrix.cons_val_one, signedDistanceProfile]
  let d := newtonDistance (q.x t) (q.y t) i j
  have hd : squaredDistance (q.x t i, q.y t i) (q.x t j, q.y t j) = d ^ 2 :=
    (newtonDistance_sq (q.x t) (q.y t) i j).symm
  have hr : squaredDistance (q.x t i, q.y t i) (q.x t j, q.y t j) * d⁻¹ = d := by
    rw [hd]
    by_cases h : d = 0
    · simp [h]
    · field_simp [h]
      ring
  simpa only [squaredDistance, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_inv] using congrArg (fun a : ℝ => (a : ℂ)) hr

/-- The complex vanishing ideal of signed distances is prime on a nonempty
    open connected Newtonian time interval. -/
theorem signedDistanceIdeal_isPrime (ho : IsOpen times) (hc : IsPreconnected times)
    (hne : times.Nonempty) : q.signedDistanceIdeal.IsPrime := by
  have hphase := polynomialFlowIdeal_isPrime (phaseVectorField (ι := ι)) q.phaseValue
    ho hc hne (fun _ ht => q.hasDerivAt_phaseValue ht)
  have he : q.signedDistanceIdeal =
      (polynomialFlowIdeal q.phaseValue times).comap
        (signedLengthSubstitution (ι := ι)).toRingHom := by
    ext p
    simp only [signedDistanceIdeal, Ideal.mem_iInf, RingHom.mem_ker, Ideal.mem_comap,
      mem_polynomialFlowIdeal]
    constructor
    · intro h t ht
      have hh := DFunLike.congr_fun (q.evaluated_signedLengthSubstitution t) p
      exact hh.trans (h ⟨t, ht⟩)
    · rintro h ⟨t, ht⟩
      have hh := DFunLike.congr_fun (q.evaluated_signedLengthSubstitution t) p
      exact hh.symm.trans (h t ht)
  rw [he]
  letI : (polynomialFlowIdeal q.phaseValue times).IsPrime := hphase
  exact Ideal.IsPrime.comap (signedLengthSubstitution (ι := ι)).toRingHom

end
end SaariVerification.NewtonianTrajectory
