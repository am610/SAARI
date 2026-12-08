import SaariVerification.ComputablePackedRationalPolynomial
import SaariVerification.FiniteTriangleGoldenSparseJet

namespace SaariVerification.ComputablePolynomial

open scoped Polynomial

variable {R K : Type*} [CommRing R] [DecidableEq R] [CommRing K]

private theorem ofList_data (p : ComputablePolynomial R) : ofList p.data = p := by
  cases p with
  | mk data h =>
    unfold ofList
    congr

private theorem evaluateCoefficients_eq_eval₂ (f : R →+* K) (z : K) (p : ComputablePolynomial R) :
    evaluateCoefficients f z p.data = eval₂ f z p := by
  calc
    _ = (polynomialOfCoefficients p.data).eval₂ f z := (eval₂_polynomialOfCoefficients f z p.data).symm
    _ = (toPolynomial (ofList p.data)).eval₂ f z :=
      congrArg (fun v : R[X] => v.eval₂ f z) (toPolynomial_ofList p.data).symm
    _ = _ := congrArg (eval₂ f z) (ofList_data p)

/-- Evaluate the list of coefficients directly using Horner's rule. -/
def evaluateCoefficientsHom (f : R →+* K) (z : K) : ComputablePolynomial R →+* K where
  toFun p := evaluateCoefficients f z p.data
  map_zero' := (evaluateCoefficients_eq_eval₂ f z 0).trans (map_zero _)
  map_one' := (evaluateCoefficients_eq_eval₂ f z 1).trans (map_one _)
  map_add' a b := (evaluateCoefficients_eq_eval₂ f z (a + b)).trans
    ((map_add (eval₂ f z) a b).trans (congrArg₂ (· + ·)
      (evaluateCoefficients_eq_eval₂ f z a).symm (evaluateCoefficients_eq_eval₂ f z b).symm))
  map_mul' a b := (evaluateCoefficients_eq_eval₂ f z (a * b)).trans
    ((map_mul (eval₂ f z) a b).trans (congrArg₂ (· * ·)
      (evaluateCoefficients_eq_eval₂ f z a).symm (evaluateCoefficients_eq_eval₂ f z b).symm))

@[simp] theorem evaluateCoefficientsHom_C (f : R →+* K) (z : K) (a : R) :
    evaluateCoefficientsHom f z (C a) = f a :=
  (evaluateCoefficients_eq_eval₂ f z _).trans (eval₂_C _ _ _)

@[simp] theorem evaluateCoefficientsHom_X (f : R →+* K) (z : K) :
    evaluateCoefficientsHom f z X = z :=
  (evaluateCoefficients_eq_eval₂ f z _).trans (eval₂_X _ _)

theorem evaluateCoefficientsHom_eq_eval₂ (f : R →+* K) (z : K) :
    evaluateCoefficientsHom f z = eval₂ f z :=
  RingHom.ext (evaluateCoefficients_eq_eval₂ f z)

end SaariVerification.ComputablePolynomial

namespace SaariVerification.GoldenConicPolynomials.PackedJet

noncomputable section

open scoped SparseJet
open NewtonianTrajectory.RectangleCertificate
open ComputableMonoidAlgebra (C monomial)

abbrev QPoly := ComputablePackedRationalPolynomial.QPoly
abbrev PackedSlope := SparseSquareExtension QPoly (ComputablePackedRationalPolynomial.C 5)
abbrev ReplayRing := ComputableMonoidAlgebra SparseJet.Degrees PackedSlope

private def denseShape : PackedSlope →+* SquareExtension QPoly (ComputablePackedRationalPolynomial.C 5) :=
  SparseSquareExtension.toSquareExtension

private theorem denseShape_injective : Function.Injective denseShape := by
  intro a b h
  exact SparseSquareExtension.ext (congrArg SquareExtension.constant h) (congrArg SquareExtension.linear h)

private def toSparseShape : SquareExtension QPoly (ComputablePackedRationalPolynomial.C 5) →+* PackedSlope where
  toFun a := ⟨a.constant, a.linear⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply denseShape_injective
    exact (map_mul denseShape (⟨a.constant, a.linear⟩ : PackedSlope) ⟨b.constant, b.linear⟩).symm

private def packShape : Shape →+* PackedSlope :=
  toSparseShape.comp (SparseSquareExtension.mapToSquareExtension ComputablePackedRationalPolynomial.C rfl)

def packSlope : Slope →+* PackedSlope :=
  ComputablePolynomial.evaluateCoefficientsHom packShape
    (SparseSquareExtension.C ComputablePackedRationalPolynomial.X)

def scaleVar : ReplayRing := monomial (1,0,0,0) 1
def angleVar : ReplayRing := monomial (0,1,0,0) 1
def invScaleVar : ReplayRing := monomial (0,0,1,0) 1
def invDenVar : ReplayRing := monomial (0,0,0,1) 1

def liftSlope : Slope →+* ReplayRing := (C : PackedSlope →+* ReplayRing).comp packSlope

def rational : ℚ →+* ReplayRing := liftSlope.comp rationalSlope

def scalars : TriangleJetScalars ReplayRing := (TriangleJetScalars.ofField ℚ).map rational

variable {K : Type*} [Field K] [CharZero K]

private def evalQPoly (q : K) : QPoly →+* K :=
  (ComputablePolynomial.eval₂ (Rat.castHom K) q).comp ComputablePackedRationalPolynomial.toDenseHom

private theorem evalQPoly_C (q : K) (a : ℚ) :
    evalQPoly q (ComputablePackedRationalPolynomial.C a) = Rat.castHom K a :=
  ComputablePolynomial.eval₂_C _ _ _

private theorem evalQPoly_X (q : K) : evalQPoly q ComputablePackedRationalPolynomial.X = q :=
  ComputablePolynomial.eval₂_X _ _

/-- Evaluate the two rational slope polynomials at the physical root
and the chosen slope. -/
def evaluateSlope (φ q : K) (hφ : φ ^ 2 - φ - 1 = 0) : PackedSlope →+* K :=
  let h : (2 * φ - 1) ^ 2 = evalQPoly q (ComputablePackedRationalPolynomial.C 5) := by
    rw [evalQPoly_C]
    norm_num
    linear_combination 4 * hφ
  (SquareExtension.lift (evalQPoly q) (2 * φ - 1) h).comp denseShape

private theorem map_evaluateCoefficients {A B D : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring D]
    (f : A →+* B) (g : B →+* D) (z : B) (cs : List A) :
    g (evaluateCoefficients f z cs) = evaluateCoefficients (g.comp f) (g z) cs := by
  induction cs with
  | nil => exact map_zero g
  | cons a as ih => simp only [evaluateCoefficients, map_add, map_mul, ih, RingHom.comp_apply]

theorem evaluateSlope_comp_packSlope (φ q : K) (hφ : φ ^ 2 - φ - 1 = 0) :
    (evaluateSlope φ q hφ).comp packSlope = GoldenConicPolynomials.evaluateSlope φ hφ q := by
  let g := evaluateSlope φ q hφ
  have hShape : g.comp packShape = evaluateShape φ hφ := by
    apply RingHom.ext
    intro a
    change evalQPoly q (ComputablePackedRationalPolynomial.C a.constant) +
        evalQPoly q (ComputablePackedRationalPolynomial.C a.linear) * (2 * φ - 1) =
      Rat.castHom K a.constant + Rat.castHom K a.linear * (2 * φ - 1)
    rw [evalQPoly_C, evalQPoly_C]
  have hVar : g (SparseSquareExtension.C ComputablePackedRationalPolynomial.X) = q := by
    change evalQPoly q ComputablePackedRationalPolynomial.X + evalQPoly q 0 * (2 * φ - 1) = q
    rw [evalQPoly_X, map_zero, zero_mul, add_zero]
  apply RingHom.ext
  intro p
  change g (evaluateCoefficients packShape (SparseSquareExtension.C ComputablePackedRationalPolynomial.X)
    (ComputablePolynomial.data p)) = ComputablePolynomial.eval₂ (evaluateShape φ hφ) q p
  rw [map_evaluateCoefficients, hShape, hVar]
  exact DFunLike.congr_fun (ComputablePolynomial.evaluateCoefficientsHom_eq_eval₂ (evaluateShape φ hφ) q) p

end

end SaariVerification.GoldenConicPolynomials.PackedJet
