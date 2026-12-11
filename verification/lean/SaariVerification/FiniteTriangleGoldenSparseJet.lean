import Mathlib.Data.Nat.Pairing
import SaariVerification.ComputableMonoidAlgebra
import SaariVerification.FiniteTriangleGoldenSecondPlusRecorded

namespace SaariVerification.GoldenConicPolynomials.SparseJet

abbrev Degrees := ℕ × ℕ × ℕ × ℕ

private def degreeCode (e : Degrees) : ℕ := Nat.pair e.1 (Nat.pair e.2.1 (Nat.pair e.2.2.1 e.2.2.2))

scoped instance : LinearOrder Degrees := LinearOrder.lift' degreeCode (by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  simpa only [degreeCode, Nat.pair_eq_pair, Prod.ext_iff] using he)

abbrev ReplayRing := ComputableMonoidAlgebra Degrees Slope

open ComputableMonoidAlgebra (C monomial)

def scaleVar : ReplayRing := monomial (1,0,0,0) 1
def angleVar : ReplayRing := monomial (0,1,0,0) 1
def invScaleVar : ReplayRing := monomial (0,0,1,0) 1
def invDenVar : ReplayRing := monomial (0,0,0,1) 1

def scalars : TriangleJetScalars ReplayRing := (TriangleJetScalars.ofField ℚ).map (C.comp rationalSlope)

private def originalSeed : TriangleJetSeed ReplayRing :=
  goldenConicSeedReplay (C.comp rationalSlope) (C (ComputablePolynomial.C phi))
    (C slope) scaleVar invScaleVar invDenVar angleVar

def seed : TriangleJetSeed ReplayRing :=
  { originalSeed with x₂ := recordedSecondPlusReplay C scaleVar invScaleVar invDenVar angleVar }

theorem seed_eq : seed = originalSeed := by
  have he : originalSeed.x₂ = recordedSecondPlusReplay C scaleVar invScaleVar invDenVar angleVar :=
    funext (goldenConicSeedReplay_secondPlus_eq_recorded C scaleVar invScaleVar invDenVar angleVar)
  simp only [seed, ← he]

private def evaluateMonomial {K : Type*} [CommRing K] (h ℓ hi di : K) : Multiplicative Degrees →* K where
  toFun e := h ^ e.toAdd.1 * ℓ ^ e.toAdd.2.1 * hi ^ e.toAdd.2.2.1 * di ^ e.toAdd.2.2.2
  map_one' := by change h ^ 0 * ℓ ^ 0 * hi ^ 0 * di ^ 0 = _; simp
  map_mul' a b := by
    change h ^ (a.toAdd.1 + b.toAdd.1) * ℓ ^ (a.toAdd.2.1 + b.toAdd.2.1) *
      hi ^ (a.toAdd.2.2.1 + b.toAdd.2.2.1) * di ^ (a.toAdd.2.2.2 + b.toAdd.2.2.2) = _
    simp only [pow_add]
    ac_rfl

def evaluateMonomialHom {K : Type*} [CommRing K] (h ℓ hi di : K) : Multiplicative Degrees →* K :=
  evaluateMonomial h ℓ hi di

noncomputable def evaluate {K : Type*} [CommRing K] (f : Slope →+* K) (h ℓ hi di : K) : ReplayRing →+* K :=
  ComputableMonoidAlgebra.eval₂ f (evaluateMonomial h ℓ hi di)

@[simp] theorem evaluate_C {K : Type*} [CommRing K] (f : Slope →+* K) (h ℓ hi di : K) (a : Slope) :
    evaluate f h ℓ hi di (C a) = f a := by
  change ComputableMonoidAlgebra.eval₂ f (evaluateMonomial h ℓ hi di) (monomial 0 a) = _
  rw [ComputableMonoidAlgebra.eval₂_monomial]
  change f a * (evaluateMonomial h ℓ hi di) 1 = _
  rw [map_one, mul_one]

private theorem eval_vars {K : Type*} [CommRing K] (f : Slope →+* K) (h ℓ hi di : K) :
    evaluate f h ℓ hi di scaleVar = h ∧ evaluate f h ℓ hi di angleVar = ℓ ∧
      evaluate f h ℓ hi di invScaleVar = hi ∧ evaluate f h ℓ hi di invDenVar = di := by
  simp [evaluate, scaleVar, angleVar, invScaleVar, invDenVar, evaluateMonomial]

theorem map_seed {K : Type*} [CommRing K] (f : Slope →+* K) (h ℓ hi di : K) :
    seed.map (evaluate f h ℓ hi di) = goldenConicSeedReplay (f.comp rationalSlope)
      (f (ComputablePolynomial.C phi)) (f slope) h hi di ℓ := by
  obtain ⟨hh,hℓ,hhi,hdi⟩ := eval_vars f h ℓ hi di
  rw [seed_eq, originalSeed, map_goldenConicSeedReplay, hh, hℓ, hhi, hdi, evaluate_C, evaluate_C]
  congr 1
  ext a
  exact evaluate_C f h ℓ hi di (rationalSlope a)

theorem map_scalars {K : Type*} [CommRing K] (f : Slope →+* K) (h ℓ hi di : K) :
    scalars.map (evaluate f h ℓ hi di) = (TriangleJetScalars.ofField ℚ).map (f.comp rationalSlope) := by
  have he : (evaluate f h ℓ hi di).comp (C.comp rationalSlope) = f.comp rationalSlope :=
    RingHom.ext fun a => evaluate_C f h ℓ hi di (rationalSlope a)
  change (TriangleJetScalars.ofField ℚ).map ((evaluate f h ℓ hi di).comp (C.comp rationalSlope)) = _
  rw [he]

end SaariVerification.GoldenConicPolynomials.SparseJet
