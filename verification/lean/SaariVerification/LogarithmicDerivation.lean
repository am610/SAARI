import SaariVerification.FractionDerivation
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.LinearCombination

/-!
A differential field extends to a rational function field with a
prescribed logarithmic derivative for the new variable.
-/
namespace SaariVerification

open Polynomial

noncomputable section

variable {k : Type*} [CommRing k]

/-- Extend a derivation to polynomials with a prescribed logarithmic
    derivative for the polynomial variable. -/
def logarithmicPolynomialDerivation {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (c : A) : Derivation k A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs +
    (C c * X) • Polynomial.derivative'.restrictScalars k

@[simp]
theorem logarithmicPolynomialDerivation_C {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (c a : A) :
    logarithmicPolynomialDerivation D c (C a) = C (D a) := by
  simp [logarithmicPolynomialDerivation]

@[simp]
theorem logarithmicPolynomialDerivation_X {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (c : A) :
    logarithmicPolynomialDerivation D c X = C c * X := by
  simp [logarithmicPolynomialDerivation]

private theorem coeff_logarithmicPolynomialDerivation {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (c : A) (p : A[X]) (n : ℕ) :
    (logarithmicPolynomialDerivation D c p).coeff n =
      D (p.coeff n) + (C c * X * p.derivative).coeff n := by
  change (PolynomialModule.equivPolynomialSelf (D.mapCoeffs p) +
    (C c * X) * p.derivative).coeff n = _
  rw [coeff_add]
  rfl

/-- Coefficient reduction commutes with the extended polynomial
    derivation whenever it commutes with the original derivation. -/
theorem map_logarithmicPolynomialDerivation {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →+* B)
    (D : Derivation k A A) (E : Derivation k B B) (h : ∀ a, E (f a) = f (D a))
    (c : A) (p : A[X]) :
    logarithmicPolynomialDerivation E (f c) (p.map f) =
      (logarithmicPolynomialDerivation D c p).map f := by
  ext n
  simp only [coeff_logarithmicPolynomialDerivation, coeff_map, map_add, h, derivative_map]
  congr 1
  rw [← map_C, ← map_X f, ← Polynomial.map_mul, ← Polynomial.map_mul, coeff_map]

variable {F : Type*} [Field F] [Algebra k F]

/-- Adjoin a nonzero variable whose logarithmic derivative is the
    prescribed field element, preserving the original derivation. -/
theorem exists_logarithmic_derivation_extension (D : Derivation k F F) (c : F) :
    ∃ (E : Derivation k (RatFunc F) (RatFunc F)) (w : RatFunc F),
      w ≠ 0 ∧ E w = algebraMap F (RatFunc F) c * w ∧
      ∀ a, E (algebraMap F (RatFunc F) a) = algebraMap F (RatFunc F) (D a) := by
  let d := logarithmicPolynomialDerivation D c
  let w := algebraMap F[X] (RatFunc F) X
  refine ⟨fractionDerivation d, w, ?_, ?_, ?_⟩
  · simpa only [w, map_zero] using (IsFractionRing.injective F[X] (RatFunc F)).ne X_ne_zero
  · change fractionDerivation d (algebraMap F[X] (RatFunc F) X) =
      algebraMap F (RatFunc F) c * algebraMap F[X] (RatFunc F) X
    rw [fractionDerivation_algebraMap, logarithmicPolynomialDerivation_X, map_mul]
    rfl
  · intro a
    change fractionDerivation d (algebraMap F[X] (RatFunc F) (C a)) =
      algebraMap F[X] (RatFunc F) (C (D a))
    rw [fractionDerivation_algebraMap, logarithmicPolynomialDerivation_C]

/-- After adjoining a unit with a prescribed logarithmic derivative,
    two derivatives of a term of known weight are computed in the
    original field. -/
theorem logarithmic_derivation_weighted_second {L : Type*} [Field L] [Algebra k L]
    (i : F →ₐ[k] L) (D : Derivation k F F) (E : Derivation k L L)
    (hE : ∀ a, E (i a) = i (D a)) {w : L} (hw : w ≠ 0) {α : F}
    (hLog : E w = -i α * w) (m n : ℤ) (a : F) :
    let Δ : Derivation k L L := w ^ m • E
    let da := D a - (n : F) * α * a
    Δ (Δ (w ^ n * i a)) =
      w ^ (2 * m + n) * i (D da - ((m + n : ℤ) : F) * α * da) := by
  let Δ : Derivation k L L := w ^ m • E
  have hPow (j : ℤ) : E (w ^ j) = -((j : L) * i α) * w ^ j := by
    rw [E.leibniz_zpow, hLog, zsmul_eq_mul, smul_eq_mul]
    have h : w ^ (j - 1) * w = w ^ j := by
      rw [zpow_sub₀ hw, zpow_one, div_mul_cancel₀ _ hw]
    linear_combination -((j : L) * i α) * h
  have hAction (j : ℤ) (x : F) :
      Δ (w ^ j * i x) = w ^ (m + j) * i (D x - (j : F) * α * x) := by
    change w ^ m * E (w ^ j * i x) = _
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, hE, hPow, zpow_add₀ hw]
    simp only [map_sub, map_mul, map_intCast]
    ring
  change Δ (Δ (w ^ n * i a)) = _
  rw [hAction, hAction]
  rw [two_mul, add_assoc]

end

end SaariVerification
