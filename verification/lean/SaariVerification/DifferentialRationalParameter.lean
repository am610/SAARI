import SaariVerification.DifferentialPolynomials
import Mathlib.FieldTheory.RatFunc.Basic

/-!
Rational functions of a parameter with derivative one form a
subfield preserved by the derivation.
-/
namespace SaariVerification

open Polynomial

noncomputable section

/-- A family killed by the second derivative is affine in one
    parameter with derivative one as soon as one family member varies. -/
theorem exists_affine_family_parameter {k F ι : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F)
    (p : ι → F) (hAffine : ∀ a, D (D (p a)) = 0)
    (hVar : ∃ a, D (p a) ≠ 0) :
    let K := derivationConstantSubfield D
    ∃ t : F, D t = 1 ∧ ∃ a b : ι → K,
      ∀ i, p i = aeval t (C (a i) * X + C (b i)) := by
  obtain ⟨i, hi⟩ := hVar
  let t := p i / D (p i)
  have ht : D t = 1 := by
    dsimp only [t]
    rw [D.leibniz_div_const _ _ (hAffine i), smul_eq_mul, inv_mul_cancel₀ hi]
  let K := derivationConstantSubfield D
  let a (j : ι) : K := ⟨D (p j), hAffine j⟩
  let b (j : ι) : K := ⟨p j - D (p j) * t, by
    change D (p j - D (p j) * t) = 0
    rw [map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, ht, hAffine j, mul_zero, add_zero, mul_one, sub_self]⟩
  refine ⟨t, ht, a, b, ?_⟩
  intro j
  simp only [map_add, map_mul, aeval_X, aeval_C]
  change p j = D (p j) * t + (p j - D (p j) * t)
  ring

/-- Evaluation at a parameter with derivative one identifies the
    rational function field of the constant field inside the ambient field.
    The image of this evaluation is closed under differentiation. -/
theorem exists_rational_parameter_derivation_closed {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (t : F) (ht : D t = 1) :
    let K := derivationConstantSubfield D
    ∃ (f : RatFunc K →ₐ[K] F),
      (∀ p : K[X], f (algebraMap K[X] (RatFunc K) p) = aeval t p) ∧
      ∀ x : RatFunc K, D (f x) ∈ f.toRingHom.range := by
  let K := derivationConstantSubfield D
  let j := algebraMap K[X] (RatFunc K)
  let g : K[X] →ₐ[K] F := aeval t
  have hg : Function.Injective g := aeval_injective_over_derivation_constants D t ht
  let f : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom hg
  have hEval (p : K[X]) : f (j p) = aeval t p :=
    IsFractionRing.lift_algebraMap (K := RatFunc K) hg p
  have hDerivative (p : K[X]) : D (aeval t p) = aeval t p.derivative := by
    change D (aeval t p) = aeval t p.derivative
    simpa only [ht, mul_one] using derivation_aeval_constant_coefficients D t p
  refine ⟨f, hEval, ?_⟩
  intro x
  obtain ⟨p, q, _, hq⟩ := IsFractionRing.div_surjective (A := K[X]) x
  have hQ : j p / j q = x := hq
  refine ⟨(j q)⁻¹ ^ 2 * (j q * j p.derivative - j p * j q.derivative), ?_⟩
  change f ((j q)⁻¹ ^ 2 * (j q * j p.derivative - j p * j q.derivative)) = D (f x)
  rw [← hQ, map_div₀, D.leibniz_div]
  simp only [hEval, map_mul, map_pow, map_inv₀, map_sub, smul_eq_mul, hDerivative]

end

end SaariVerification
