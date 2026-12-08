import SaariVerification.RationalLogLaurentDerivation

/-!
The ordinary and logarithmic Laurent extensions use the same physical
time factor and can be viewed over the original ground field.
-/
namespace SaariVerification

open scoped LaurentSeries

noncomputable section

/-- Scaling the Laurent Euler derivative by a Laurent coefficient gives
a derivation with the algebra-induced scalar action. -/
def scaledLaurentEuler {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (c : R⸨X⸩) (D : Derivation k R R) :
    @Derivation k R⸨X⸩ R⸨X⸩ _ _ _ _ _ Algebra.toModule := by
  let E := laurentEulerWithCoefficients D
  have hAdd (x y : R⸨X⸩) : E (x + y) = E x + E y := E.map_add x y
  have hMul (x y : R⸨X⸩) : E (x * y) = x * E y + y * E x := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
  have hGround (a : k) : E (algebraMap k R⸨X⸩ a) = 0 := E.map_algebraMap a
  have hOne : E 1 = 0 := E.map_one_eq_zero
  letI : Module k R⸨X⸩ := Algebra.toModule
  exact
    { toFun := fun x => c * E x
      map_add' := fun x y => by rw [hAdd, mul_add]
      map_smul' := fun a x => by
        change c * E (algebraMap k R⸨X⸩ a * x) = algebraMap k R⸨X⸩ a * (c * E x)
        rw [hMul, hGround, mul_zero, add_zero, mul_left_comm]
      map_one_eq_zero' := by
        change c * E 1 = 0
        rw [hOne, mul_zero]
      leibniz' := fun x y => by
        change c * E (x * y) = x * (c * E y) + y * (c * E x)
        rw [hMul, mul_add, mul_left_comm c x, mul_left_comm c y] }

theorem scaledLaurentEuler_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (c : R⸨X⸩) (D : Derivation k R R) (x : R⸨X⸩) :
    scaledLaurentEuler c D x = c * laurentEulerWithCoefficients D x := rfl

/-- Restricting the scalar field before extending Euler differentiation
leaves its pointwise action on Laurent series unchanged. -/
theorem laurentEuler_restrictScalars_apply {k K R : Type*} [CommRing k] [CommRing K]
    [CommRing R] [Algebra k K] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (D : Derivation K R R) (f : R⸨X⸩) :
    laurentEulerWithCoefficients (D.restrictScalars k) f = laurentEulerWithCoefficients D f := by
  apply HahnSeries.ext
  funext n
  rw [laurentEulerWithCoefficients_coeff, laurentEulerWithCoefficients_coeff, Derivation.restrictScalars_apply]

/-- Multiplying the Euler derivation by a Laurent unit preserves
the existence of antiderivatives. -/
theorem scaledLaurentEuler_surjective_of_unit {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (c : R⸨X⸩ˣ) (D : Derivation k R R)
    (hD : Function.Surjective (laurentEulerWithCoefficients D)) :
    Function.Surjective (scaledLaurentEuler (c : R⸨X⸩) D) := by
  intro x
  obtain ⟨y, hy⟩ := hD ((↑c⁻¹ : R⸨X⸩) * x)
  refine ⟨y, ?_⟩
  rw [scaledLaurentEuler_apply, hy, ← mul_assoc, Units.mul_inv, one_mul]

end
end SaariVerification
