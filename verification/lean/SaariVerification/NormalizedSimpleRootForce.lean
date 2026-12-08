import SaariVerification.NormalizedPolynomialTransverse
import SaariVerification.TransverseSimpleRootForce
import Mathlib.Algebra.Polynomial.Derivative

/-!
Local force bounds at a normalized place above a simple squared-length
zero in a rational parameter.
-/
namespace SaariVerification

open Polynomial

private theorem polynomial_factor_of_simple_root {k : Type*} [Field k]
    (P : k[X]) (a : k) (hZero : P.eval a = 0) (hDerivative : P.derivative.eval a ≠ 0) :
    ∃ Q : k[X], P = (X - C a) * Q ∧ Q.eval a ≠ 0 := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show IsRoot P a from hZero)
  refine ⟨Q, hQ, ?_⟩
  simpa only [hQ, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] using hDerivative

/-- Nonzero values of the numerator and denominator lift their rational
    quotient to a unit at any normalized place above the parameter. -/
theorem normalized_polynomial_place_rational_unit {k F : Type*}
    [Field k] [Field F] [Algebra k[X] F]
    (a : k) (p : Ideal (integralClosure k[X] F)) [p.IsPrime]
    (hUnder : p.under k[X] = RingHom.ker (evalRingHom a))
    (f : Localization.AtPrime p →+* F)
    (hf : ∀ c : integralClosure k[X] F,
      f (algebraMap _ (Localization.AtPrime p) c) = algebraMap _ F c)
    (num den : k[X]) (hNum : num.eval a ≠ 0) (hDen : den.eval a ≠ 0) :
    ∃ u : (Localization.AtPrime p)ˣ,
      f (u : Localization.AtPrime p) = algebraMap k[X] F num / algebraMap k[X] F den := by
  let R := k[X]
  let C₀ := integralClosure R F
  let A := Localization.AtPrime p
  let m := algebraMap R C₀
  let j := algebraMap C₀ A
  letI : Algebra k A := (j.comp (m.comp (algebraMap k R))).toAlgebra
  have hLift (P : k[X]) (hP : P.eval a ≠ 0) : ∃ u : Aˣ, f (u : A) = algebraMap R F P := by
    have hEval : IsLocalRing.residue A (j (m P)) =
        algebraMap k (IsLocalRing.ResidueField A) (P.eval a) :=
      normalized_polynomial_place_residue_eval a p hUnder P
    have hR : IsLocalRing.residue A (j (m P)) ≠ 0 := by
      rw [hEval]
      exact (map_ne_zero_iff _ (algebraMap k (IsLocalRing.ResidueField A)).injective).mpr hP
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hR
    refine ⟨u, ?_⟩
    rw [hu, hf, ← IsScalarTower.algebraMap_apply R C₀ F]
  obtain ⟨u, hu⟩ := hLift num hNum
  obtain ⟨v, hv⟩ := hLift den hDen
  refine ⟨u * v⁻¹, ?_⟩
  rw [Units.val_mul, map_mul, map_units_inv, hu, hv, div_eq_mul_inv]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1700000 in
/-- A simple exterior squared-length zero lifts as a parameter times
    a unit. If the parameter derivative lifts to a unit as well, the
    physical derivative admits a transverse scaling at that place. -/
theorem normalized_simple_root_transverse_data {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    [Algebra k[X] F] [IsScalarTower k k[X] F]
    [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    (D : Derivation k F F) (a : k) (p : Ideal (integralClosure k[X] F))
    [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)]
    (hUnder : p.under k[X] = RingHom.ker (evalRingHom a))
    (f : Localization.AtPrime p →+* F) (hInj : Function.Injective f)
    (hf : ∀ c : integralClosure k[X] F,
      f (algebraMap _ (Localization.AtPrime p) c) = algebraMap _ F c)
    (d : (Localization.AtPrime p)ˣ) (hDx : D (algebraMap k[X] F X) = f (d : Localization.AtPrime p))
    (s : Localization.AtPrime p) (num den : k[X])
    (hSquare : f s ^ 2 = algebraMap k[X] F num / algebraMap k[X] F den)
    (hDen : den.eval a ≠ 0) (hZero : num.eval a = 0) (hDerivative : num.derivative.eval a ≠ 0) :
    let A := Localization.AtPrime p
    ∃ (z : A), Irreducible z ∧ ∃ (m : ℕ),
      (∀ b : A, f z ^ m * D (f b) ∈ f.range) ∧
      (∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) ∧
      ∃ (y : A) (v : Aˣ), ¬IsUnit s ∧ s ^ 2 = y * (v : A) ∧ D (f y) = f (d : A) := by
  let R := k[X]
  let C₀ := integralClosure R F
  let A := Localization.AtPrime p
  let m₀ := algebraMap R C₀
  let j := algebraMap C₀ A
  letI : Algebra k A := (j.comp (m₀.comp (algebraMap k R))).toAlgebra
  let η := f (d : A)
  have hη : η ≠ 0 := (d.map f.toMonoidHom).ne_zero
  let E : Derivation k F F := η⁻¹ • D
  have hEX : E (algebraMap k[X] F X) = 1 := by
    change η⁻¹ * D (algebraMap k[X] F X) = 1
    rw [hDx]
    exact inv_mul_cancel₀ hη
  have hCompare (x : F) : D x = η * E x := by
    change D x = η * (η⁻¹ * D x)
    rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]
  obtain ⟨z, hz, m, hRegular, c, hc⟩ := normalized_polynomial_place_transverse_scaling E hEX a p hUnder f hInj hf
  have hShift (x : F) : f z ^ m * D x = η * (f z ^ m * E x) := by
    rw [hCompare x, mul_left_comm]
  have hDreg (b : A) : f z ^ m * D (f b) ∈ f.range := by
    rw [hShift]
    exact f.range.mul_mem ⟨(d : A), rfl⟩ (hRegular b)
  have hDz : f z ^ m * D (f z) = f (↑(d * c) : A) := by
    rw [hShift, hc, Units.val_mul, map_mul]
  obtain ⟨Q, hQ, hQ₀⟩ := polynomial_factor_of_simple_root num a hZero hDerivative
  obtain ⟨v, hv⟩ := normalized_polynomial_place_rational_unit a p hUnder f hf Q den hQ₀ hDen
  let y := j (m₀ (X - C a))
  have hyMap : f y = algebraMap R F (X - C a) := (hf _).trans (IsScalarTower.algebraMap_apply R C₀ F _).symm
  have hyR : IsLocalRing.residue A y = 0 := by
    have he := normalized_polynomial_place_residue_eval (F := F) a p hUnder (X - C a)
    simpa only [y, eval_sub, eval_X, eval_C, sub_self, map_zero] using he
  have hS : s ^ 2 = y * (v : A) := by
    apply hInj
    rw [map_pow, map_mul, hSquare, hyMap, hv, hQ, map_mul, mul_div_assoc]
  have hsM : ¬IsUnit s := by
    intro hu
    have he := congrArg (IsLocalRing.residue A) hS
    rw [map_pow, map_mul, hyR, zero_mul] at he
    exact (pow_ne_zero 2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu)) he
  have hC : algebraMap R F (C a) = algebraMap k F a :=
    (IsScalarTower.algebraMap_apply k R F a).symm
  have hyD : D (f y) = f (d : A) := by
    rw [hyMap, map_sub (algebraMap R F), map_sub D, hC, D.map_algebraMap, sub_zero]
    exact hDx
  exact ⟨z, hz, m, hDreg, ⟨d * c, hDz⟩, y, v, hsM, hS, hyD⟩

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 1200000 in
/-- At the normalized place over a simple exterior zero, the same
uniformizer that regularizes the derivative bounds the inverse cube. -/
theorem normalized_simple_root_transverse_force_bound {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    [Algebra k[X] F] [IsScalarTower k k[X] F]
    [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    (D : Derivation k F F) (a : k) (p : Ideal (integralClosure k[X] F))
    [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)]
    (hUnder : p.under k[X] = RingHom.ker (evalRingHom a))
    (f : Localization.AtPrime p →+* F) (hInj : Function.Injective f)
    (hf : ∀ c : integralClosure k[X] F,
      f (algebraMap _ (Localization.AtPrime p) c) = algebraMap _ F c)
    (d : (Localization.AtPrime p)ˣ) (hDx : D (algebraMap k[X] F X) = f (d : Localization.AtPrime p))
    (s : Localization.AtPrime p) (hs : s ≠ 0) (num den : k[X])
    (hSquare : f s ^ 2 = algebraMap k[X] F num / algebraMap k[X] F den)
    (hDen : den.eval a ≠ 0) (hZero : num.eval a = 0) (hDerivative : num.derivative.eval a ≠ 0) :
    let A := Localization.AtPrime p
    ∃ (z : A), Irreducible z ∧ ∃ (m : ℕ),
      (∀ b : A, f z ^ m * D (f b) ∈ f.range) ∧
      (∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) ∧
      f z ^ (2 * (m + 1)) * (f s ^ 3)⁻¹ ∈ f.range := by
  let R := k[X]
  let C₀ := integralClosure R F
  let A := Localization.AtPrime p
  let algKA : Algebra k A :=
    ((algebraMap C₀ A).comp ((algebraMap R C₀).comp (algebraMap k R))).toAlgebra
  obtain ⟨z, hz, m, hRegular, ⟨u, hu⟩, y, v, hsM, hSY, hDy⟩ :=
    normalized_simple_root_transverse_data D a p hUnder f hInj hf d hDx s num den
      hSquare hDen hZero hDerivative
  refine ⟨z, hz, m, hRegular, ⟨u, hu⟩, ?_⟩
  let hBoundAt := @transverse_simple_root_inverse_cube_regular_of_ringHom k A F
    ‹Field k› ‹CharZero k› (inferInstanceAs (CommRing (Localization.AtPrime p)))
    (inferInstanceAs (IsDomain (Localization.AtPrime p))) ‹IsDiscreteValuationRing (Localization.AtPrime p)›
    ‹Field F› algKA ‹Algebra k F›
  have hBound := hBoundAt f hInj D (z := z) hz m hRegular u.isUnit hu s y hs hsM v d hSY hDy
  exact hBound.2

end SaariVerification
