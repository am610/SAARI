import SaariVerification.PolynomialSylvesterCoprime
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Localization.Away.Basic

namespace SaariVerification

open Polynomial
open scoped BigOperators

private theorem isCoprime_linear_of_eval_ne_zero {F : Type*} [Field F]
    (p : F[X]) (x : F) (hx : p.eval x ≠ 0) : IsCoprime (X - C x) p := by
  let g := X - C x
  let u := C (p.eval x)⁻¹
  have h := modByMonic_add_div p (monic_X_sub_C x)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  change C (p.eval x) + g * (p /ₘ g) = p at h
  have hu : u * C (p.eval x) = 1 := by
    rw [show u = C (p.eval x)⁻¹ from rfl, ← C_mul, inv_mul_cancel₀ hx, C_1]
  refine ⟨-(u * (p /ₘ g)), u, ?_⟩
  calc
    _ = u * (p - g * (p /ₘ g)) := by ring
    _ = 1 := by
      have he : p - g * (p /ₘ g) = C (p.eval x) := sub_eq_iff_eq_add.mpr h.symm
      rw [he, hu]

private theorem awayNumerator_eval {R L A : Type*} [CommRing R] [Field L] [CommRing A]
    (D : R[X]) [Algebra R[X] A] [IsLocalization.Away D A]
    (p : A) (n : ℕ) (a : R[X]) (ha : p * algebraMap R[X] A D ^ n = algebraMap R[X] A a)
    (f : R →+* L) (r : L) (hr : D.eval₂ f r ≠ 0) :
    a.eval₂ f r =
      (IsLocalization.Away.lift D
        (g := eval₂RingHom f r) (isUnit_iff_ne_zero.mpr hr) : A →+* L) p * (D.eval₂ f r) ^ n := by
  let m : A →+* L := IsLocalization.Away.lift D
    (g := eval₂RingHom f r) (isUnit_iff_ne_zero.mpr hr)
  have h := congrArg m ha
  simpa only [m, map_mul, map_pow, IsLocalization.Away.lift_eq, coe_eval₂RingHom] using h.symm

/-- A split modular test certifies nonvanishing at every characteristic-zero
profile with the given monic polynomial. Denominators may be localized away
from one polynomial that is invertible at each tested root. -/
theorem localized_ne_zero_at_root_of_split_reduction
    {R F K κ : Type*} [CommRing R] [Field F] [Field K] [Fintype κ]
    (red : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (P D : R[X]) (hMonic : P.Monic) (hDegree : 0 < P.natDegree)
    (roots : κ → F) (hSplit : P.map red = ∏ i, (X - C (roots i)))
    (hDen : ∀ i, D.eval₂ red (roots i) ≠ 0)
    (A : Type*) [CommRing A] [Algebra R[X] A] [IsLocalization.Away D A]
    (p : A) (hValue : ∀ i, (IsLocalization.Away.lift D
      (g := eval₂RingHom red (roots i)) (isUnit_iff_ne_zero.mpr (hDen i)) : A →+* F) p ≠ 0)
    (x : K) (hRoot : P.eval₂ ι x = 0) (hx : D.eval₂ ι x ≠ 0) :
    (IsLocalization.Away.lift D
      (g := eval₂RingHom ι x) (isUnit_iff_ne_zero.mpr hx) : A →+* K) p ≠ 0 := by
  classical
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj D p
  have hCoprime : IsCoprime (P.map red) (a.map red) := by
    rw [hSplit]
    apply IsCoprime.prod_left
    intro i _
    apply isCoprime_linear_of_eval_ne_zero
    rw [eval_map, awayNumerator_eval D p n a ha red (roots i) (hDen i)]
    exact mul_ne_zero (hValue i) (pow_ne_zero n (hDen i))
  have hLead : red P.leadingCoeff ≠ 0 := by rw [hMonic, map_one]; exact one_ne_zero
  have hP₀ : P.map red ≠ 0 := (hMonic.map red).ne_zero
  have hPdeg := natDegree_map_of_leadingCoeff_ne_zero red hLead
  intro hz
  have ha₀ : a.eval₂ ι x = 0 := by rw [awayNumerator_eval D p n a ha ι x hx, hz, zero_mul]
  exact no_common_root_of_coprime_reduction_of_left_degree red ι hι P a P.natDegree a.natDegree
    (Nat.add_pos_left hDegree _) le_rfl le_rfl hPdeg hP₀ hCoprime x hRoot ha₀

/-- A polynomial-localized obstruction known to vanish under injective
evaluation also vanishes under every admissible specialization. -/
theorem localized_specialization_eq_zero_of_injective_eval
    {R F K A : Type*} [CommRing R] [Field F] [Field K] [CommRing A] [Algebra R[X] A]
    (D : R[X]) [IsLocalization.Away D A] (f : R →+* K) (g : R →+* F)
    (x : K) (y : F) (hx : D.eval₂ f x ≠ 0) (hy : D.eval₂ g y ≠ 0)
    (hInj : Function.Injective (eval₂RingHom f x)) (p : A)
    (hZero : (IsLocalization.Away.lift D
      (g := eval₂RingHom f x) (isUnit_iff_ne_zero.mpr hx) : A →+* K) p = 0) :
    (IsLocalization.Away.lift D
      (g := eval₂RingHom g y) (isUnit_iff_ne_zero.mpr hy) : A →+* F) p = 0 := by
  let h : A →+* K := IsLocalization.Away.lift D
    (g := eval₂RingHom f x) (isUnit_iff_ne_zero.mpr hx)
  have hLift : Function.Injective h := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) h).mpr
    intro a b
    constructor
    · exact congrArg h
    · intro he
      change (IsLocalization.Away.lift D (g := eval₂RingHom f x) (isUnit_iff_ne_zero.mpr hx) : A →+* K)
          (algebraMap R[X] A a) =
        (IsLocalization.Away.lift D (g := eval₂RingHom f x) (isUnit_iff_ne_zero.mpr hx) : A →+* K)
          (algebraMap R[X] A b) at he
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at he
      exact congrArg (algebraMap R[X] A) (hInj he)
  have hp : p = 0 := hLift (hZero.trans (map_zero h).symm)
  rw [hp, map_zero]

end SaariVerification
