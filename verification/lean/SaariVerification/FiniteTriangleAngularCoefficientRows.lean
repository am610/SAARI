import SaariVerification.PackedPolynomialIdentity
import SaariVerification.BivariateIntegerReplay

namespace SaariVerification

open Polynomial

/-- A slope coefficient is given by its integer coefficients in the profile root.
The outer list runs in increasing power of the slope. -/
noncomputable def triangleAngularExactRow {R : Type*} [CommRing R] (a : R)
    (cs : List (List ℤ)) : R[X] :=
  polynomialOfCoefficients (cs.map fun l => (polynomialOfCoefficients l).eval₂ (Int.castRingHom R) a)

theorem triangleAngularExactRow_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) (cs : List (List ℤ)) :
    (triangleAngularExactRow a cs).map f = triangleAngularExactRow (f a) cs := by
  simp only [triangleAngularExactRow, map_polynomialOfCoefficients, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [hom_eval₂, Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem triangleAngularExactRow_degree {R : Type*} [CommRing R]
    (a : R) (cs : List (List ℤ)) (d : ℕ) (hc : cs.length ≤ d + 1) :
    (triangleAngularExactRow a cs).natDegree ≤ d :=
  natDegree_polynomialOfCoefficients_le _ d (by simpa only [List.length_map] using hc)

/-- Check a residue row by integer Horner evaluation and coefficientwise
reduction. Trimming accommodates leading coefficients that vanish modulo p. -/
theorem triangleAngularExactRow_residue (p : ℕ) (a : ℤ) (cs : List (List ℤ)) (out : List ℤ)
    (hc : CoefficientList.trim 0 (cs.map fun l => hornerCoefficients a l % p) = out) :
    triangleAngularExactRow (a : ZMod p) cs = (polynomialOfCoefficients out).map (Int.castRingHom (ZMod p)) := by
  rw [← hc, CoefficientList.polynomialOfCoefficients_trim, map_polynomialOfCoefficients]
  unfold triangleAngularExactRow
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  change (polynomialOfCoefficients l).eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) a) =
    ((hornerCoefficients a l % p : ℤ) : ZMod p)
  rw [eval₂_at_apply, eval_polynomialOfCoefficients, ZMod.intCast_mod]
  rfl

end SaariVerification
