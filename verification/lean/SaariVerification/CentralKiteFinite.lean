import Mathlib.Tactic.ComputeDegree
import SaariVerification.PolynomialSylvesterCoprime
import SaariVerification.SignedPolynomialEvaluation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace SaariVerification

open Polynomial Set

section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The squared force equation for one of the two axial bodies in a
symmetric four-body configuration, in Albouy's normalized coordinates. -/
def centralKiteEquation (z t : R) : R :=
  ((t - 2) * (t + 1) + (2 + t) * z ^ 3) ^ 2 * (z ^ 2 + (1 - t) ^ 2) ^ 3 - 64 * z ^ 6 * t ^ 4

theorem centralKiteEquation_map (f : R →+* S) (z t : R) :
    f (centralKiteEquation z t) = centralKiteEquation (f z) (f t) := by
  simp only [centralKiteEquation, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]

end

noncomputable section

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def kitePositive : ℤ[X][X] := centralKiteEquation (C (X : ℤ[X])) X
private def kiteNegative : ℤ[X][X] := centralKiteEquation (C (X : ℤ[X])) (-X)
private def kiteResultant : ℤ[X] := (polynomialSylvesterMatrix kitePositive kiteNegative 10 10).det

private theorem kitePositive_deg : kitePositive.natDegree ≤ 10 := by
  unfold kitePositive centralKiteEquation
  compute_degree!

private theorem kiteNegative_deg : kiteNegative.natDegree ≤ 10 := by
  unfold kiteNegative centralKiteEquation
  compute_degree!

private def kiteReduction : ℤ[X] →+* ZMod 3 := eval₂RingHom (Int.castRingHom (ZMod 3)) 2

private theorem kitePositive_reduce : kitePositive.map kiteReduction = centralKiteEquation (2 : (ZMod 3)[X]) X := by
  unfold kitePositive
  change mapRingHom kiteReduction (centralKiteEquation (C (X : ℤ[X])) X) = _
  simp only [centralKiteEquation_map, coe_mapRingHom, map_C, map_X]
  rw [show kiteReduction X = (2 : ZMod 3) from eval₂_X _ _, show C (2 : ZMod 3) = 2 from C_eq_natCast 2]

private theorem kiteNegative_reduce : kiteNegative.map kiteReduction = centralKiteEquation (2 : (ZMod 3)[X]) (-X) := by
  unfold kiteNegative
  change mapRingHom kiteReduction (centralKiteEquation (C (X : ℤ[X])) (-X)) = _
  simp only [centralKiteEquation_map, map_neg, coe_mapRingHom, map_C, map_X]
  rw [show kiteReduction X = (2 : ZMod 3) from eval₂_X _ _, show C (2 : ZMod 3) = 2 from C_eq_natCast 2]

private def bezoutPlus : ℤ[X] := polynomialOfCoefficients [1, 1, 0, -1, -1, 1, 1, -1, 1, 1]
private def bezoutMinus : ℤ[X] := polynomialOfCoefficients [1, -1, 0, 1, -1, -1, 1, 1, 1, -1]
private def bezoutRemainder : ℤ[X] := polynomialOfCoefficients
  [16333, 0, 1190, 0, -13320, 0, 6990, 0, 28382, 0, -3304, 0, -468, 0, 590, 0, 38, 0, 6]

private theorem kite_integer_bezout : bezoutPlus * centralKiteEquation (2 : ℤ[X]) X +
    bezoutMinus * centralKiteEquation (2 : ℤ[X]) (-X) = 1 + 3 * bezoutRemainder := by
  simp only [bezoutPlus, bezoutMinus, bezoutRemainder, polynomialOfCoefficients,
    C_eq_intCast, centralKiteEquation]
  norm_num [C_eq_intCast]
  ring

private theorem kite_reduced_coprime : IsCoprime (kitePositive.map kiteReduction) (kiteNegative.map kiteReduction) := by
  let m : ℤ[X] →+* (ZMod 3)[X] := mapRingHom (Int.castRingHom (ZMod 3))
  refine ⟨m bezoutPlus, m bezoutMinus, ?_⟩
  have h := congrArg m kite_integer_bezout
  simp only [map_add, map_mul, centralKiteEquation_map, map_ofNat, map_one, map_neg,
    show m X = X from map_X _, show (3 : (ZMod 3)[X]) = 0 from CharP.cast_eq_zero _ 3,
    zero_mul, add_zero] at h
  simpa only [kitePositive_reduce, kiteNegative_reduce] using h

private theorem sylvester_ne_zero_of_coprime_specialization {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (p q : R[X]) (m n : ℕ) (hm : (p.map f).natDegree = m)
    (hp : p.map f ≠ 0) (hq : (q.map f).natDegree ≤ n) (hC : IsCoprime (p.map f) (q.map f)) :
    (polynomialSylvesterMatrix p q m n).det ≠ 0 := by
  subst m
  intro hz
  apply polynomialSylvester_det_ne_zero_of_isCoprime_of_right_degree_le (p.map f) (q.map f) n hp hq hC
  rw [← polynomialSylvesterMatrix_map, ← f.map_det, hz, map_zero]

private theorem kiteResultant_ne_zero : kiteResultant ≠ 0 := by
  have hMonic : (kitePositive.map kiteReduction).Monic := by
    rw [kitePositive_reduce]
    unfold centralKiteEquation
    monicity!
  have hD : (kitePositive.map kiteReduction).natDegree = 10 := by
    rw [kitePositive_reduce]
    unfold centralKiteEquation
    compute_degree!
  exact sylvester_ne_zero_of_coprime_specialization kiteReduction kitePositive kiteNegative 10 10 hD
    hMonic.ne_zero (natDegree_map_le.trans kiteNegative_deg) kite_reduced_coprime

private theorem kitePositive_at (z t : ℝ) :
    kitePositive.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) t = centralKiteEquation z t := by
  unfold kitePositive
  rw [← coe_eval₂RingHom, centralKiteEquation_map]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]

private theorem kiteNegative_at (z t : ℝ) :
    kiteNegative.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) t = centralKiteEquation z (-t) := by
  unfold kiteNegative
  rw [← coe_eval₂RingHom, centralKiteEquation_map, map_neg]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]

/-- The two squared kite equations have only finitely many real
parameter pairs. A specialization modulo three witnesses that their
Sylvester determinant in the axial parameter is a nonzero polynomial. -/
theorem finite_centralKite_equation_pairs :
    {p : ℝ × ℝ | centralKiteEquation p.1 p.2 = 0 ∧ centralKiteEquation p.1 (-p.2) = 0}.Finite := by
  let Z := {z : ℝ | IsRoot (kiteResultant.map (Int.castRingHom ℝ)) z}
  let T (z : ℝ) := {t : ℝ | IsRoot (centralKiteEquation (C z) (X : ℝ[X])) t}
  have hInjective : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hZ : Z.Finite := finite_setOf_isRoot ((Polynomial.map_ne_zero_iff hInjective).mpr kiteResultant_ne_zero)
  have hT (z : ℝ) : (T z).Finite := by
    have hMonic : (centralKiteEquation (C z) (X : ℝ[X])).Monic := by
      unfold centralKiteEquation
      monicity!
    exact finite_setOf_isRoot hMonic.ne_zero
  have hUnion : (⋃ z ∈ Z, (fun t => (z, t)) '' T z).Finite :=
    hZ.biUnion fun z _ => (hT z).image _
  apply hUnion.subset
  rintro ⟨z, t⟩ ⟨hA, hB⟩
  have hz : z ∈ Z := by
    have h := polynomialSylvester_map_det_eq_zero_of_common_root (eval₂RingHom (Int.castRingHom ℝ) z)
      kitePositive kiteNegative 10 10 (by decide) kitePositive_deg kiteNegative_deg t
      ((kitePositive_at z t).trans hA) ((kiteNegative_at z t).trans hB)
    exact (eval_map (Int.castRingHom ℝ) z).trans h
  have ht : t ∈ T z := by
    change (centralKiteEquation (C z) (X : ℝ[X])).eval t = 0
    rw [← coe_evalRingHom, centralKiteEquation_map (evalRingHom t)]
    simpa only [coe_evalRingHom, eval_C, eval_X] using hA
  exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, t, ht, rfl⟩⟩

end

end SaariVerification
