import SaariVerification.FiniteTriangleCriticalExterior
import SaariVerification.NormalizedPolynomialPlace

/-!
The exterior potential has a pole at a normalized signed-length place
above the selected finite parameter.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 2400000 in
/-- A unique exterior squared-length zero above a finite parameter gives a
    pole of the signed reciprocal sum in the normalized local ring. -/
theorem signed_reciprocal_pole_at_normalized_parameter {k F E : Type*}
    [Field k] [CharZero k] [Field F] [Fintype E] [DecidableEq E]
    [Algebra k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F]
    (r : E → F) (den : k[X]) (num : E → k[X]) (i : E) (hr : r i ≠ 0)
    (hSq : ∀ j, r j ^ 2 = algebraMap k[X] F (num j) / algebraMap k[X] F den)
    (a : k) (hDen : den.eval a ≠ 0) (hZero : (num i).eval a = 0)
    (hOther : ∀ j, j ≠ i → (num j).eval a ≠ 0) :
    let C := integralClosure k[X] F
    ∃ (Q : Ideal C) (_hQ : Q.IsPrime),
      Q.under k[X] = RingHom.ker (evalRingHom a) ∧ IsDiscreteValuationRing (Localization.AtPrime Q) ∧
      ∃ (f : Localization.AtPrime Q →+* F) (s : E → Localization.AtPrime Q), Function.Injective f ∧
        (∀ c : C, f (algebraMap C _ c) = algebraMap C F c) ∧
        (∀ j, f (s j) = r j) ∧ ¬IsUnit (s i) ∧
        (∀ j, j ≠ i → IsUnit (s j)) ∧ (∑ j, (r j)⁻¹) ∉ f.range := by
  let R := k[X]
  let C := integralClosure R F
  obtain ⟨Q, hQ, hUnder, -, hDvr, f, hf, hMap⟩ := exists_normalized_polynomial_place (F := F) a
  letI : Q.IsPrime := hQ
  let A := Localization.AtPrime Q
  let m := algebraMap R C
  let j := algebraMap C A
  let ρ := IsLocalRing.residue A
  letI : Algebra k A := (j.comp (m.comp (algebraMap k R))).toAlgebra
  let D := j (m den)
  have hF (P : R) : f (j (m P)) = algebraMap R F P :=
    (hMap _).trans (IsScalarTower.algebraMap_apply R C F P).symm
  have hEval (P : R) : ρ (j (m P)) = algebraMap k (IsLocalRing.ResidueField A) (P.eval a) :=
    normalized_polynomial_place_residue_eval a Q hUnder P
  have hDenR : ρ D ≠ 0 := by
    change ρ (j (m den)) ≠ 0
    rw [hEval]
    exact (map_ne_zero_iff _ (algebraMap k (IsLocalRing.ResidueField A)).injective).mpr hDen
  obtain ⟨d, hd⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit D).mp hDenR
  have hDenMap : f D = algebraMap R F den := hF den
  have hDenF : algebraMap R F den ≠ 0 := by
    rw [← hDenMap, ← hd]
    exact (d.map f.toMonoidHom).ne_zero
  have hIntegral (e : E) : IsIntegral R (algebraMap R F den * r e) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    have hSquare : (algebraMap R F den * r e) ^ 2 = algebraMap R F (den * num e) := by
      have hSq' : r e ^ 2 = algebraMap R F (num e) / algebraMap R F den := hSq e
      rw [mul_pow, hSq', map_mul]
      field_simp [hDenF]
      ring
    rw [hSquare]
    exact isIntegral_algebraMap
  let b (e : E) : C := ⟨algebraMap R F den * r e, hIntegral e⟩
  let s (e : E) : A := (↑d⁻¹ : A) * j (b e)
  have hDb : f (d : A) = algebraMap R F den := by rw [hd]; exact hF den
  have hs (e : E) : f (s e) = r e := by
    change f ((↑d⁻¹ : A) * j (b e)) = r e
    rw [map_mul, map_units_inv f, hDb, hMap]
    change (algebraMap R F den)⁻¹ * (algebraMap R F den * r e) = r e
    rw [← mul_assoc, inv_mul_cancel₀ hDenF, one_mul]
  have hRes (e : E) : ρ (s e) = 0 ↔ (num e).eval a = 0 := by
    have hLiftSq : s e ^ 2 * D = j (m (num e)) := by
      apply hf
      rw [map_mul, map_pow, hs, hF (num e), hDenMap, hSq e,
        div_mul_cancel₀ _ hDenF]
    have hR := congrArg ρ hLiftSq
    rw [map_mul, map_pow, hEval (num e)] at hR
    constructor
    · intro he
      rw [he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hR
      exact (map_eq_zero_iff _ (algebraMap k (IsLocalRing.ResidueField A)).injective).mp hR.symm
    · intro he
      rw [he, map_zero] at hR
      exact pow_eq_zero ((mul_eq_zero.mp hR).resolve_right hDenR)
  have hZ := (hRes i).mpr hZero
  have hO (e : E) (he : e ≠ i) : ρ (s e) ≠ 0 := fun hz => hOther e he ((hRes e).mp hz)
  have hPole := signed_reciprocal_sum_not_regular_of_unique_zero f hf s i (hs i ▸ hr) hZ hO
  have hSum : (∑ e, (f (s e))⁻¹) = ∑ e, (r e)⁻¹ :=
    Finset.sum_congr rfl (fun e _ => congrArg Inv.inv (hs e))
  refine ⟨Q, hQ, hUnder, hDvr, f, s, hf, hMap, hs, ?_, ?_, hSum ▸ hPole⟩
  · intro he
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit (s i)).mpr he) hZ
  · exact fun e he => (IsLocalRing.residue_ne_zero_iff_isUnit (s e)).mp (hO e he)

end SaariVerification
