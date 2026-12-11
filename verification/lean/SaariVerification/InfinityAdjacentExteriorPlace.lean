import SaariVerification.InfinityAdjacentExteriorPole
import SaariVerification.NormalizedPolynomialTransverse

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- A transverse coefficient place at the paired exterior zero, with a
unit interior length and a polar exterior reciprocal sum. -/
def InfinityAdjacentExteriorPlaceExists {k F : Type*}
    [Field k] [Field F] [Algebra k F] [Algebra k[X] F]
    (D : Derivation k F F) (c : k) (β : F) (r : Fin 4 → F) : Prop :=
    let R := k[X]
    let C₀ := integralClosure R F
    ∃ (p : Ideal C₀) (_hp : p.IsPrime),
      p.under R = RingHom.ker (evalRingHom (-c)) ∧ IsDiscreteValuationRing (Localization.AtPrime p) ∧
      let A := Localization.AtPrime p
      ∃ f : A →+* F, Function.Injective f ∧
        (letI : Algebra A F := f.toAlgebra; IsFractionRing A F) ∧
        (∀ v : C₀, f (algebraMap C₀ A v) = algebraMap C₀ F v) ∧
        (∃ u : Aˣ, f (u : A) = β) ∧ (∑ i, (r i)⁻¹) ∉ f.range ∧
        ∃ (z : A) (m : ℕ) (v : Aˣ), Irreducible z ∧
          (∀ b : A, f z ^ m * D (f b) ∈ f.range) ∧ f z ^ m * D (f z) = f (v : A)

set_option synthInstance.maxHeartbeats 280000 in
set_option maxRecDepth 4100 in
set_option maxHeartbeats 13700000 in
/-- In the nonconstant affine four-pole shape, a normalized place
above the exterior zero has a transverse parameter derivative and a
pole in the exterior reciprocal sum. The common interior root is a unit. -/
theorem infinity_adjacent_affine_exterior_place {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    [Algebra k[X] F] [IsScalarTower k k[X] F] [Algebra (RatFunc k) F]
    [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    (D : Derivation k F F) (hD : D (algebraMap k[X] F X) = 1)
    (c l : k) (hc : c ≠ 0) (hl : l ≠ 0) (x y B : k[X])
    (hX : 3 * x - X = C c) (hY : (3 * y - C l) * C c = 4 * X * C l)
    (hB : B.eval (-c) ≠ 0) (β : F) (hβ : β ^ 2 = algebraMap k[X] F B)
    (r : Fin 4 → F) (hr : ∀ i, r i ≠ 0)
    (hSq : ∀ i, r i ^ 2 = algebraMap k[X] F
      ((![ -(X * C l), x * y, (x - X) * y, x * (y - C l)] : Fin 4 → k[X]) i)) :
    InfinityAdjacentExteriorPlaceExists D c β r := by
  let R := k[X]
  let C₀ := integralClosure R F
  obtain ⟨p, hp, hUnder, _, hDvr, f, hf, hLift⟩ := exists_normalized_polynomial_place (F := F) (-c)
  letI : p.IsPrime := hp
  let A := Localization.AtPrime p
  letI : IsDiscreteValuationRing A := hDvr
  let j := algebraMap C₀ A
  let M := j.comp (algebraMap R C₀)
  let ρ := IsLocalRing.residue A
  letI : Algebra k A := (M.comp (algebraMap k R)).toAlgebra
  letI : IsFractionRing C₀ F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  have hFraction : letI : Algebra A F := f.toAlgebra; IsFractionRing A F :=
    fractionField_of_prime_localization p f hLift
  have hMap (a : R) : f (M a) = algebraMap R F a :=
    (hLift (algebraMap R C₀ a)).trans (IsScalarTower.algebraMap_apply R C₀ F a).symm
  have hEval (a : R) : ρ (M a) = algebraMap k (IsLocalRing.ResidueField A) (a.eval (-c)) :=
    normalized_polynomial_place_residue_eval (-c) p hUnder a
  have hUnit (a : R) (ha : a.eval (-c) ≠ 0) : IsUnit (M a) := by
    have h : ρ (M a) ≠ 0 := by
      rw [hEval]
      exact (map_ne_zero_iff _ (algebraMap k (IsLocalRing.ResidueField A)).injective).mpr ha
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (M a)).mp h
  obtain ⟨z, hz, m, hRegular, v, hv⟩ :=
    normalized_polynomial_place_transverse_scaling D hD (-c) p hUnder f hf hLift
  have hβInt : IsIntegral R β := IsIntegral.of_pow (n := 2) (by decide)
    (hβ.symm ▸ isIntegral_algebraMap)
  let βA := j (⟨β, hβInt⟩ : C₀)
  have hβA : f βA = β := hLift _
  have hBSq : βA ^ 2 = M B := by
    apply hf
    rw [map_pow f, hβA, hMap, hβ]
  have hβUnit : IsUnit βA := by
    have h : ρ βA ≠ 0 := by
      intro hZero
      have he := congrArg ρ hBSq
      rw [map_pow, hZero, zero_pow (by decide : 2 ≠ 0)] at he
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hUnit B hB)) he.symm
    exact (IsLocalRing.residue_ne_zero_iff_isUnit βA).mp h
  have hLiftSq (i : Fin 4) : IsIntegral R (r i) := IsIntegral.of_pow (n := 2) (by decide)
    ((hSq i).symm ▸ isIntegral_algebraMap)
  let rA (i : Fin 4) := j (⟨r i, hLiftSq i⟩ : C₀)
  have hrA (i : Fin 4) : f (rA i) = r i := hLift _
  have hrNZ (i : Fin 4) : rA i ≠ 0 := by
    intro h
    exact hr i ((hrA i).symm.trans (by rw [h, map_zero]))
  have hSquares (i : Fin 4) : rA i ^ 2 =
      (![ -(M X * M (C l)), M x * M y, (M x - M X) * M y, M x * (M y - M (C l))] : Fin 4 → A) i := by
    apply hf
    rw [map_pow f, hrA, hSq]
    fin_cases i <;> simp [map_mul, map_sub, map_neg, hMap]
    all_goals ring
  have hX' : 3 * M x - M X = M (C c) := by
    simpa only [map_sub, map_mul, map_ofNat] using congrArg M hX
  have hY' : (3 * M y - M (C l)) * M (C c) = 4 * M X * M (C l) := by
    simpa only [map_sub, map_mul, map_ofNat] using congrArg M hY
  have hRoot : ρ (M X) = -ρ (M (C c)) := by
    rw [hEval, hEval, eval_X, eval_C, map_neg]
  have hPole := infinity_adjacent_exterior_reciprocals_not_regular (k := k) f hf hz (M X) (M (C l))
    (M x) (M y) (M (C c)) (hUnit (C c) (by simpa using hc)) (hUnit (C l) (by simpa using hl))
    hX' hY' hRoot rA hrNZ hSquares
  have hSum : (∑ i, (f (rA i))⁻¹) = ∑ i, (r i)⁻¹ :=
    Finset.sum_congr rfl (fun i _ => congrArg Inv.inv (hrA i))
  rw [hSum] at hPole
  exact ⟨p, hp, hUnder, hDvr, f, hf, hFraction, hLift,
    ⟨hβUnit.unit, (congrArg f hβUnit.unit_spec).trans hβA⟩, hPole, z, m, v, hz, hRegular, hv⟩

end SaariVerification
