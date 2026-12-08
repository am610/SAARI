import SaariVerification.AdjacentExteriorRootConstraint
import SaariVerification.AdjacentHigherPole
import SaariVerification.NormalizedPolynomialTransverse

/-!
The higher-order force identity forces all exterior affine roots
to occur among the roots of the leading squared length.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

private theorem derivation_map_polynomial_of_parameter_one {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F]
    (D : Derivation k F F) (hX : D (algebraMap k[X] F X) = 1) (p : k[X]) :
    D (algebraMap k[X] F p) = algebraMap k[X] F p.derivative := by
  let f := algebraMap k[X] F
  have hMono (n : ℕ) (c : k) :
      f (monomial n c) = algebraMap k F c * f X ^ n := by
    rw [← C_mul_X_pow_eq_monomial, map_mul f, map_pow f]
    exact congrArg (fun x => x * f X ^ n) (IsScalarTower.algebraMap_apply k k[X] F c).symm
  change D (f p) = f p.derivative
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, derivative_add, hp, hq]
  | monomial n c =>
    suffices h : D (f X) = 1 by
      simp only [hMono, derivative_monomial, D.leibniz, D.leibniz_pow, D.map_algebraMap,
        h, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_zero, add_zero, mul_one]
      ring
    exact hX

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2400000 in
/-- At a value where the leading squared length is nonzero, the
    higher-order Newtonian identity excludes zeros of every exterior
    affine factor. The result works over a finite extension of the
    rational parameter field carrying the signed lengths. -/
theorem adjacent_exterior_affine_roots_in_leading_square {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    [Algebra k[X] F] [IsScalarTower k k[X] F]
    [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] (D : Derivation k F F)
    (hX : D (algebraMap k[X] F X) = 1) (a : k)
    (h l x y B s t : k[X]) (hx : ∃ u v : k, x = C u * X + C v)
    (hy : ∃ u v : k, y = C u * X + C v)
    (hB₁ : B = h * s) (hB₂ : B = l * t) (hBa : B.eval a ≠ 0)
    (I U e : k) (hI₀ : I ≠ 0) (hInertia : 3 * x * y - h * y - l * x - h * l = C (4 * I))
    (β : F) (hβ : β ^ 2 = algebraMap k[X] F B) (r : Fin 4 → F) (hr : ∀ i, r i ≠ 0)
    (hSq : ∀ i, r i ^ 2 =
      algebraMap k[X] F ((![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → k[X]) i)) :
    let T := algebraMap k[X] F (h * l)
    let P := -2 * β ^ 3 * (algebraMap k F U - ∑ i, (r i)⁻¹)
    D (D (D P)) * β ^ 5 =
      algebraMap k F e * (4 * D T * β ^ 2 - 3 * T * D (β ^ 2)) →
    x.eval a ≠ 0 ∧ y.eval a ≠ 0 ∧ (x - h).eval a ≠ 0 ∧ (y - l).eval a ≠ 0 := by
  intro T P hIdentity
  let R := k[X]
  let C₀ := integralClosure R F
  obtain ⟨p, hp, hUnder, _, hDvr, f, hf, hLift⟩ :=
    exists_normalized_polynomial_place (F := F) a
  letI : p.IsPrime := hp
  let A := Localization.AtPrime p
  letI : IsDiscreteValuationRing A := hDvr
  let j := algebraMap C₀ A
  let m := algebraMap R C₀
  let M := j.comp m
  let ρ := IsLocalRing.residue A
  let kA : Algebra k A := (M.comp (algebraMap k R)).toAlgebra
  letI : Algebra k A := kA
  letI : IsFractionRing C₀ F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  have hFraction : letI : Algebra A F := f.toAlgebra; IsFractionRing A F :=
    fractionField_of_prime_localization p f hLift
  have hMap (p : R) : f (M p) = algebraMap R F p :=
    (hLift (m p)).trans (IsScalarTower.algebraMap_apply R C₀ F p).symm
  have hConst (t : k) : f (algebraMap k A t) = algebraMap k F t :=
    (hMap (algebraMap k R t)).trans (IsScalarTower.algebraMap_apply k R F t).symm
  have hEval (p₀ : R) : ρ (M p₀) = algebraMap k (IsLocalRing.ResidueField A) (p₀.eval a) :=
    normalized_polynomial_place_residue_eval a p hUnder p₀
  obtain ⟨z, hz, n, hRegular, c, hc⟩ :=
    normalized_polynomial_place_transverse_scaling (k := k) (F := F) D hX a p hUnder f hf hLift
  have hβInt : IsIntegral R β := IsIntegral.of_pow (n := 2) (by decide)
    (hβ.symm ▸ isIntegral_algebraMap)
  let βA := j (⟨β, hβInt⟩ : C₀)
  have hβA : f βA = β := hLift _
  have hBSq : βA ^ 2 = M B := by
    apply hf
    rw [map_pow f, hβA, hMap, hβ]
  have hβNZ : ρ βA ≠ 0 := by
    intro hZero
    have hZero' : ρ βA = 0 := hZero
    have hSquare := congrArg ρ hBSq
    rw [map_pow ρ, hZero', zero_pow (by decide : 2 ≠ 0), hEval] at hSquare
    exact (map_ne_zero_iff _ (algebraMap k (IsLocalRing.ResidueField A)).injective).mpr hBa
      hSquare.symm
  have hβUnit : IsUnit βA := (IsLocalRing.residue_ne_zero_iff_isUnit βA).mp hβNZ
  have hLiftSq (i : Fin 4) : IsIntegral R (r i) := IsIntegral.of_pow (n := 2) (by decide)
    ((hSq i).symm ▸ isIntegral_algebraMap)
  let rA (i : Fin 4) := j (⟨r i, hLiftSq i⟩ : C₀)
  have hrA (i : Fin 4) : f (rA i) = r i := hLift _
  have hrNZ (i : Fin 4) : rA i ≠ 0 := by
    intro h
    exact hr i ((hrA i).symm.trans (by rw [h, map_zero]))
  have hBUnit : IsUnit (M B) := hBSq ▸ hβUnit.pow 2
  have hh : IsUnit (M h) := by
    rw [hB₁, map_mul M] at hBUnit
    exact isUnit_of_dvd_unit (dvd_mul_right _ _) hBUnit
  have hl : IsUnit (M l) := by
    rw [hB₂, map_mul M] at hBUnit
    exact isUnit_of_dvd_unit (dvd_mul_right _ _) hBUnit
  have hSquares (i : Fin 4) : rA i ^ 2 =
      (![ -(M h * M l), M x * M y, (M x - M h) * M y, M x * (M y - M l)] : Fin 4 → A) i := by
    apply hf
    rw [map_pow f, hrA, hSq]
    fin_cases i <;> simp [map_mul, map_sub, map_neg, hMap]
    all_goals rfl
  have hPolynomial (p₀ : R) : algebraMap R F p₀ ∈ Set.range (f : Localization.AtPrime p → F) :=
    ⟨M p₀, hMap p₀⟩
  have hDPolynomial (p₀ : R) :
      D (algebraMap R F p₀) ∈ Set.range (f : Localization.AtPrime p → F) := by
    rw [derivation_map_polynomial_of_parameter_one D hX]
    exact hPolynomial _
  have hReg (b : A) : f z ^ n * D (f b) ∈ Set.range (f : Localization.AtPrime p → F) :=
    hRegular b
  have hTrans : f z ^ n * D (f z) = f (c : A) := hc
  have hβU : f (hβUnit.unit : A) = β := (congrArg f hβUnit.unit_spec).trans hβA
  let Acomm : CommRing A := inferInstance
  let Adomain : IsDomain A := inferInstance
  let Advr : IsDiscreteValuationRing A := hDvr
  have hV : (∑ i, (r i)⁻¹) ∈ Set.range (f : Localization.AtPrime p → F) := by
    refine @adjacent_higher_exterior_regular_of_place_map k A F
      ‹Field k› ‹CharZero k› Acomm Adomain Advr kA ‹Field F› ‹Algebra k F›
      f hConst hFraction D z hz n hReg c hTrans hβUnit.unit (algebraMap k F U)
      (∑ i, (r i)⁻¹) T (algebraMap k F e)
      ⟨algebraMap k A U, hConst U⟩ (hPolynomial _) (hDPolynomial _) ?_
      ⟨algebraMap k A e, hConst e⟩ ?_
    · change D (f (hβUnit.unit : A) ^ 2) ∈ Set.range (f : Localization.AtPrime p → F)
      rw [hβU, hβ]
      exact hDPolynomial B
    · change D (D (D (-2 * f (hβUnit.unit : A) ^ 3 *
          (algebraMap k F U - ∑ i, (r i)⁻¹)))) * f (hβUnit.unit : A) ^ 5 =
        algebraMap k F e * (4 * D T * f (hβUnit.unit : A) ^ 2 -
          3 * T * D (f (hβUnit.unit : A) ^ 2))
      rw [hβU]
      exact hIdentity
  have hLocalInertia : 3 * M x * M y - M h * M y - M l * M x - M h * M l =
      4 * algebraMap k A I := by
    have hC (t : k) : M (C t) = algebraMap k A t := rfl
    simpa only [map_mul, map_sub, map_ofNat, hC] using congrArg M hInertia
  have hConstN : ρ (4 * algebraMap k A I) ≠ 0 := by
    have hun : IsUnit (4 * I) := isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hI₀)
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    simpa only [map_mul, map_ofNat] using hun.map (algebraMap k A)
  have hAssoc (hx₀ : ρ (M x) = 0) (hy₀ : ρ (M y) = 0) : Associated (M x) (M y) := by
    obtain ⟨a, b, ha⟩ := hx
    obtain ⟨c, d, hc⟩ := hy
    have hNonzero : M x * M y ≠ 0 := by
      have hSq₁ : rA 1 ^ 2 = M x * M y := hSquares 1
      rw [← hSq₁]
      exact pow_ne_zero _ (hrNZ 1)
    apply associated_of_affine_common_residue_zero (k := k) (A := A) (M X)
      (M x) (M y) a b c d _ _ (fun h => hNonzero (by rw [h, zero_mul]))
      (fun h => hNonzero (by rw [h, mul_zero])) hx₀ hy₀
    · rw [ha, map_add M, map_mul M]
      rfl
    · rw [hc, map_add M, map_mul M]
      rfl
  have hSum : (∑ i, (f (rA i))⁻¹) ∈ f.range := by
    change (∑ i, (f (rA i))⁻¹) ∈ Set.range (f : Localization.AtPrime p → F)
    simpa only [hrA] using hV
  have hRoots : ρ (M x) ≠ 0 ∧ ρ (M y) ≠ 0 ∧ ρ (M x - M h) ≠ 0 ∧ ρ (M y - M l) ≠ 0 := by
    refine @adjacent_exterior_residue_nonzero_of_regular_reciprocals A F Acomm Adomain Advr ‹Field F›
      f hf z hz (M h) (M l) (M x) (M y) (algebraMap k A I) rA hrNZ (hSquares 0) (hSquares 1)
      (hSquares 2) (hSquares 3) hh hl hLocalInertia hConstN hAssoc ?_
    exact hSum
  obtain ⟨hx', hy', hxh', hyl'⟩ := hRoots
  have hXH : ρ (M (x - h)) ≠ 0 := by simpa only [map_sub M] using hxh'
  have hYL : ρ (M (y - l)) ≠ 0 := by simpa only [map_sub M] using hyl'
  exact ⟨fun h => hx' (by rw [hEval, h, map_zero]), fun h => hy' (by rw [hEval, h, map_zero]),
    fun h => hXH (by rw [hEval, h, map_zero]), fun h => hYL (by rw [hEval, h, map_zero])⟩

end SaariVerification
