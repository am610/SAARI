import SaariVerification.FiniteAlternatingPathInfinityZero
import SaariVerification.NormalizedPolynomialTransverse
import SaariVerification.TransverseLogLaurentExpansion
import SaariVerification.RationalFunctionFieldFinite

/-!
The inverse of the affine parameter selects a normalized finite place.
Transporting the differential system through this place gives the
Laurent contradiction.
-/

namespace SaariVerification

open Polynomial LaurentTermAt
open scoped LaurentSeries

noncomputable section

universe u

private theorem laurent_algebraMap_single {k K : Type*} [Field k] [Field K] [Algebra k K] (b : k) :
    algebraMap k K⸨X⸩ b = HahnSeries.single (0 : ℤ) (algebraMap k K b) := by
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

set_option maxHeartbeats 1200000 in
private theorem critical_path_false_of_laurent_pole {k F K : Type*}
    [Field k] [Field F] [Field K] [CharZero K] [Algebra k F] [Algebra k K]
    (D : Derivation k F F)
    (p q h a d c u v w : F) (gap shift slope : k)
    (hGap : gap ≠ 0) (hSlope : slope ≠ 0)
    (hRate : D p = algebraMap k F slope)
    (hConst : h = algebraMap k F gap)
    (hShift : q - p = algebraMap k F shift)
    (hU : u ≠ 0) (hV : v ≠ 0) (hW : w ≠ 0) (hSum : a + c ≠ 0)
    (hSqU : u ^ 2 = p * a) (hSqV : v ^ 2 = h * d) (hSqW : w ^ 2 = q * c)
    (hPotential : u⁻¹ + v⁻¹ + w⁻¹ = 0)
    (hForceA : D (D a) = -h * (v⁻¹) ^ 3)
    (hForceC : D (D c) = h * (v⁻¹) ^ 3)
    (hForceD : D (D d) = -p * (u⁻¹) ^ 3 + q * (w⁻¹) ^ 3)
    (g : F →ₐ[k] K⸨X⸩) (G : K⸨X⸩)
    (hgD : ∀ y, pathLaurentDerivative G (g y) = g (D y))
    (hPole : (g p).order < 0) : False := by
  have hgGround (b : k) : g (algebraMap k F b) = HahnSeries.single (0 : ℤ) (algebraMap k K b) :=
    (g.commutes b).trans (laurent_algebraMap_single b)
  have hDp : D p ≠ 0 := by
    rw [hRate]
    exact (map_ne_zero_iff _ (algebraMap k F).injective).mpr hSlope
  have hp : p ≠ 0 := by
    intro hz
    exact hDp (hz ▸ D.map_zero)
  let N := -(g p).order
  have hN : 0 < N := by omega
  let P := (g p).leadingCoeff
  let γ := G.leadingCoeff
  have hP : P ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero_iff g g.injective).mpr hp)
  have hγ : γ ≠ 0 := by
    apply HahnSeries.leadingCoeff_ne_iff.mpr
    intro hzG
    have h := hgD p
    rw [hzG, scaledLaurentEuler_apply, zero_mul] at h
    exact ((map_ne_zero_iff g g.injective).mpr hDp) h.symm
  have hpTerm : LaurentTermAt (g p) (-N) P := by
    simpa only [N, neg_neg] using of_series (g p)
  have hDerivative := hpTerm.derivative (of_series G)
  rw [hgD, hRate, hgGround] at hDerivative
  have hSlopeK : algebraMap k K slope ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hSlope
  have hOrder := (hDerivative.compare (const (algebraMap k K slope))
      (mul_ne_zero hγ (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hP)) hSlopeK).1
  have hGTerm : LaurentTermAt G N γ := by
    have h := of_series G
    rwa [show G.order = N by omega] at h
  have hqShift : g q - g p = HahnSeries.single (0 : ℤ) (algebraMap k K shift) := by
    rw [← map_sub, hShift, hgGround]
  have hqTerm :
      LaurentTermAt (g q) (-N) P := by
    have hh := hpTerm.add ((const (algebraMap k K shift)).earlier (show -N < 0 by omega))
    rw [add_zero, ← hqShift] at hh
    simpa only [add_comm (g p), sub_add_cancel] using hh
  let S : CriticalPathLaurentData K :=
    { factor := G, p := g p, q := g q, h := g h, a := g a, d := g d, c := g c
      u := g u, v := g v, w := g w, N := N, γ := γ, P := P, H := algebraMap k K gap
      positive := hN, factor_ne := hγ, pole_ne := hP
      gap_ne := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hGap
      factor_term := hGTerm, p_term := hpTerm, q_term := hqTerm
      h_const := by rw [hConst, hgGround]
      parameter_difference := ⟨_, hqShift⟩
      u_ne := (map_ne_zero_iff g g.injective).mpr hU, v_ne := (map_ne_zero_iff g g.injective).mpr hV, w_ne := (map_ne_zero_iff g g.injective).mpr hW
      end_sum_ne := by rw [← map_add]; exact (map_ne_zero_iff g g.injective).mpr hSum
      u_square := by rw [← map_pow, hSqU, map_mul]
      v_square := by rw [← map_pow, hSqV, map_mul]
      w_square := by rw [← map_pow, hSqW, map_mul]
      potential := by rw [← map_inv₀, ← map_inv₀, ← map_inv₀, ← map_add, ← map_add, hPotential, map_zero]
      force_a := by rw [hgD, hgD, hForceA, map_mul, map_neg, map_pow, map_inv₀]
      force_c := by rw [hgD, hgD, hForceC, map_mul, map_pow, map_inv₀]
      force_d := by rw [hgD, hgD, hForceD, map_add, map_mul, map_mul, map_neg,
        map_pow, map_pow, map_inv₀, map_inv₀] }
  exact S.impossible


set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 1800000 in
/-- A nonconstant parameter has a pole on a normalized curve chart
where the derivation becomes a Laurent series times the Euler derivation. -/
theorem with_laurent_chart_at_parameter_pole {k R F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [Field F] [Algebra k F]
    [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (hDim : Algebra.trdeg k F ≤ 1) (D : Derivation k F F)
    (p : F) (hDp : D p ≠ 0) {target : Prop}
    (atPole : ∀ (K : Type u) [Field K] [CharZero K] [Algebra k K]
      (g : F →ₐ[k] K⸨X⸩) (G : K⸨X⸩),
      (∀ y, pathLaurentDerivative G (g y) = g (D y)) → (g p).order < 0 → target) :
    target := by
  have hp : p ≠ 0 := by
    intro hz
    exact hDp (hz ▸ D.map_zero)
  let x := p⁻¹
  have hDx : D x ≠ 0 := by
    dsimp only [x]
    rw [D.leibniz_inv]
    exact smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hp))) hDp
  let E : Derivation k F F := (D x)⁻¹ • D
  have hEx : E x = 1 := inv_mul_cancel₀ hDx
  let e : k[X] →ₐ[k] F := aeval x
  have he : Function.Injective e := aeval_injective_of_nonconstant_derivative D x hDx
  letI : Algebra k[X] F := e.toAlgebra
  letI : IsScalarTower k k[X] F := IsScalarTower.of_algHom e
  let er : RatFunc k →ₐ[k] F := IsFractionRing.liftAlgHom he
  letI : Algebra (RatFunc k) F := er.toAlgebra
  letI : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algHom er
  letI : IsScalarTower k[X] (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun b =>
    (IsFractionRing.lift_algebraMap (K := RatFunc k) he b).symm
  letI : FiniteDimensional (RatFunc k) F :=
    finiteDimensional_over_rational_of_affine_function_field (B := R) hDim
  have hX : algebraMap k[X] F X = x := aeval_X x
  obtain ⟨Q, hQ, hUnder, _, hDvr, f, hf, hfMap⟩ :=
    exists_normalized_polynomial_place (F := F) (0 : k)
  letI : Q.IsPrime := hQ
  let A := Localization.AtPrime Q
  let C := integralClosure k[X] F
  let m := algebraMap k[X] C
  let j := algebraMap C A
  letI : IsDiscreteValuationRing A := hDvr
  obtain ⟨z, hz, t, _, speed, hTrans⟩ :=
    normalized_polynomial_place_transverse_scaling E (hX.symm ▸ hEx) 0 Q hUnder f hf hfMap
  letI : Algebra k A := (j.comp (m.comp (algebraMap k k[X]))).toAlgebra
  letI : Algebra A F := f.toAlgebra
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  letI : IsFractionRing A F := fractionField_of_prime_localization Q f hfMap
  have hMap (b : k[X]) : f (j (m b)) = algebraMap k[X] F b :=
    (hfMap _).trans (IsScalarTower.algebraMap_apply k[X] C F b).symm
  letI : @IsScalarTower k A F Algebra.toSMul Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq fun b =>
    ((hMap (algebraMap k k[X] b)).trans (IsScalarTower.algebraMap_apply k k[X] F b).symm).symm
  obtain ⟨chart, g, φ, _, _, _, hgE, hgRegular⟩ :=
    exists_transverse_laurent_coefficient_field (A := A) E hDim hz t speed hTrans
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let G := g (D x) * φ
  have hgD (y : F) : pathLaurentDerivative G (g y) = g (D y) := by
    have hy : D y = D x * E y := by
      change D y = D x * ((D x)⁻¹ * D y)
      rw [← mul_assoc, mul_inv_cancel₀ hDx, one_mul]
    have heuler (s : K⸨X⸩) :
        laurentEulerWithCoefficients (0 : Derivation k K K) s =
        laurentEulerWithCoefficients (0 : Derivation K K K) s := by
      apply HahnSeries.ext
      funext n
      simp only [laurentEulerWithCoefficients_coeff, Derivation.zero_apply]
    rw [hy, map_mul, hgE, heuler, scaledLaurentEuler_apply, ← mul_assoc]
  have hLift : f (j (m X)) = x := (hMap X).trans hX
  have hNonunit : ¬ IsUnit (j (m X)) := by
    have hz0 : IsLocalRing.residue A (j (m X)) = algebraMap k K ((X : k[X]).eval 0) :=
      normalized_polynomial_place_residue_eval (0 : k) Q hUnder X
    rw [eval_X, map_zero] at hz0
    intro hunit
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit hz0
  have hPole : (g p).order < 0 := by
    apply lt_of_not_ge
    intro hpReg
    obtain ⟨b, hb⟩ := (hgRegular p).mp hpReg
    apply hNonunit
    have hMul : j (m X) * b = 1 := by
      apply hf
      rw [map_mul, map_one]
      change f (j (m X)) * algebraMap A F b = 1
      rw [hLift, hb]
      exact inv_mul_cancel₀ hp
    exact ⟨⟨j (m X), b, hMul, (mul_comm b (j (m X))).trans hMul⟩, rfl⟩
  exact atPole K g G hgD hPole

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 1800000 in
/-- The critical path system with nonzero end sum is impossible over a
curve function field when the affine rate and gaps are in the ground field. -/
theorem finite_alternating_path_critical_residue_curve_impossible {k R F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [Field F] [Algebra k F]
    [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (hDim : Algebra.trdeg k F ≤ 1) (D : Derivation k F F)
    (p q h a d c u v w : F) (gap shift slope : k)
    (hGap : gap ≠ 0) (hSlope : slope ≠ 0)
    (hRate : D p = algebraMap k F slope)
    (hConst : h = algebraMap k F gap)
    (hShift : q - p = algebraMap k F shift)
    (hU : u ≠ 0) (hV : v ≠ 0) (hW : w ≠ 0) (hSum : a + c ≠ 0)
    (hSqU : u ^ 2 = p * a) (hSqV : v ^ 2 = h * d) (hSqW : w ^ 2 = q * c)
    (hPotential : u⁻¹ + v⁻¹ + w⁻¹ = 0)
    (hForceA : D (D a) = -h * (v⁻¹) ^ 3)
    (hForceC : D (D c) = h * (v⁻¹) ^ 3)
    (hForceD : D (D d) = -p * (u⁻¹) ^ 3 + q * (w⁻¹) ^ 3) : False := by
  have hDp : D p ≠ 0 := by
    rw [hRate]
    exact (map_ne_zero_iff _ (algebraMap k F).injective).mpr hSlope
  refine with_laurent_chart_at_parameter_pole (R := R) hDim D p hDp ?_
  intro K _ _ _ g G hgD hPole
  exact critical_path_false_of_laurent_pole D p q h a d c u v w gap shift slope hGap hSlope
    hRate hConst hShift hU hV hW hSum hSqU hSqV hSqW hPotential hForceA hForceC hForceD
    g G hgD hPole

end

end SaariVerification
