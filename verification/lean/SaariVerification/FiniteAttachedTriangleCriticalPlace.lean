import SaariVerification.FiniteAttachedTriangleCriticalCorrection
import SaariVerification.FiniteAlternatingPathInfinityPlace
import SaariVerification.FiniteCurveConstantExtension

/-!
The critical attached triangle over a residue curve embeds into its
Laurent field at a pole of the affine coordinate.
-/

namespace SaariVerification

open LaurentTermAt
open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

noncomputable section

universe u

set_option maxHeartbeats 4300000 in
private theorem critical_attached_impossible_at_pole {k F K : Type*}
    [Field k] [Field F] [Field K] [CharZero K] [Algebra k F] [Algebra k K]
    (D : Derivation k F F) (p q a b z u v σ τ : F) (slope sum gap : k)
    (hSlope : slope ≠ 0) (hGap : gap ≠ 0)
    (hRate : D p = algebraMap k F slope) (hSum : q + p = algebraMap k F sum)
    (hU : u ≠ 0) (hV : v ≠ 0) (hDiagonal : σ ≠ 0) (hTau : τ ≠ 0)
    (hSqU : u ^ 2 = p * a) (hSqV : v ^ 2 = q * b)
    (hSqDiag : σ ^ 2 = (q - p) * (b - a))
    (hSqAttach : τ ^ 2 = algebraMap k F gap * z)
    (hPot : u⁻¹ + v⁻¹ + σ⁻¹ + τ⁻¹ = 0)
    (hForceA : D (D a) = -algebraMap k F gap * τ⁻¹ ^ 3)
    (hForceB : D (D b) = -algebraMap k F gap * τ⁻¹ ^ 3)
    (hForceZ : D (D z) = -p * u⁻¹ ^ 3 - q * v⁻¹ ^ 3)
    (g : F →ₐ[k] K⸨X⸩) (G : K⸨X⸩)
    (hgD : ∀ y, pathLaurentDerivative G (g y) = g (D y)) (hPole : (g p).order < 0) : False := by
  have ground (a : k) : g (algebraMap k F a) = algebraMap K K⸨X⸩ (algebraMap k K a) := by
    rw [g.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  have hp : g p ≠ 0 := by
    intro he
    rw [he, HahnSeries.order_zero] at hPole
    omega
  let N := -(g p).order
  let P := (g p).leadingCoeff
  let W := algebraMap k K gap
  have hN : 0 < N := by omega
  have hP : P ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hp
  have hW : W ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hGap
  have hSlopeK : algebraMap k K slope ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hSlope
  have hpTerm : LaurentTermAt (g p) (-N) P := by simpa only [N, neg_neg] using of_series (g p)
  have hConst (a : K) : LaurentTermAt (algebraMap K K⸨X⸩ a) 0 a := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact const a
  have hT := hpTerm.derivative (of_series G)
  rw [hgD, hRate, ground] at hT
  have hG : G.leadingCoeff ≠ 0 := by
    apply HahnSeries.leadingCoeff_ne_iff.mpr
    intro he
    have h := hgD p
    rw [he, scaledLaurentEuler_apply, zero_mul, hRate, ground] at h
    exact ((map_ne_zero (algebraMap K K⸨X⸩)).mpr hSlopeK) h.symm
  have hSize := (hT.compare (hConst (algebraMap k K slope))
    (mul_ne_zero hG (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hP)) hSlopeK).1
  have hGTerm : LaurentTermAt G N G.leadingCoeff := by
    have h := of_series G
    rwa [show G.order = N by omega] at h
  have hSumSeries : g q + g p = algebraMap K K⸨X⸩ (algebraMap k K sum) := by
    rw [← map_add, hSum, ground]
  have hqTerm : LaurentTermAt (g q) (-N) (-P) := by
    have h := ((hConst (algebraMap k K sum)).earlier (show -N < 0 by omega)).sub hpTerm
    rw [zero_sub, ← hSumSeries, add_sub_cancel_right] at h
    exact h
  have hGapTerm : LaurentTermAt (g q - g p) (-N) (-2 * P) := by
    convert hqTerm.sub hpTerm using 1
    ring
  have hDQ : D q = -D p := by
    have h := congrArg D hSum
    rw [map_add, D.map_algebraMap] at h
    exact eq_neg_of_add_eq_zero_left h
  let S : CriticalAttachedTriangleLaurentData K :=
    { factor := G, p := g p, q := g q, a := g a, b := g b, z := g z
      u := g u, v := g v, σ := g σ, τ := g τ, N := N, P := P, W := W
      positive := hN, factor_ne := hG, parameter_ne := hP, attachment_ne := hW
      factor_term := hGTerm, p_term := hpTerm, q_term := hqTerm, gap_term := hGapTerm
      gap_affine := by rw [← map_sub, hgD, hgD, map_sub, map_sub, hDQ, map_neg,
        hRate, D.map_algebraMap, neg_zero, sub_self, map_zero]
      u_ne := (map_ne_zero g).mpr hU, v_ne := (map_ne_zero g).mpr hV
      diagonal_ne := (map_ne_zero g).mpr hDiagonal, attach_ne := (map_ne_zero g).mpr hTau
      u_square := by rw [← map_pow, hSqU, map_mul]
      v_square := by rw [← map_pow, hSqV, map_mul]
      diagonal_square := by rw [← map_pow, hSqDiag, map_mul, map_sub, map_sub]
      attach_square := by rw [← map_pow, hSqAttach, map_mul, ground]
      potential := by rw [← map_inv₀, ← map_inv₀, ← map_inv₀, ← map_inv₀,
        ← map_add, ← map_add, ← map_add, hPot, map_zero]
      force_a := by rw [hgD, hgD, hForceA, map_mul, map_neg, ground, map_pow, map_inv₀]
      force_b := by rw [hgD, hgD, hForceB, map_mul, map_neg, ground, map_pow, map_inv₀]
      force_z := by rw [hgD, hgD, hForceZ, map_sub, map_mul, map_mul, map_neg, map_pow,
        map_pow, map_inv₀, map_inv₀] }
  obtain ⟨hDiff, he | he | he⟩ := S.growth_candidates
  · exact S.bounded_end_growth_false he hDiff ⟨algebraMap k K sum, hSumSeries⟩
  · exact S.linear_end_growth_false he hDiff
  · exact S.half_linear_end_growth_false he hDiff

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 5500000 in
/-- The critical attached triangle cannot occur on a residue curve
of dimension at most one over its differential constants. -/
theorem critical_attached_triangle_false_over_curve {k B F : Type u}
    [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Field F] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1)
    (p q w a b z u v σ τ : F)
    (hMove : D p ≠ 0) (hRate : D (D p) = 0) (hSum : D (q + p) = 0)
    (hW : w ≠ 0) (hConst : D w = 0)
    (hU : u ≠ 0) (hV : v ≠ 0) (hDiagonal : σ ≠ 0) (hTau : τ ≠ 0)
    (hSqU : u ^ 2 = p * a) (hSqV : v ^ 2 = q * b)
    (hSqDiag : σ ^ 2 = (q - p) * (b - a)) (hSqAttach : τ ^ 2 = w * z)
    (hPot : u⁻¹ + v⁻¹ + σ⁻¹ + τ⁻¹ = 0)
    (hForceA : D (D a) = -w * τ⁻¹ ^ 3)
    (hForceB : D (D b) = -w * τ⁻¹ ^ 3)
    (hForceZ : D (D z) = -p * u⁻¹ ^ 3 - q * v⁻¹ ^ 3) : False := by
  obtain ⟨E, hClosed, s, hs, i, δ, _, hiD, hiDim, hiConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) D hDim
  let C := derivationConstantSubfield E
  letI : IsAlgClosed C := hClosed
  let kC : k →+* C := (algebraMap k (AlgebraicClosure F)).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := kC.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  let B' := Algebra.adjoin C s
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨slope, hr⟩ := hiConst (D p) hRate
  obtain ⟨sum, hSumC⟩ := hiConst (q + p) hSum
  obtain ⟨gap, hg⟩ := hiConst w hConst
  have hSlope' : slope ≠ 0 := fun he => ((map_ne_zero i).mpr hMove)
    (by simpa only [he, map_zero] using hr.symm)
  have hGap' : gap ≠ 0 := fun he => ((map_ne_zero i).mpr hW)
    (by simpa only [he, map_zero] using hg.symm)
  have hRate' := (hiD p).trans hr.symm
  have hMove' : δ (i p) ≠ 0 := hRate'.trans_ne ((map_ne_zero _).mpr hSlope')
  refine with_laurent_chart_at_parameter_pole (R := B') hiDim δ (i p) hMove' ?_
  intro K _ _ _ f G hfD hPole
  refine critical_attached_impossible_at_pole δ (i p) (i q) (i a) (i b) (i z) (i u) (i v)
    (i σ) (i τ) slope sum gap hSlope' hGap' hRate' ?_ ((map_ne_zero i).mpr hU)
    ((map_ne_zero i).mpr hV) ((map_ne_zero i).mpr hDiagonal) ((map_ne_zero i).mpr hTau)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f G hfD hPole
  · rw [← map_add, hSumC]
  · rw [← map_pow, hSqU, map_mul]
  · rw [← map_pow, hSqV, map_mul]
  · rw [← map_pow, hSqDiag, map_mul, map_sub, map_sub]
  · rw [← map_pow, hSqAttach, map_mul, hg]
  · rw [← map_inv₀, ← map_inv₀, ← map_inv₀, ← map_inv₀, ← map_add, ← map_add, ← map_add, hPot, map_zero]
  · rw [hiD, hiD, hForceA, map_mul, map_neg, ← hg, map_pow, map_inv₀]
  · rw [hiD, hiD, hForceB, map_mul, map_neg, ← hg, map_pow, map_inv₀]
  · rw [hiD, hiD, hForceZ, map_sub, map_mul, map_mul, map_neg, map_pow, map_pow, map_inv₀, map_inv₀]

end

end SaariVerification
