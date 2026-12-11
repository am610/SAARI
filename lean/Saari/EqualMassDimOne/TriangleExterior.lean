import Saari.EqualMassDimOne.TriangleBoundary

open scoped LaurentSeries

namespace Saari.EqualMass.FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

/-- The actual conic slope, formed from the three signed exterior lengths
before any normalization of the internal reciprocal roots. -/
noncomputable def exteriorSlope (M : FiniteInertialLaurentModel K) : K :=
  let l := fun (e : Fin 6) => (M.d e).coeff 0
  (l 4 / l 5 - 1) / (l 2 / l 5 - 1)

noncomputable def inverseConicRatio (M : FiniteInertialLaurentModel K) : K :=
  (M.qP 2 - M.qP 1).coeff 0 / (M.qP 2 - M.qP 0).coeff 0

/-- The three exterior lengths of the Laurent model avoid every factor used
to strip the conic eliminants. Only the constant terms are needed here. -/
theorem exterior_boundary_ne_zero (M : FiniteInertialLaurentModel K)
    (hd2 : (M.d 2).order = 0) (hd4 : (M.d 4).order = 0) (hd5 : (M.d 5).order = 0)
    (hp01 : (M.qP 1 - M.qP 0).coeff 0 ≠ 0) (hp02 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hp12 : (M.qP 2 - M.qP 1).coeff 0 ≠ 0) (hm01 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hm02 : (M.qM 2 - M.qM 0).coeff 0 = 0) :
    triangleBoundary 1 M.inverseConicRatio (4*(1+M.inverseConicRatio)/3) M.exteriorSlope ≠ 0 := by
  let P := fun (i : Fin 4) => (M.qP i).coeff 0
  let N := fun (i : Fin 4) => (M.qM i).coeff 0
  let x := fun (i : Fin 4) => P i + P 3 / 3
  let a := P 3 + P 3 / 3
  let b := N 3 - N 0
  let l := fun (e : Fin 6) => (M.d e).coeff 0
  have hP : P 0 + P 1 + P 2 + P 3 = 0 := by
    have h := congrArg (fun f : LaurentSeries K => f.coeff 0) M.sum_qP_eq_zero
    simpa only [Fin.sum_univ_four, HahnSeries.coeff_add, HahnSeries.coeff_zero] using h
  have hN1 : N 1 = N 0 := sub_eq_zero.mp (by simpa only [HahnSeries.coeff_sub] using hm01)
  have hN2 : N 2 = N 0 := sub_eq_zero.mp (by simpa only [HahnSeries.coeff_sub] using hm02)
  have hI : P 0*N 0 + P 1*N 1 + P 2*N 2 + P 3*N 3 = 1 := by
    have h := congrArg (fun f : LaurentSeries K => f.coeff 0) M.sum_qP_mul_qM_eq_one
    have hc (i : Fin 4) : (M.qP i * M.qM i).coeff 0 = P i*N i := by
      simpa only [add_zero] using coeff_mul_at_sum_orderTop (M.qP_orderTop_nonneg i) (M.qM_orderTop_nonneg i)
    have h1 : (1 : LaurentSeries K).coeff 0 = 1 := by
      rw [← map_one (HahnSeries.C : K →+* LaurentSeries K), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
    simpa only [Fin.sum_univ_four, HahnSeries.coeff_add, hc, h1] using h
  rw [hN1, hN2] at hI
  have hab : a*b = 4/3 := by
    dsimp only [a,b]
    linear_combination (4/3 : K)*(hI - N 0*hP)
  have ha : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; norm_num at hab
  have hlen (e : Fin 6) (he : (M.d e).order = 0) : l e ≠ 0 := by
    dsimp only [l]
    rw [← he]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.d_ne_zero e)
  have hdist₁ := M.exterior_distance_coeff_zero 2 hd2
  have hdist₂ := M.exterior_distance_coeff_zero 4 hd4
  have hdist₃ := M.exterior_distance_coeff_zero 5 hd5
  change (P 3 - P 0)*(N 3-N 0) = l 2 ^ 2 at hdist₁
  change (P 3 - P 1)*(N 3-N 1) = l 4 ^ 2 at hdist₂
  change (P 3 - P 2)*(N 3-N 2) = l 5 ^ 2 at hdist₃
  rw [hN1] at hdist₂
  rw [hN2] at hdist₃
  have hx (i j : Fin 4) : x i - x j = P i - P j := by dsimp only [x]; ring
  have hax (i : Fin 4) : a-x i = P 3-P i := hx 3 i
  simp only [HahnSeries.coeff_sub] at hp01 hp02 hp12
  have hne01 : x 0 ≠ x 1 := Ne.symm (sub_ne_zero.mp ((hx 1 0).symm ▸ hp01))
  have hne20 : x 2 ≠ x 0 := sub_ne_zero.mp ((hx 2 0).symm ▸ hp02)
  have hne21 : x 2 ≠ x 1 := sub_ne_zero.mp ((hx 2 1).symm ▸ hp12)
  have hctr : x 0 + x 1 + x 2 = 0 := by dsimp only [x]; linear_combination hP
  have H := triangleBoundary_of_distances hne01 hne20 hne21 hctr ha
    (hlen 2 hd2) (hlen 4 hd4) (hlen 5 hd5)
    (b := b) (by rw [hax]; exact hdist₁) (by rw [hax]; exact hdist₂) (by rw [hax]; exact hdist₃)
  simpa only [hx, inverseConicRatio, exteriorSlope, HahnSeries.coeff_sub] using H

end Saari.EqualMass.FiniteInertialLaurentModel
