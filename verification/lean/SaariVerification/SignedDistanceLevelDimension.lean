import SaariVerification.PotentialChart
import SaariVerification.SignedDistanceLevelIdeal
import SaariVerification.DistanceField
import SaariVerification.AffineDimension

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

set_option synthInstance.maxHeartbeats 180000

/-- A signed-length field satisfying the level equations has
transcendence degree at most three in a nondegenerate rank-two chart. -/
theorem signedLengthLevelField_trdeg_le {K : Type*} [Field K] [Algebra ℂ K]
    (S U : ℝ) (hS : 0 < S) (r : Fin 6 → K) (hr : ∀ i, r i ≠ 0)
    (hgen : IntermediateField.adjoin ℂ (Set.range fun i => (r i)⁻¹) = ⊤)
    (hGram : doubledGram (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (r 3 ^ 2) (r 4 ^ 2) (r 5 ^ 2) = 0)
    (hInertia : (∑ i, r i ^ 2) = algebraMap ℂ K (S : ℂ))
    (hPotential : (∑ i, (r i)⁻¹) = algebraMap ℂ K (U : ℂ)) :
    let d := fun i => r i ^ 2
    let A := d 2
    let B := d 4
    let C := (A + B - d 0) / 2
    let F := d 5
    let D := (A + F - d 1) / 2
    let E := (B + F - d 3) / 2
    let Δ := A * B - C ^ 2
    Δ ≠ 0 → inertiaDiagonalCoefficient ((B * D - C * E) / Δ) ≠ 0 → Algebra.trdeg ℂ K ≤ 3 := by
  intro d A B C F D E Δ hΔ hdiag
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hDet : gramDet A B C D E F = 0 := by
    have h := gramDet_from_squared_distances (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)
    change doubledGram (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) = 8 * gramDet A B C D E F at h
    exact (mul_eq_zero.mp (h.symm.trans hGram)).resolve_left (by norm_num)
  obtain ⟨α, β, ha, _, hD, hE, hF⟩ := gram_rank_two_chart A B C D E F hΔ hDet
  have hH : inertiaDiagonalCoefficient α ≠ 0 := by rwa [ha]
  let s := algebraMap ℂ K (S : ℂ)
  have hI : 3 * (A + B + F) - 2 * (C + D + E) = s := by
    have he := inertia_from_gram_coordinates (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)
    change d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 * (A + B + F) - 2 * (C + D + E) at he
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hInertia
    change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + d 5)))) = s at hInertia
    linear_combination hInertia - he
  have hDistances (i : Fin 6) : squaredDistancesOfGram A B C D E F i = d i := by
    fin_cases i <;> simp [squaredDistancesOfGram, A, B, C, D, E, F] <;> ring
  let x : Fin 4 → K := ![α, β, B, C]
  refine reciprocal_distance_field_trdeg_le S U hS x (fun i => (r i)⁻¹) hgen hH ?_ hPotential
  intro i
  change ((r i)⁻¹) ^ 2 * gramChartNumerators s α β B C i = inertiaDiagonalCoefficient α
  rw [gramChartNumerators_eq s A B C D E F α β hD hE hF hI, hDistances]
  dsimp only [d]
  field_simp [hr i]

noncomputable section

private abbrev LevelCoordinateRing (P : Ideal (DistancePolynomial (Fin 4))) :=
  DistancePolynomial (Fin 4) ⧸ P

def levelFractionEvaluation (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime] :
    DistancePolynomial (Fin 4) →ₐ[ℂ] FractionRing (LevelCoordinateRing P) :=
  (IsScalarTower.toAlgHom ℂ (LevelCoordinateRing P) _).comp (Ideal.Quotient.mkₐ ℂ P)

theorem levelFractionEvaluation_eq_zero (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime]
    {p : DistancePolynomial (Fin 4)} (hp : p ∈ P) : levelFractionEvaluation P p = 0 := by
  change algebraMap (LevelCoordinateRing P) (FractionRing (LevelCoordinateRing P)) (Ideal.Quotient.mk P p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

private theorem signedLengthLevel_fraction_generates (I U : ℝ) (P : Ideal (DistancePolynomial (Fin 4)))
    [P.IsPrime] (hP : signedLengthLevelIdeal I U ≤ P) :
    IntermediateField.adjoin ℂ (Set.range fun i => (levelFractionEvaluation P (signedLengthEdge i))⁻¹) = ⊤ := by
  let e := levelFractionEvaluation P
  let F := IntermediateField.adjoin ℂ (Set.range fun i => (e (signedLengthEdge i))⁻¹)
  have hLength (i : Fin 6) : e (signedLengthEdge i) ∈ F := by
    have hInv : (e (signedLengthEdge i))⁻¹ ∈ F := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
    simpa only [inv_inv] using F.inv_mem hInv
  have hEdge (i j : Fin 4) : e (MvPolynomial.X (i, j)) ∈ F := by
    rcases fourPairs_exhaustive i j with rfl | ⟨l, hl | hl⟩
    · rw [levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_diagonal_mem I U i))]
      exact F.zero_mem
    · simpa only [signedLengthEdge, hl] using hLength l
    · have hSym : e (MvPolynomial.X (i, j)) = e (MvPolynomial.X (j, i)) := by
        have hz : e (MvPolynomial.X (i, j) - MvPolynomial.X (j, i)) = 0 :=
          levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_symmetry_mem I U i j))
        exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
      rw [hSym]
      simpa only [signedLengthEdge, hl] using hLength l
  have hEval (p : DistancePolynomial (Fin 4)) : e p ∈ F := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change e (algebraMap ℂ (DistancePolynomial (Fin 4)) a) ∈ F
      rw [e.commutes]
      exact F.algebraMap_mem a
    | add a b ha hb => simpa only [map_add] using F.add_mem ha hb
    | mul_X p i hp => simpa only [map_mul] using F.mul_mem hp (hEdge i.1 i.2)
  have hRing (a : LevelCoordinateRing P) : algebraMap (LevelCoordinateRing P) _ a ∈ F := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P a
    exact hEval p
  apply top_unique
  intro z _
  obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective (A := LevelCoordinateRing P) z
  rw [← h]
  exact F.div_mem (hRing a) (hRing b)

theorem signedLengthLevel_fraction_equations (I U : ℝ)
    (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime] (hP : signedLengthLevelIdeal I U ≤ P)
    (hr : ∀ i, levelFractionEvaluation P (signedLengthEdge i) ≠ 0) :
    let r := fun i => levelFractionEvaluation P (signedLengthEdge i)
    doubledGram (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (r 3 ^ 2) (r 4 ^ 2) (r 5 ^ 2) = 0 ∧
      (∑ i, r i ^ 2) = algebraMap ℂ _ ((4 * I : ℝ) : ℂ) ∧
      (∑ i, (r i)⁻¹) = algebraMap ℂ _ (U : ℂ) := by
  intro r
  let e := levelFractionEvaluation P
  have hGram := levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_gram_mem I U))
  have hInertia := levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_inertia_mem I U))
  have hPotential := levelFractionEvaluation_eq_zero P (hP (signedLengthLevel_potential_mem I U))
  change e signedLengthGram = 0 at hGram
  change e (signedLengthInertia I) = 0 at hInertia
  change e (signedLengthPotential U) = 0 at hPotential
  simp only [signedLengthGram, doubledGram, map_mul, map_sub, map_add, map_pow, map_ofNat] at hGram
  simp only [signedLengthInertia, ← MvPolynomial.algebraMap_eq, map_sub, map_sum, map_pow, AlgHom.commutes,
    sub_eq_zero] at hInertia
  simp only [signedLengthPotential, ← MvPolynomial.algebraMap_eq, map_sub, map_mul, map_sum, map_prod,
    AlgHom.commutes, sub_eq_zero] at hPotential
  refine ⟨hGram, hInertia, ?_⟩
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hr i)
  rw [reciprocal_sum_mul_prod r hr]
  exact hPotential.symm

set_option maxHeartbeats 900000 in
/-- A prime over the signed-length level has dimension at most three
when its fraction field admits the indicated rank-two chart. -/
theorem signedLengthLevel_prime_krullDim_le (I U : ℝ) (hI : 0 < I)
    (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime] (hP : signedLengthLevelIdeal I U ≤ P)
    (hr : ∀ i, levelFractionEvaluation P (signedLengthEdge i) ≠ 0) :
    let d := fun i => levelFractionEvaluation P (signedLengthEdge i) ^ 2
    let A := d 2
    let B := d 4
    let C := (A + B - d 0) / 2
    let F := d 5
    let D := (A + F - d 1) / 2
    let E := (B + F - d 3) / 2
    let Δ := A * B - C ^ 2
    Δ ≠ 0 → inertiaDiagonalCoefficient ((B * D - C * E) / Δ) ≠ 0 →
      ringKrullDim (LevelCoordinateRing P) ≤ 3 := by
  intro d A B C F D E Δ hΔ hDiag
  let e := levelFractionEvaluation P
  let r := fun i => e (signedLengthEdge i)
  obtain ⟨hGram, hInertia, hU⟩ := signedLengthLevel_fraction_equations I U P hP hr
  have h := signedLengthLevelField_trdeg_le (4 * I) U (by positivity) r hr
    (signedLengthLevel_fraction_generates I U P hP) hGram hInertia hU hΔ hDiag
  rw [ringKrullDim_eq_trdeg_fractionField_of_affine_domain ℂ (LevelCoordinateRing P)
    (FractionRing (LevelCoordinateRing P))]
  have h3 : (3 : Cardinal) < Cardinal.aleph0 := Cardinal.nat_lt_aleph0 3
  have hn := (Cardinal.toNat_le_iff_le_of_lt_aleph0 (h.trans_lt h3) h3).mpr h
  have hn' : (Algebra.trdeg ℂ (FractionRing (LevelCoordinateRing P))).toNat ≤ 3 := by simpa using hn
  exact_mod_cast hn'

end

end SaariVerification.NewtonianTrajectory
