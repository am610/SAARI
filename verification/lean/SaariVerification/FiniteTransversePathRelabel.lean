import SaariVerification.FiniteLaurentNewtonianRelabel
import SaariVerification.FiniteTransversePathExclusion
import SaariVerification.FiniteTransversePathGeometry

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4100 in
set_option maxHeartbeats 11500000 in
/-- The finite transverse alternating path exclusion applies to an
exact inertial system with a varying signed length in any body order. -/
theorem alternating_path_false {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) (p : Equiv.Perm (Fin 4)) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := PowerSeries.constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨true, false, false, false, false, true⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨false, false, false, true, false, false⟩ →
      (∃ e, ρ (S.edge e) ∉ (algebraMap k K).range) →
      False := by
  intro L t D ρ S hX hY hVar
  let A := K⟦X⟧
  let T := S.reindex p
  let f := HahnSeries.ofPowerSeries ℤ K
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let r₀ (e : Fin 6) := ρ (S.edge e)
  have hSq (e : Fin 6) : r₀ e ^ 2 =
      ((ρ ∘ S.x) (fourPairs e).1 - (ρ ∘ S.x) (fourPairs e).2) *
      ((ρ ∘ S.y) (fourPairs e).1 - (ρ ∘ S.y) (fourPairs e).2) := by
    simpa only [map_mul, map_sub, map_pow] using
      (congrArg ρ (S.length_sq (fourPairs e).1 (fourPairs e).2)).symm
  obtain ⟨hX₀, hX₂, hY₁, hA, hB, hC, hInner, hOuter⟩ :=
    alternating_path_reindexed_data p (ρ ∘ S.x) (ρ ∘ S.y) r₀ hSq hX hY
  let r (i : Fin 3) := T.edge (![0, 3, 5] i)
  let q (i : Fin 3) := T.edge (![1, 2, 4] i)
  have hNZ (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact T.length_ne_zero 0 1 (by decide)
    · exact T.length_ne_zero 1 2 (by decide)
    · exact T.length_ne_zero 2 3 (by decide)
  have hR₀ (i : Fin 3) : ρ (r i) = 0 := by
    change ρ ((S.reindex p).edge (![0, 3, 5] i)) = 0
    rw [edge_reindex]
    exact hInner i
  have hQ (i : Fin 3) : IsUnit (q i) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change ρ ((S.reindex p).edge (![1, 2, 4] i)) ≠ 0
    rw [edge_reindex]
    exact hOuter i
  let e (i : Fin 3) := (hQ i).unit
  have he (i : Fin 3) : (e i : A) = q i := (hQ i).unit_spec
  let x := alternatingPathDifferences T.x
  let y := alternatingPathDifferences T.y
  have hLength (i : Fin 3) : x i * y i = r i ^ 2 := by
    fin_cases i
    · exact T.length_sq 0 1
    · exact (T.length_sq 2 1).trans (congrArg (fun l : A => l ^ 2) (T.length_symm 2 1))
    · exact (T.length_sq 3 2).trans (congrArg (fun l : A => l ^ 2) (T.length_symm 3 2))
  have hUnit (d : A) (h : ρ d ≠ 0) : IsUnit d :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have hx₁ : IsUnit (x 1) := hUnit _ (by change ρ (T.x 2 - T.x 1) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hB)
  have hy₀ : IsUnit (y 0) := hUnit _ (by change ρ (T.y 0 - T.y 1) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hA)
  have hy₂ : IsUnit (y 2) := hUnit _ (by change ρ (T.y 3 - T.y 2) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hC)
  have hOuterVar : ∃ i : Fin 3, ρ (q i) ∉ (algebraMap k K).range := by
    obtain ⟨v, hv⟩ := hVar
    have hHere (d : Fin 6) (hd : fourEdgeOrder p d = v) : ρ (T.edge d) ∉ (algebraMap k K).range := by
      change ρ ((S.reindex p).edge d) ∉ (algebraMap k K).range
      rwa [edge_reindex, hd]
    have hSelect (d : Fin 6) (hd : ρ (T.edge d) ∉ (algebraMap k K).range) :
        ∃ i : Fin 3, ρ (q i) ∉ (algebraMap k K).range := by
      have hZ : (0 : K) ∈ (algebraMap k K).range := (algebraMap k K).range.zero_mem
      fin_cases d
      · exact (hd ((hR₀ 0).symm ▸ hZ)).elim
      · exact ⟨0, hd⟩
      · exact ⟨1, hd⟩
      · exact (hd ((hR₀ 1).symm ▸ hZ)).elim
      · exact ⟨2, hd⟩
      · exact (hd ((hR₀ 2).symm ▸ hZ)).elim
    exact hSelect _ (hHere _ ((fourEdgeOrder p).apply_symm_apply v))
  have hCenter : (∑ i, ρ (T.x i)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ T.centered_x
  have hMoment : (∑ i, ρ (T.x i) * ρ (T.y i)) = algebraMap k K I := by
    have hI : (∑ i, T.x i * T.y i) = algebraMap k A I := by
      apply hf
      simpa only [map_sum f, map_mul f] using T.moment
    have h : ρ (algebraMap k A I) = algebraMap k K I := by rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    simpa only [map_sum, map_mul, h] using congrArg ρ hI
  have hOpp : ρ (y 0) + ρ (y 2) ≠ 0 := by
    have hPair (i j : Fin 4) := (congrArg ρ (T.length_sq i j)).symm
    change ρ (T.y 0 - T.y 1) + ρ (T.y 3 - T.y 2) ≠ 0
    rw [map_sub, map_sub]
    exact finite_path_end_residue_sum_ne_zero_of_variation (ρ ∘ T.x) (ρ ∘ T.y) hCenter
      hX₀ hX₂ hY₁ I hMoment (ρ ∘ q)
      (by simpa only [map_mul, map_sub, map_pow] using hPair 0 2)
      (by simpa only [map_mul, map_sub, map_pow] using hPair 0 3)
      (by simpa only [map_mul, map_sub, map_pow] using hPair 1 3) hOuterVar
  have hPot : (∑ i, (f (r i))⁻¹) ∈ f.range := by
    have hAll := T.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hAll
    change (f (r 0))⁻¹ + ((f (q 0))⁻¹ + ((f (q 1))⁻¹ + ((f (r 1))⁻¹ +
      ((f (q 2))⁻¹ + (f (r 2))⁻¹)))) = algebraMap k L U at hAll
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    rw [map_sub f, map_sum f]
    simp only [map_units_inv, he, Fin.sum_univ_three]
    change algebraMap k L U - ((f (q 0))⁻¹ + (f (q 1))⁻¹ + (f (q 2))⁻¹) =
      (f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹
    linear_combination -hAll
  let W (i j : Fin 4) := (f (T.length i j))⁻¹
  have hW (i j : Fin 4) : W i j = W j i := congrArg (fun d : A => (f d)⁻¹) (T.length_symm i j)
  let exterior (d : Fin 4 → A) :=
    alternatingPathDifferences (alternatingPathExteriorForce d (fun j => (↑(e j)⁻¹ : A) ^ 3))
  have hForce (d : Fin 4 → A)
      (h : ∀ i, D (D (f (d i))) = ∑ j, (f (d j) - f (d i)) * W i j ^ 3) :=
    (alternating_path_exact_accelerations g D d r e W hW rfl rfl rfl
      (by rw [he]; rfl) (by rw [he]; rfl) (by rw [he]; rfl) h).2
  exact finite_transverse_path_false_of_relative_equations (k := k) N a ha r x y
    (exterior T.x) (exterior T.y) hy₀ hx₁ hy₂ hNZ hR₀ hOpp hLength hPot
    (hForce T.x T.acceleration_x) (hForce T.y T.acceleration_y)

end

end SaariVerification.FiniteLaurentNewtonianSystem
