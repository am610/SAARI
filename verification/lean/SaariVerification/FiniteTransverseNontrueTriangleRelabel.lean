import SaariVerification.FiniteBoundaryLabeling
import SaariVerification.FiniteLaurentNewtonianRelabel
import SaariVerification.FiniteTransverseNontrueTriangleProfiles

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4100 in
set_option maxHeartbeats 8400000 in
/-- Relabel an isolated nontrue triangle so that its external body has index zero.
The three inner lengths vanish and the exterior variation survives relabeling. -/
theorem nontrue_triangle_reindex_data {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (a : K) (I J U : k) (p : Equiv.Perm (Fin 4)) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := PowerSeries.constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨false, false, false, false, false, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨false, false, false, true, true, true⟩ →
      (∃ e, ρ (S.edge e) ∉ (algebraMap k K).range) →
      let T := S.reindex p
      (∀ i j : Fin 3, i ≠ j → IsUnit (T.x i.succ - T.x j.succ)) ∧
        (∀ i j : Fin 3, i ≠ j → ρ (T.length i.succ j.succ) = 0) ∧
        (∀ i : Fin 3, IsUnit (T.length 0 i.succ)) ∧
        (∃ i : Fin 3, ρ (T.length 0 i.succ) ∉ (algebraMap k K).range) := by
  intro L t D ρ S hX hY hVar
  let T := S.reindex p
  let r (e : Fin 6) := ρ (S.edge e)
  have hSquare (e : Fin 6) : r e ^ 2 =
      ((ρ ∘ S.y) (fourPairs e).1 - (ρ ∘ S.y) (fourPairs e).2) *
      ((ρ ∘ S.x) (fourPairs e).1 - (ρ ∘ S.x) (fourPairs e).2) := by
    have h := (congrArg ρ (S.length_sq (fourPairs e).1 (fourPairs e).2)).symm
    simpa only [map_mul, map_sub, map_pow, mul_comm] using h
  obtain ⟨hZeros, hUnits, hInj⟩ :=
    isolated_nontrue_triangle_reindexed_data p (ρ ∘ S.y) (ρ ∘ S.x) r hSquare hY hX
  have hZero (i : Fin 3) : ρ (T.edge (![3, 5, 4] i)) = 0 := by
    change ρ ((S.reindex p).edge (![3, 5, 4] i)) = 0
    rw [S.edge_reindex]
    exact hZeros i
  have hExt (i : Fin 3) : ρ (T.length 0 i.succ) ≠ 0 := by
    have h : ρ (T.edge (![0, 1, 2] i)) ≠ 0 := by
      change ρ ((S.reindex p).edge (![0, 1, 2] i)) ≠ 0
      rw [S.edge_reindex]
      exact hUnits i
    fin_cases i <;> exact h
  have hInner (i j : Fin 3) (hij : i ≠ j) : ρ (T.length i.succ j.succ) = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hZero 0
    · exact hZero 2
    · exact (congrArg ρ (T.length_symm _ _)).trans (hZero 0)
    · exact (hij rfl).elim
    · exact hZero 1
    · exact (congrArg ρ (T.length_symm _ _)).trans (hZero 2)
    · exact (congrArg ρ (T.length_symm _ _)).trans (hZero 1)
    · exact (hij rfl).elim
  have hOuterVariation : ∃ i : Fin 3, ρ (T.length 0 i.succ) ∉ (algebraMap k K).range := by
    obtain ⟨e, he⟩ := hVar
    have hPull (v : Fin 6) (hv : fourEdgeOrder p v = e) :
        ρ (T.edge v) ∉ (algebraMap k K).range := by
      change ρ ((S.reindex p).edge v) ∉ (algebraMap k K).range
      rwa [S.edge_reindex, hv]
    have hSelect (v : Fin 6) (hv : ρ (T.edge v) ∉ (algebraMap k K).range) :
        ∃ i : Fin 3, ρ (T.length 0 i.succ) ∉ (algebraMap k K).range := by
      have hZ : (0 : K) ∈ (algebraMap k K).range := (algebraMap k K).range.zero_mem
      fin_cases v
      · exact ⟨0, hv⟩
      · exact ⟨1, hv⟩
      · exact ⟨2, hv⟩
      · exact (hv ((hZero 0).symm ▸ hZ)).elim
      · exact (hv ((hZero 2).symm ▸ hZ)).elim
      · exact (hv ((hZero 1).symm ▸ hZ)).elim
    exact hSelect _ (hPull _ ((fourEdgeOrder p).apply_symm_apply e))
  have hLarge (i j : Fin 3) (hij : i ≠ j) : IsUnit (T.x i.succ - T.x j.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub, isUnit_iff_ne_zero, sub_ne_zero]
    exact hInj.ne hij
  exact ⟨hLarge, hInner,
    fun i => PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (hExt i)),
    hOuterVariation⟩

set_option maxRecDepth 4100 in
set_option maxHeartbeats 8400000 in
/-- A labeled nontrue triangle with a varying signed-length residue
admits only the three noncubic reciprocal profiles. -/
theorem nontrue_triangle_profiles {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) (hI : I ≠ 0) (p : Equiv.Perm (Fin 4)) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := PowerSeries.constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨false, false, false, false, false, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨false, false, false, true, true, true⟩ →
      (∃ e, ρ (S.edge e) ∉ (algebraMap k K).range) →
      ∃ (n : ℕ) (u : Fin 3 → K⟦X⟧ˣ), 0 < n ∧ 2 * n = N ∧
        S.length (p 1) (p 2) = PowerSeries.X ^ n * (u 0 : K⟦X⟧) ∧
        S.length (p 2) (p 3) = PowerSeries.X ^ n * (u 1 : K⟦X⟧) ∧
        S.length (p 3) (p 1) = PowerSeries.X ^ n * (u 2 : K⟦X⟧) ∧
        let z (i : Fin 3) := (ρ (u i : K⟦X⟧))⁻¹
        let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
        let s := z 0 * z 1 * z 2
        q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := by
  intro L t D ρ S hX hY hVar
  let T := S.reindex p
  obtain ⟨hLarge, hInner, hExt, hOuterVariation⟩ :=
    nontrue_triangle_reindex_data N a I J U p S hX hY hVar
  exact finite_transverse_nontrue_triangle_non_cubic_profiles (k := k) N a ha T.x T.y T.length I U hI
    T.length_symm T.length_ne_zero T.length_sq hLarge hInner
    hExt hOuterVariation T.centered_x T.centered_y T.acceleration_x T.acceleration_y T.moment T.potential

end

end SaariVerification.FiniteLaurentNewtonianSystem
