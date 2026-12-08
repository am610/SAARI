import SaariVerification.FiniteClosedBoundaryPatterns
import SaariVerification.FiniteLaurentNewtonianSystem

namespace SaariVerification.FiniteLaurentNewtonianSystem

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4350 in
set_option maxHeartbeats 8400000 in
/-- The finite inertial Laurent equations exclude the isolated
triangle with one true edge from the closed-point candidates. -/
theorem finite_closed_remaining_patterns
    {k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (I J U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      3 ≤ (Finset.univ.filter (fun e => ρ (S.edge e) = 0)).card →
      ∃ p : Equiv.Perm (Fin 4),
        let g := EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3)))
        let h := EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3)))
        let excluded : EdgeMask × EdgeMask :=
          (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
        ((g, h) ∈ EdgeMask.finiteClosedPatterns ∧ (g, h) ≠ excluded) ∨
          ((h, g) ∈ EdgeMask.finiteClosedPatterns ∧ (h, g) ≠ excluded) := by
  intro A L t ρ D S hThree
  let f := HahnSeries.ofPowerSeries ℤ K
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let x₀ := ρ ∘ S.x
  let y₀ := ρ ∘ S.y
  let r := ρ ∘ S.edge
  have hCenter (z : Fin 4 → A) (hz : (∑ i, z i) = 0) : (∑ i, ρ (z i)) = 0 := by
    simpa only [map_sum, map_zero] using congrArg ρ hz
  have hI₁ : (∑ i, S.x i * S.y i) = algebraMap k A I := by
    apply hf
    simpa only [map_sum f, map_mul f] using S.moment
  have hI₀ : (∑ i, x₀ i * y₀ i) = algebraMap k K I := by
    have h : ρ (algebraMap k A I) = algebraMap k K I := by
      rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    simpa only [map_sum, map_mul, h, x₀, y₀, Function.comp_apply] using congrArg ρ hI₁
  have hR (e : Fin 6) : r e ^ 2 =
      (x₀ (fourPairs e).1 - x₀ (fourPairs e).2) * (y₀ (fourPairs e).1 - y₀ (fourPairs e).2) := by
    simpa only [map_mul, map_sub, map_pow] using
      (congrArg ρ (S.length_sq (fourPairs e).1 (fourPairs e).2)).symm
  have hLengthI : (∑ e, r e ^ 2) ≠ 0 := by
    simp_rw [hR]
    have hx : (∑ i, x₀ i) = 0 := hCenter S.x S.centered_x
    have hy : (∑ i, y₀ i) = 0 := hCenter S.y S.centered_y
    rw [four_circular_pair_sum, hI₀, hx, hy, zero_mul, sub_zero]
    exact mul_ne_zero (by norm_num) ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hI)
  obtain ⟨p, hPat⟩ := finite_closed_circular_residue_patterns x₀ y₀ r hR hLengthI hThree
  simp only [EdgeMask.relabel_ofCoordinates] at hPat
  let mask (z : Fin 4 → K) := EdgeMask.ofCoordinates (z (p 0)) (z (p 1)) (z (p 2)) (z (p 3))
  let excluded : EdgeMask × EdgeMask :=
    (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
  let b : IsLocalRing.ResidueField A ≃+* K := PowerSeries.residueFieldOfPowerSeries
  have hEdge (e : Fin 6) : r (fourEdgeOrder p e) =
      ρ (S.length (p (fourPairs e).1) (p (fourPairs e).2)) := by
    change ρ (S.length (fourPairs (fourEdgeOrder p e)).1 (fourPairs (fourEdgeOrder p e)).2) = _
    rcases fourPairs_fourEdgeOrder p e with he | he
    · rw [he]
    · rw [he, S.length_symm]
  let IsTriangle (P Q : Fin 4 → A) :=
    IsLocalRing.residue A (P (p 2)) = IsLocalRing.residue A (P (p 1)) ∧
    IsLocalRing.residue A (P (p 3)) ≠ IsLocalRing.residue A (P (p 1)) ∧
    IsLocalRing.residue A (Q (p 2)) = IsLocalRing.residue A (Q (p 1)) ∧
    IsLocalRing.residue A (Q (p 3)) = IsLocalRing.residue A (Q (p 1))
  have hTriangle (P Q : Fin 4 → A)
      (hS : ∀ e, r e ^ 2 =
        ((ρ ∘ P) (fourPairs e).1 - (ρ ∘ P) (fourPairs e).2) *
        ((ρ ∘ Q) (fourPairs e).1 - (ρ ∘ Q) (fourPairs e).2))
      (hMask : (mask (ρ ∘ Q), mask (ρ ∘ P)) = excluded) :
      (∀ i : Fin 3, IsUnit (S.length (p 0) (p i.succ))) ∧ IsTriangle P Q := by
    obtain ⟨hEq, h₂, h₃, hLarge, _, _, hUnits⟩ :=
      true_edge_triangle_reindexed_data p (ρ ∘ P) (ρ ∘ Q) r hS
        (congrArg Prod.snd hMask) (congrArg Prod.fst hMask)
    refine ⟨?_, b.injective hEq, fun h => hLarge (congrArg b h), b.injective h₂, b.injective h₃⟩
    intro i
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    have h := hUnits i
    rw [hEdge] at h
    fin_cases i <;> exact h
  rcases hPat with hPat | hPat
  · refine ⟨p, Or.inl ⟨hPat, ?_⟩⟩
    intro h
    obtain ⟨hOuter, hh⟩ := hTriangle S.y S.x (fun e => (hR e).trans (mul_comm _ _)) h
    exact finite_transverse_true_triangle_false_reindexed N hN c S.x S.y S.length
      S.length_symm S.length_ne_zero p hOuter S.length_sq U S.potential S.acceleration_x S.acceleration_y (Or.inr hh)
  · refine ⟨p, Or.inr ⟨hPat, ?_⟩⟩
    intro h
    obtain ⟨hOuter, hh⟩ := hTriangle S.x S.y hR h
    exact finite_transverse_true_triangle_false_reindexed N hN c S.x S.y S.length
      S.length_symm S.length_ne_zero p hOuter S.length_sq U S.potential S.acceleration_x S.acceleration_y (Or.inl hh)

end SaariVerification.FiniteLaurentNewtonianSystem
