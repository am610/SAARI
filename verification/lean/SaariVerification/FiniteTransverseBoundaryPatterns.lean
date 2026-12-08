import SaariVerification.FiniteTransverseTrueTriangleRelabel
import SaariVerification.FiniteTrueTriangleLabeling

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

/-- The circular pair products sum to four times the centered moment. -/
theorem four_circular_pair_sum {F : Type*} [CommRing F] (x y : Fin 4 → F) :
    (∑ e : Fin 6, (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2)) =
      4 * (∑ a, x a * y a) - (∑ a, x a) * (∑ a, y a) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (x 0 - x 1) * (y 0 - y 1) + ((x 0 - x 2) * (y 0 - y 2) +
        ((x 0 - x 3) * (y 0 - y 3) + ((x 1 - x 2) * (y 1 - y 2) +
          ((x 1 - x 3) * (y 1 - y 3) + (x 2 - x 3) * (y 2 - y 3))))) =
    4 * (x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + x 3 * y 3))) -
      (x 0 + (x 1 + (x 2 + x 3))) * (y 0 + (y 1 + (y 2 + y 3)))
  ring

set_option maxRecDepth 3800 in
set_option maxHeartbeats 7400000 in
/-- At a finite transverse divisor, signed-length variation and three or
more zeros leave the isolated triangle, attached triangle, or alternating
path. The Newtonian equations exclude a triangle with one true edge. -/
theorem finite_transverse_curve_remaining_residue_patterns {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (x y : Fin 4 → K⟦X⟧)
    (R : Fin 4 → Fin 4 → K⟦X⟧) (I U : k) (hI : I ≠ 0) :
    let L := K⸨X⸩
    let ρ := PowerSeries.constantCoeff K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : L)) (0 : Derivation k K K)
    let r (e : Fin 6) := ρ (R (fourPairs e).1 (fourPairs e).2)
    (∀ a b, R a b = R b a) →
    (∀ a b, a ≠ b → R a b ≠ 0) →
    (∀ a b, (x a - x b) * (y a - y b) = R a b ^ 2) →
    (∀ a, D (D (x a : L)) = ∑ b, ((x b : L) - x a) * (↑(R a b) : L)⁻¹ ^ 3) →
    (∀ a, D (D (y a : L)) = ∑ b, ((y b : L) - y a) * (↑(R a b) : L)⁻¹ ^ 3) →
    (∑ a, x a) = 0 → (∑ a, y a) = 0 →
    (∑ a, (x a : L) * y a) = algebraMap k L I →
    (∑ e : Fin 6, (↑(R (fourPairs e).1 (fourPairs e).2) : L)⁻¹) = algebraMap k L U →
    (∃ e, r e ∉ (algebraMap k K).range) →
    3 ≤ (Finset.univ.filter (fun e => r e = 0)).card →
    ∃ p : Equiv.Perm (Fin 4),
      let g := EdgeMask.ofCoordinates (ρ (x (p 0))) (ρ (x (p 1))) (ρ (x (p 2))) (ρ (x (p 3)))
      let h := EdgeMask.ofCoordinates (ρ (y (p 0))) (ρ (y (p 1))) (ρ (y (p 2))) (ρ (y (p 3)))
      let excluded : EdgeMask × EdgeMask :=
        (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
      ((g, h) ∈ EdgeMask.finiteDivisorPatterns ∧ (g, h) ≠ excluded) ∨
        ((h, g) ∈ EdgeMask.finiteDivisorPatterns ∧ (h, g) ≠ excluded) := by
  intro L ρ t D r hSym hNZ hSq hFX hFY hX hY hMoment hPotential hVar hThree
  let A := K⟦X⟧
  let f := HahnSeries.ofPowerSeries ℤ K
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let x₀ := ρ ∘ x
  let y₀ := ρ ∘ y
  have hCenter (p : Fin 4 → A) (hP : (∑ a, p a) = 0) : (∑ a, ρ (p a)) = 0 := by
    simpa only [map_sum, map_zero] using congrArg ρ hP
  have hI₁ : (∑ a, x a * y a) = algebraMap k A I := by
    apply hf
    simpa only [map_sum f, map_mul f] using hMoment
  have hI₀ : (∑ a, x₀ a * y₀ a) = algebraMap k K I := by
    have h : ρ (algebraMap k A I) = algebraMap k K I := by
      rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    simpa only [map_sum, map_mul, h, x₀, y₀, Function.comp_apply] using congrArg ρ hI₁
  have hR (e : Fin 6) : r e ^ 2 =
      (x₀ (fourPairs e).1 - x₀ (fourPairs e).2) * (y₀ (fourPairs e).1 - y₀ (fourPairs e).2) := by
    simpa only [map_mul, map_sub, map_pow] using
      (congrArg ρ (hSq (fourPairs e).1 (fourPairs e).2)).symm
  have hLengthI : (∑ e, r e ^ 2) = algebraMap k K (4 * I) := by
    simp_rw [hR]
    have hX₀ : (∑ a, x₀ a) = 0 := hCenter x hX
    have hY₀ : (∑ a, y₀ a) = 0 := hCenter y hY
    rw [four_circular_pair_sum, hI₀, hX₀, hY₀, zero_mul, sub_zero, map_mul, map_ofNat]
  obtain ⟨p, hp⟩ := circular_residue_divisor_patterns x₀ y₀ r hR
    (mul_ne_zero (by norm_num) hI) hLengthI hVar hThree
  let mask (u : Fin 4 → K) :=
    EdgeMask.ofCoordinates (u (p 0)) (u (p 1)) (u (p 2)) (u (p 3))
  let excluded : EdgeMask × EdgeMask :=
    (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
  let b : IsLocalRing.ResidueField A ≃+* K := PowerSeries.residueFieldOfPowerSeries
  have hEdge (e : Fin 6) : r (fourEdgeOrder p e) = ρ (R (p (fourPairs e).1) (p (fourPairs e).2)) := by
    change ρ (R (fourPairs (fourEdgeOrder p e)).1 (fourPairs (fourEdgeOrder p e)).2) = _
    rcases fourPairs_fourEdgeOrder p e with he | he
    · rw [he]
    · rw [he, hSym]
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
      (∀ i : Fin 3, IsUnit (R (p 0) (p i.succ))) ∧ IsTriangle P Q := by
    obtain ⟨hEq, h₂, h₃, hLarge, _, _, hUnits⟩ :=
      true_edge_triangle_reindexed_data p (ρ ∘ P) (ρ ∘ Q) r hS
        (congrArg Prod.snd hMask) (congrArg Prod.fst hMask)
    refine ⟨?_, b.injective hEq, fun h => hLarge (congrArg b h), b.injective h₂, b.injective h₃⟩
    intro i
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    have h := hUnits i
    rw [hEdge] at h
    fin_cases i
    · exact h
    · exact h
    · exact h
  have hBad (h : (mask x₀, mask y₀) = excluded ∨ (mask y₀, mask x₀) = excluded) : False := by
    rcases h with h | h
    · obtain ⟨hOuter, hh⟩ := hTriangle y x (fun e => (hR e).trans (mul_comm _ _)) h
      exact finite_transverse_true_triangle_false_reindexed N hN c x y R hSym hNZ p hOuter
        hSq U hPotential hFX hFY (Or.inr hh)
    · obtain ⟨hOuter, hh⟩ := hTriangle x y hR h
      exact finite_transverse_true_triangle_false_reindexed N hN c x y R hSym hNZ p hOuter
        hSq U hPotential hFX hFY (Or.inl hh)
  exact ⟨p, hp.elim (fun h => Or.inl ⟨h, fun he => hBad (Or.inl he)⟩)
    (fun h => Or.inr ⟨h, fun he => hBad (Or.inr he)⟩)⟩

end

end SaariVerification
