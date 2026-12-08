import SaariVerification.AdjacentBoundaryLabeling
import SaariVerification.InfinityAdjacentTransverseShape
import SaariVerification.TwoReciprocalPoleBalance

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 12000000 in
/-- A transverse chart cannot have two adjacent zero lengths and four
maximal poles. The potential forces the two zero lengths to have equal
order, and the scaled squares supply the circular orientation. -/
theorem transverse_adjacent_four_poles_false_of_lengths
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (d : Aˣ)
    (n : ℕ) (hn : 0 < n) (ω : F) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (ℓ : Fin 6 → F) (r : Fin 6 → A) (a b : Fin 6) (hab : a ≠ b)
    (hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ u, f z ^ m * D (f u) ∈ f.range) → f z ^ m * D (f z) = f (d : A) →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ (x i) * ρ (y i)) = 0 →
    (∀ e, f (r e) = f z ^ n * ℓ e) →
    (∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      r e ^ 2 = (x i - x j) * (y i - y j)) →
    (∀ e, e ≠ a → e ≠ b → IsUnit (r e)) →
    (∃ u : A, u ≠ 0 ∧ ρ u = 0 ∧ f u = ℓ a) →
    (∃ v : A, v ≠ 0 ∧ ρ v = 0 ∧ f v = ℓ b) →
    (∑ e, (ℓ e)⁻¹) ∈ f.range →
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) →
    (∀ e, w (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) → False := by
  intro f ρ X Y P M hD hTrans hX hY hI hLength hSquare hPoles hu hv hPot hSym hDiag hW hPlus hMinus
  obtain ⟨σ, ha, hb⟩ := adjacent_four_edges_reindexed a b hab hAdj
  let τ := fourEdgeOrder σ
  let R := r ∘ τ
  let L := ℓ ∘ τ
  let W (i j : Fin 4) := w (σ i) (σ j)
  let x' := x ∘ σ
  let y' := y ∘ σ
  have hf := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hA : τ 0 = a := ha
  have hB : τ 1 = b := hb
  have hUnit (e : Fin 6) (h₀ : e ≠ 0) (h₁ : e ≠ 1) : IsUnit (R e) :=
    hPoles (τ e) (hA ▸ τ.injective.ne h₀) (hB ▸ τ.injective.ne h₁)
  have hW' (e : Fin 6) : W (fourPairs e).1 (fourPairs e).2 = (L e)⁻¹ := by
    have he := hW (τ e)
    dsimp only [τ] at he
    change w (σ (fourPairs e).1) (σ (fourPairs e).2) = (ℓ (τ e))⁻¹
    rcases fourPairs_fourEdgeOrder σ e with he' | he'
    · simpa only [he'] using he
    · simpa only [he', hSym (σ (fourPairs e).2) (σ (fourPairs e).1)] using he
  have hRegular (e : Fin 6) (h₀ : e ≠ 0) (h₁ : e ≠ 1) : (L e)⁻¹ ∈ f.range := by
    obtain ⟨v, hv⟩ := hUnit e h₀ h₁
    have he : f (R e) = f z ^ n * L e := hLength (τ e)
    refine ⟨z ^ n * (↑v⁻¹ : A), ?_⟩
    rw [map_mul, map_pow, map_units_inv, hv, he, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hz₀), one_mul]
  have hOrderedPot : (∑ e, (L e)⁻¹) ∈ f.range := by
    change (∑ e, (ℓ (τ e))⁻¹) ∈ f.range
    exact (Equiv.sum_comp τ (fun e => (ℓ e)⁻¹)).symm ▸ hPot
  have hSum : (L 0)⁻¹ + (L 1)⁻¹ ∈ f.range := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hOrderedPot
    have hTail : (L 2)⁻¹ + ((L 3)⁻¹ + ((L 4)⁻¹ + (L 5)⁻¹)) ∈ f.range :=
      f.range.add_mem (hRegular 2 (by decide) (by decide)) (f.range.add_mem
        (hRegular 3 (by decide) (by decide)) (f.range.add_mem
          (hRegular 4 (by decide) (by decide)) (hRegular 5 (by decide) (by decide))))
    change (L 0)⁻¹ + ((L 1)⁻¹ + ((L 2)⁻¹ + ((L 3)⁻¹ + ((L 4)⁻¹ + (L 5)⁻¹)))) ∈ f.range
      at hOrderedPot
    have he : (L 0)⁻¹ + (L 1)⁻¹ =
        ((L 0)⁻¹ + ((L 1)⁻¹ + ((L 2)⁻¹ + ((L 3)⁻¹ + ((L 4)⁻¹ + (L 5)⁻¹))))) -
        ((L 2)⁻¹ + ((L 3)⁻¹ + ((L 4)⁻¹ + (L 5)⁻¹))) := by ring
    rw [he]
    exact f.range.sub_mem hOrderedPot hTail
  obtain ⟨u, hu₀, huρ, heu⟩ := hu
  obtain ⟨v, hv₀, hvρ, hev⟩ := hv
  have hFact (p : A) (hp : p ≠ 0) (hpρ : ρ p = 0) :
      ∃ s : ℕ, 0 < s ∧ HasUniformizerOrder f z ((f p)⁻¹) (-(s : ℤ)) := by
    obtain ⟨s, c, hc⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp hz
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [hc, h, pow_zero, mul_one] at hpρ
        exact ((c.map ρ.toMonoidHom).ne_zero hpρ).elim
      · exact h
    have hOrd : HasUniformizerOrder f z (f p) (s : ℤ) := by
      refine ⟨c, ?_⟩
      rw [hc, map_mul, map_pow, zpow_natCast, mul_comm]
    exact ⟨s, hs, hOrd.inv hz₀⟩
  obtain ⟨s, hs, u', hU⟩ := hFact u hu₀ huρ
  obtain ⟨t, ht, v', hV⟩ := hFact v hv₀ hvρ
  have hU' : (L 0)⁻¹ = f z ^ (-(s : ℤ)) * f (u' : A) := (congrArg Inv.inv
    (heu.trans (congrArg ℓ hA).symm)).symm.trans hU
  have hV' : (L 1)⁻¹ = f z ^ (-(t : ℤ)) * f (v' : A) := (congrArg Inv.inv
    (hev.trans (congrArg ℓ hB).symm)).symm.trans hV
  rw [hU', hV'] at hSum
  have hEq := (two_reciprocal_poles_balance f hf hz₀ hzM s t hs ht u' v' hSum).1
  subst t
  have hR₀ : ρ (R 0) = 0 := by
    have he : f (R 0) = f z ^ n * L 0 := hLength (τ 0)
    have he' : L 0 = f u := (congrArg ℓ hA).trans heu.symm
    have hru : R 0 = z ^ n * u := hf (by rw [he, he', map_mul, map_pow])
    rw [hru, map_mul, huρ, mul_zero]
  have hR₁ : ρ (R 1) = 0 := by
    have he : f (R 1) = f z ^ n * L 1 := hLength (τ 1)
    have he' : L 1 = f v := (congrArg ℓ hB).trans hev.symm
    have hrv : R 1 = z ^ n * v := hf (by rw [he, he', map_mul, map_pow])
    rw [hrv, map_mul, hvρ, mul_zero]
  have hSq (e : Fin 6) :
      let i := (fourPairs e).1; let j := (fourPairs e).2
      ρ (R e) ^ 2 = (ρ (x' i) - ρ (x' j)) * (ρ (y' i) - ρ (y' j)) := by
    dsimp only [R, x', y', Function.comp_apply]
    have he := congrArg ρ (hSquare (τ e))
    dsimp only [τ] at he
    simp only [map_mul, map_pow, map_sub] at he
    rcases fourPairs_fourEdgeOrder σ e with hp | hp
    · simpa only [hp] using he
    · simp only [hp] at he
      linear_combination he
  have hCross : (ρ (x' 1) - ρ (x' 2)) * (ρ (y' 1) - ρ (y' 2)) ≠ 0 := by
    have h : ρ (R 3) ^ 2 = (ρ (x' 1) - ρ (x' 2)) * (ρ (y' 1) - ρ (y' 2)) := hSq 3
    rw [← h]
    exact pow_ne_zero 2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hUnit 3 (by decide) (by decide)))
  have hZero₀ : (ρ (x' 1) - ρ (x' 0)) * (ρ (y' 1) - ρ (y' 0)) = 0 := by
    have h : ρ (R 0) ^ 2 = (ρ (x' 0) - ρ (x' 1)) * (ρ (y' 0) - ρ (y' 1)) := hSq 0
    rw [hR₀] at h
    linear_combination -h
  have hZero₁ : (ρ (x' 2) - ρ (x' 0)) * (ρ (y' 2) - ρ (y' 0)) = 0 := by
    have h : ρ (R 1) ^ 2 = (ρ (x' 0) - ρ (x' 2)) * (ρ (y' 0) - ρ (y' 2)) := hSq 1
    rw [hR₁] at h
    linear_combination -h
  have hWreg (e : Fin 6) (h₀ : e ≠ 0) (h₁ : e ≠ 1) :
      W (fourPairs e).1 (fourPairs e).2 ∈ f.range := hW' e ▸ hRegular e h₀ h₁
  have hW3 (i : Fin 4) : W 3 i ∈ f.range := by
    fin_cases i
    · change w (σ 3) (σ 0) ∈ f.range
      rw [hSym (σ 3) (σ 0)]
      exact hWreg 2 (by decide) (by decide)
    · change w (σ 3) (σ 1) ∈ f.range
      rw [hSym (σ 3) (σ 1)]
      exact hWreg 4 (by decide) (by decide)
    · change w (σ 3) (σ 2) ∈ f.range
      rw [hSym (σ 3) (σ 2)]
      exact hWreg 5 (by decide) (by decide)
    · change w (σ 3) (σ 3) ∈ f.range
      rw [hDiag]
      exact f.range.zero_mem
  have hX' : (∑ i, ρ (x' i)) = 0 := by
    change (∑ i, (ρ ∘ x) (σ i)) = 0
    rw [Equiv.sum_comp σ]
    simpa only [map_sum, map_zero] using congrArg ρ hX
  have hY' : (∑ i, ρ (y' i)) = 0 := by
    change (∑ i, (ρ ∘ y) (σ i)) = 0
    rw [Equiv.sum_comp σ]
    simpa only [map_sum, map_zero] using congrArg ρ hY
  have hI' : (∑ i, ρ (x' i) * ρ (y' i)) = 0 :=
    (Equiv.sum_comp σ (fun i => ρ (x i) * ρ (y i))).trans hI
  exact transverse_adjacent_four_poles_false_of_shape D hz m d n s hn hs u' v' ω x' y' W
    hD hTrans hX' hY' hI' hZero₀ hZero₁ hCross
    ((hW' 0).trans hU') ((hW' 1).trans hV') (hSym _ _)
    (hWreg 3 (by decide) (by decide)) (hWreg 4 (by decide) (by decide))
    (hWreg 2 (by decide) (by decide)) hW3
    (fun i => (hPlus (σ i)).trans ((Equiv.sum_comp σ (fun j => (X j - X (σ i)) * w (σ i) j ^ 3)).symm))
    (fun i => (hMinus (σ i)).trans ((Equiv.sum_comp σ (fun j => (Y j - Y (σ i)) * w (σ i) j ^ 3)).symm))

end SaariVerification
