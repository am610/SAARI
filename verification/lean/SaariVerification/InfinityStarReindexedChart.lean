import SaariVerification.InfinityStarOrderedChart

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 280000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 9000000 in
/-- Relabel a maximal-pole star and carry its two separated vanishing
lengths and the circular equations to the ordered star chart. -/
theorem infinity_star_chart_false {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsFractionRing A F] [IsScalarTower k A F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (n : ℕ) (hn : 0 < n)
    (ω : F) (X Y : Fin 4 → A) (r : Fin 6 → A) (ℓ : Fin 6 → F) (W : Fin 4 → Fin 4 → F)
    (u₀ : Aˣ) (c : Fin 6 → IsLocalRing.ResidueField A) (pivot : Fin 6)
    (S : Finset (Fin 6)) (hSize : S.card = 3) (center : Fin 4)
    (hStar : ∀ e ∈ S, (fourPairs e).1 = center ∨ (fourPairs e).2 = center)
    (I J E U₀ : k) (hI₀ : I ≠ 0) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let Z := f z
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    let U (i : Fin 4) := Z ^ (-(n : ℤ)) * f (X i)
    let V (i : Fin 4) := Z ^ (-(n : ℤ)) * f (Y i)
    (∀ a, Z ^ m * D (f a) ∈ f.range) → (∃ a, ∃ u : Aˣ, Z ^ m * D (f a) = f (u : A)) →
    ((∃ b : A, Z ^ m * D Z = f (z * b)) ∨ ∃ v : Aˣ, Z ^ m * D Z = f (v : A)) →
    (∑ i, X i) = 0 → (∑ i, Y i) = 0 → (∑ i, X i * Y i) = z ^ (2 * n) * algebraMap k A I →
    (∀ i, r i ≠ 0) → (∀ i, f (r i) = Z ^ n * ℓ i) →
    (∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      r e ^ 2 = (X i - X j) * (Y i - Y j)) →
    (∀ e, c e = ρ (u₀ : A) * ρ (r e)) → (∀ e, e ∈ S ↔ c e ≠ 0) →
    c pivot = 1 → (∃ e, c e ∉ (algebraMap k (IsLocalRing.ResidueField A)).range) →
    (∃ a b : Fin 6, a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ z ^ (n + 1) ∣ r a ∧ z ^ (n + 1) ∣ r b) →
    (∀ i j, W i j = W j i) → (∀ e, W (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹) →
    (∀ i, P (P (U i)) = ∑ j, (U j - U i) * W i j ^ 3) →
    (∀ i, M (M (V i)) = ∑ j, (V j - V i) * W i j ^ 3) →
    (∑ i, U i * V i) = algebraMap k F I →
    (∑ i, (U i * M (V i) - P (U i) * V i)) = algebraMap k F J →
    (∑ i, P (U i) * M (V i)) = algebraMap k F E →
    (∑ i, (ℓ i)⁻¹) = algebraMap k F U₀ → False := by
  intro f ρ Z P M U V hReg hPrim hMode hx hy hI hNZ hLen hSq hC hS hpiv hVar hZero
    hSym hW hX hY hIF hJ hE hU
  obtain ⟨σ, _, hOrder⟩ := star_four_edges_reindexed S hSize center hStar
  let τ := fourEdgeOrder σ
  let e : Fin 3 → Fin 6 := ![3, 5, 4]
  have hOuter (a : Fin 6) : τ a ∈ S ↔ a.val < 3 := (hOrder a).trans (by fin_cases a <;> decide)
  have hInner (a : Fin 6) (ha : a ∉ S) : ∃ i, τ (e i) = a := by
    have hi : ¬ (τ.symm a).val < 3 := by
      intro h
      exact ha (by simpa only [Equiv.apply_symm_apply] using (hOuter (τ.symm a)).mpr h)
    have he : ∃ i, e i = τ.symm a := by
      generalize τ.symm a = b at hi ⊢
      fin_cases b <;> first | contradiction | decide
    obtain ⟨i, hi⟩ := he
    exact ⟨i, (congrArg τ hi).trans (τ.apply_symm_apply a)⟩
  have hp : (τ.symm pivot).val < 3 := (hOuter _).mp
    (by simpa only [Equiv.apply_symm_apply] using (hS pivot).mpr (hpiv ▸ one_ne_zero))
  let p : Fin 3 := ⟨(τ.symm pivot).val, hp⟩
  have hp' : τ (p.castLE (by decide)) = pivot := τ.apply_symm_apply pivot
  obtain ⟨a, b, hab, ha, hb, haz, hbz⟩ := hZero
  obtain ⟨i, hi⟩ := hInner a ha
  obtain ⟨j, hj⟩ := hInner b hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans ((congrArg (τ ∘ e) h).trans hj))
  have hSq' (l : Fin 6) :
      r (τ l) ^ 2 = (X (σ (fourPairs l).1) - X (σ (fourPairs l).2)) *
        (Y (σ (fourPairs l).1) - Y (σ (fourPairs l).2)) := by
    have he := hSq (τ l)
    rcases fourPairs_fourEdgeOrder σ l with h | h
    · simpa only [show fourPairs (τ l) = _ from h] using he
    · simp only [show fourPairs (τ l) = _ from h] at he
      linear_combination he
  have hW' (l : Fin 6) : W (σ (fourPairs l).1) (σ (fourPairs l).2) = (ℓ (τ l))⁻¹ := by
    have he := hW (τ l)
    rcases fourPairs_fourEdgeOrder σ l with h | h
    · simpa only [show fourPairs (τ l) = _ from h] using he
    · simpa only [show fourPairs (τ l) = _ from h, hSym (σ (fourPairs l).2) (σ (fourPairs l).1)] using he
  refine infinity_star_ordered_chart_false (B₀ := B₀) hDim D hz m n hn ω (X ∘ σ) (Y ∘ σ)
    (r ∘ τ) (ℓ ∘ τ) (fun i j => W (σ i) (σ j)) u₀ (c ∘ τ) p I J E U₀ hI₀ hReg hPrim hMode
    ((Equiv.sum_comp σ X).trans hx) ((Equiv.sum_comp σ Y).trans hy)
    ((Equiv.sum_comp σ (fun i => X i * Y i)).trans hI) (fun l => hNZ (τ l)) (fun l => hLen (τ l))
    hSq' (fun l => hC (τ l)) (fun l hl => (hS _).mp ((hOuter l).mpr hl))
    (fun l hl => not_ne_iff.mp fun h => Nat.not_lt.mpr hl ((hOuter l).mp ((hS _).mpr h)))
    (by simpa only [Function.comp_apply, hp'] using hpiv) ?_ ?_ (fun i j => hSym (σ i) (σ j)) hW'
    ?_ ?_ ((Equiv.sum_comp σ (fun i => U i * V i)).trans hIF)
    ((Equiv.sum_comp σ (fun i => U i * M (V i) - P (U i) * V i)).trans hJ)
    ((Equiv.sum_comp σ (fun i => P (U i) * M (V i))).trans hE)
    ((Equiv.sum_comp τ (fun i => (ℓ i)⁻¹)).trans hU)
  · obtain ⟨a, ha⟩ := hVar
    exact ⟨τ.symm a, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha⟩
  · refine ⟨i, j, hij, ?_, ?_⟩
    · change z ^ (n + 1) ∣ r (τ (e i))
      rw [hi]
      exact haz
    · change z ^ (n + 1) ∣ r (τ (e j))
      rw [hj]
      exact hbz
  · intro i
    exact (hX (σ i)).trans ((Equiv.sum_comp σ (fun j => (U j - U (σ i)) * W (σ i) j ^ 3)).symm)
  · intro i
    exact (hY (σ i)).trans ((Equiv.sum_comp σ (fun j => (V j - V (σ i)) * W (σ i) j ^ 3)).symm)

end SaariVerification
