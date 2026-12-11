import SaariVerification.InfinityAdjacentOrderedTangent
import SaariVerification.AdjacentBoundaryLabeling

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 14500000 in
/-- Relabel the two adjacent vanishing lengths as edges `01` and `02`
while preserving the signs, potential and tangent residue variations. -/
theorem infinity_adjacent_tangent_false_of_lengths {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsFractionRing A F] [IsScalarTower k A F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D : Derivation k F F) (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (m : ℤ) (n : ℕ) (hn : 0 < n) (ω : F)
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F) (ℓ : Fin 6 → F) (r : Fin 6 → A)
    (a b pivot : Fin 6) (hab : a ≠ b)
    (hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)
    (U : k) (hU : U ≠ 0) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ u, f (D₀ u) = f z ^ m * D (f u)) → D₀ z = z * c →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ (x i) * ρ (y i)) = 0 →
    (∀ e, f (r e) = f z ^ n * ℓ e) →
    (∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      r e ^ 2 = (x i - x j) * (y i - y j)) →
    (∀ e, e ≠ a → e ≠ b → IsUnit (r e)) →
    (∃ u : A, u ≠ 0 ∧ ρ u = 0 ∧ f u = ℓ a) → (∃ v : A, v ≠ 0 ∧ ρ v = 0 ∧ f v = ℓ b) →
    (∑ e, (ℓ e)⁻¹) = algebraMap k F U →
    (∃ i, d₀ (ρ (r i) / ρ (r pivot)) ≠ 0) →
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) →
    (∀ e, w (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) → False := by
  intro f ρ X Y P M hD hDz hX hY hI hLength hSquare hPoles hu hv hPot hVar hSym hDiag hW hPlus hMinus
  obtain ⟨σ, ha, hb⟩ := adjacent_four_edges_reindexed a b hab hAdj
  let τ := fourEdgeOrder σ
  let R := r ∘ τ
  let L := ℓ ∘ τ
  let W (i j : Fin 4) := w (σ i) (σ j)
  let x' := x ∘ σ
  let y' := y ∘ σ
  have hA : τ 0 = a := ha
  have hB : τ 1 = b := hb
  have hUnits (e : Fin 6) (h₀ : e ≠ 0) (h₁ : e ≠ 1) : IsUnit (R e) :=
    hPoles (τ e) (hA ▸ τ.injective.ne h₀) (hB ▸ τ.injective.ne h₁)
  have hW' (e : Fin 6) : W (fourPairs e).1 (fourPairs e).2 = (L e)⁻¹ := by
    have he := hW (τ e)
    dsimp only [τ] at he
    change w (σ (fourPairs e).1) (σ (fourPairs e).2) = (ℓ (τ e))⁻¹
    rcases fourPairs_fourEdgeOrder σ e with hp | hp
    · simpa only [hp] using he
    · simpa only [hp, hSym (σ (fourPairs e).2) (σ (fourPairs e).1)] using he
  have hSq (e : Fin 6) :
      let i := (fourPairs e).1; let j := (fourPairs e).2
      R e ^ 2 = (x' i - x' j) * (y' i - y' j) := by
    dsimp only [R, x', y', Function.comp_apply]
    have he := hSquare (τ e)
    dsimp only [τ] at he
    rcases fourPairs_fourEdgeOrder σ e with hp | hp
    · simpa only [hp] using he
    · simp only [hp] at he
      linear_combination he
  have hPot' : (∑ e, (L e)⁻¹) = algebraMap k F U := (Equiv.sum_comp τ (fun e => (ℓ e)⁻¹)).trans hPot
  have hVar' : ∃ i, d₀ (ρ (R i) / ρ (R (τ.symm pivot))) ≠ 0 := by
    obtain ⟨i, hi⟩ := hVar
    refine ⟨τ.symm i, ?_⟩
    simpa only [R, Function.comp_apply, Equiv.apply_symm_apply] using hi
  exact infinity_adjacent_ordered_tangent_false (B₀ := B₀) D D₀ d₀ hd₀ hDim hz c m n hn ω
    x' y' W L R (τ.symm pivot) U hU hD hDz
    ((Equiv.sum_comp σ x).trans hX) ((Equiv.sum_comp σ y).trans hY)
    ((Equiv.sum_comp σ (fun i => ρ (x i) * ρ (y i))).trans hI)
    (fun e => hLength (τ e)) hSq hUnits
    (by simpa only [L, Function.comp_apply, hA] using hu) (by simpa only [L, Function.comp_apply, hB] using hv)
    hPot' hVar' (fun i j => hSym (σ i) (σ j)) (fun i => hDiag (σ i)) hW'
    (fun i => (hPlus (σ i)).trans ((Equiv.sum_comp σ (fun j => (X j - X (σ i)) * w (σ i) j ^ 3)).symm))
    (fun i => (hMinus (σ i)).trans ((Equiv.sum_comp σ (fun j => (Y j - Y (σ i)) * w (σ i) j ^ 3)).symm))

end SaariVerification
