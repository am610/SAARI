import SaariVerification.InfinityAdjacentTangentWeights
import SaariVerification.InfinityAdjacentRatioPivot
import SaariVerification.TwoReciprocalPoleBalance

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 260000 in
set_option maxRecDepth 4550 in
set_option maxHeartbeats 16700000 in
/-- In the ordered tangent chart, the potential balances the two
vanishing lengths. The pole square between their outer ends determines
opposite circular orientations, and either orientation is impossible. -/
theorem infinity_adjacent_ordered_tangent_false {k A B₀ F : Type u}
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
    {z : A} (hz : Irreducible z) (b : A) (m : ℤ) (n : ℕ) (hn : 0 < n)
    (ω : F) (x y : Fin 4 → A) (W : Fin 4 → Fin 4 → F) (ℓ : Fin 6 → F) (R : Fin 6 → A)
    (p : Fin 6) (U : k) (hU : U ≠ 0) :
    let ρ := IsLocalRing.residue A
    let f := algebraMap A F
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ a, f (D₀ a) = f z ^ m * D (f a)) → D₀ z = z * b →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ (x i) * ρ (y i)) = 0 →
    (∀ e, f (R e) = f z ^ n * ℓ e) →
    (∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      R e ^ 2 = (x i - x j) * (y i - y j)) →
    (∀ e, e ≠ 0 → e ≠ 1 → IsUnit (R e)) →
    (∃ u : A, u ≠ 0 ∧ ρ u = 0 ∧ f u = ℓ 0) → (∃ v : A, v ≠ 0 ∧ ρ v = 0 ∧ f v = ℓ 1) →
    (∑ e, (ℓ e)⁻¹) = algebraMap k F U →
    (∃ i, d₀ (ρ (R i) / ρ (R p)) ≠ 0) →
    (∀ i j, W i j = W j i) → (∀ i, W i i = 0) →
    (∀ e, W (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * W i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * W i j ^ 3) → False := by
  intro ρ f X Y P M hD hDz hx hy hI hR hSq hUnit hZero₀ hZero₁ hPot hVar hSym hDiag hW hX hY
  let fₐ : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  have hf := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  let Z := f z
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
  let e : Fin 4 → Fin 6 := ![3, 2, 4, 5]
  let r (i : Fin 4) : Aˣ := (hUnit (e i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)).unit
  have hr (i : Fin 4) : (r i : A) = R (e i) := IsUnit.unit_spec _
  have hCompl (i : Fin 4) : (ℓ (e i))⁻¹ = Z ^ n * f (↑(r i)⁻¹ : A) := by
    have he := hR (e i)
    rw [← hr i] at he
    rw [map_units_inv, he, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hz₀), one_mul]
  obtain ⟨a, ha, haρ, haMap⟩ := hZero₀
  obtain ⟨b', hb, hbρ, hbMap⟩ := hZero₁
  have hFact (a : A) (ha : a ≠ 0) (haρ : ρ a = 0) : ∃ (s : ℕ) (u : Aˣ), 0 < s ∧ a = z ^ s * (u : A) := by
    obtain ⟨s, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hz
    have hs : 0 < s := by
      by_cases he : s = 0
      · rw [hu, he, pow_zero, mul_one] at haρ
        exact ((u.map ρ.toMonoidHom).ne_zero haρ).elim
      · exact Nat.pos_of_ne_zero he
    exact ⟨s, u, hs, hu.trans (mul_comm _ _)⟩
  obtain ⟨s, u, hs, hu⟩ := hFact a ha haρ
  obtain ⟨t, v, ht, hv⟩ := hFact b' hb hbρ
  have hLen₀ : ℓ 0 = Z ^ s * f (u : A) := by rw [← haMap, hu, map_mul, map_pow]
  have hLen₁ : ℓ 1 = Z ^ t * f (v : A) := by rw [← hbMap, hv, map_mul, map_pow]
  have hInv₀ : (ℓ 0)⁻¹ = Z ^ (-(s : ℤ)) * f (↑u⁻¹ : A) := by
    rw [hLen₀, zpow_neg, zpow_natCast, map_units_inv, mul_inv]
  have hInv₁ : (ℓ 1)⁻¹ = Z ^ (-(t : ℤ)) * f (↑v⁻¹ : A) := by
    rw [hLen₁, zpow_neg, zpow_natCast, map_units_inv, mul_inv]
  have hTail (i : Fin 4) : (ℓ (e i))⁻¹ ∈ f.range := by
    exact ⟨z ^ n * (↑(r i)⁻¹ : A), by rw [map_mul, map_pow, hCompl]⟩
  have hSum : (∑ e, (ℓ e)⁻¹) = (ℓ 0)⁻¹ + (ℓ 1)⁻¹ + (ℓ 2)⁻¹ + (ℓ 3)⁻¹ + (ℓ 4)⁻¹ + (ℓ 5)⁻¹ := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (ℓ 0)⁻¹ + ((ℓ 1)⁻¹ + ((ℓ 2)⁻¹ + ((ℓ 3)⁻¹ + ((ℓ 4)⁻¹ + (ℓ 5)⁻¹)))) = _
    ring
  have hBoth : (ℓ 0)⁻¹ + (ℓ 1)⁻¹ ∈ f.range := by
    have hP : (∑ e, (ℓ e)⁻¹) ∈ f.range := ⟨algebraMap k A U, (fₐ.commutes U).trans hPot.symm⟩
    have hDiff : (ℓ 0)⁻¹ + (ℓ 1)⁻¹ = (∑ e, (ℓ e)⁻¹) -
        (((ℓ (e 1))⁻¹ + (ℓ (e 0))⁻¹) + ((ℓ (e 2))⁻¹ + (ℓ (e 3))⁻¹)) := by
      rw [hSum]
      change (ℓ 0)⁻¹ + (ℓ 1)⁻¹ = _ - (((ℓ 2)⁻¹ + (ℓ 3)⁻¹) + ((ℓ 4)⁻¹ + (ℓ 5)⁻¹))
      ring
    rw [hDiff]
    exact f.range.sub_mem hP (f.range.add_mem (f.range.add_mem (hTail 1) (hTail 0))
      (f.range.add_mem (hTail 2) (hTail 3)))
  have hTime := (two_reciprocal_poles_balance f hf hz₀ hz.not_isUnit s t hs ht u⁻¹ v⁻¹
    (by rwa [← hInv₀, ← hInv₁])).1
  subst t
  have hR₀ : R 0 = z ^ (s + n) * (u : A) := hf (by rw [hR, hLen₀, map_mul, map_pow, pow_add]; ring)
  have hR₁ : R 1 = z ^ (s + n) * (v : A) := hf (by rw [hR, hLen₁, map_mul, map_pow, pow_add]; ring)
  have hZeroR₀ : ρ (R 0) = 0 := by rw [hR₀, map_mul, map_pow, hzρ, zero_pow (by omega : s + n ≠ 0), zero_mul]
  have hZeroR₁ : ρ (R 1) = 0 := by rw [hR₁, map_mul, map_pow, hzρ, zero_pow (by omega : s + n ≠ 0), zero_mul]
  have hR₃ : ρ (R 3) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hUnit 3 (by decide) (by decide))
  have hRatio : ∃ i, d₀ (ρ (r i : A) / ρ (r 0 : A)) ≠ 0 := by
    obtain ⟨i, hi⟩ := infinity_adjacent_pole_ratios_vary_from_any_pivot d₀ (ρ ∘ R) p hZeroR₀ hZeroR₁ hR₃ hVar
    exact ⟨i, by rw [hr i, hr 0]; fin_cases i <;> exact hi⟩
  have hWSum : W 0 1 + W 0 2 + W 0 3 + W 1 2 + W 1 3 + W 2 3 = algebraMap k F U := by
    rw [show W 0 1 = _ from hW 0, show W 0 2 = _ from hW 1, show W 0 3 = _ from hW 2,
      show W 1 2 = _ from hW 3, show W 1 3 = _ from hW 4, show W 2 3 = _ from hW 5]
    exact hSum.symm.trans hPot
  obtain ⟨w, hw, h01, h10, h02, h20, hWeak, hPotential⟩ :=
    infinity_adjacent_tangent_weight_data fₐ hf hz₀ s n u v r U W hSym hDiag
      ((hW 0).trans hInv₀) ((hW 1).trans hInv₁) ((hW 3).trans (hCompl 0)) ((hW 2).trans (hCompl 1))
      ((hW 4).trans (hCompl 2)) ((hW 5).trans (hCompl 3)) hWSum
  have hSq₀ : (x 1 - x 0) * (y 1 - y 0) = z ^ (2 * (s + n)) * (u : A) ^ 2 := by
    have h := hSq 0
    change R 0 ^ 2 = (x 0 - x 1) * (y 0 - y 1) at h
    rw [hR₀, mul_pow, ← pow_mul, Nat.mul_comm (s + n) 2] at h
    linear_combination -h
  have hSq₁ : (x 2 - x 0) * (y 2 - y 0) = z ^ (2 * (s + n)) * (v : A) ^ 2 := by
    have h := hSq 1
    change R 1 ^ 2 = (x 0 - x 2) * (y 0 - y 2) at h
    rw [hR₁, mul_pow, ← pow_mul, Nat.mul_comm (s + n) 2] at h
    linear_combination -h
  have hOuter (i : Fin 4) : let p := (![ (1, 2), (3, 0), (3, 1), (3, 2)] : Fin 4 → Fin 4 × Fin 4) i
      (r i : A) ^ 2 = (x p.1 - x p.2) * (y p.1 - y p.2) := by
    intro p
    rw [hr]
    fin_cases i
    · exact hSq 3
    · change R 2 ^ 2 = (x 3 - x 0) * (y 3 - y 0)
      have he : R 2 ^ 2 = (x 0 - x 3) * (y 0 - y 3) := hSq 2
      linear_combination he
    · change R 4 ^ 2 = (x 3 - x 1) * (y 3 - y 1)
      have he : R 4 ^ 2 = (x 1 - x 3) * (y 1 - y 3) := hSq 4
      linear_combination he
    · change R 5 ^ 2 = (x 3 - x 2) * (y 3 - y 2)
      have he : R 5 ^ 2 = (x 2 - x 3) * (y 2 - y 3) := hSq 5
      linear_combination he
  have hO₀ : (ρ (x 1) - ρ (x 0)) * (ρ (y 1) - ρ (y 0)) = 0 := by
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * (s + n) ≠ 0), zero_mul] using congrArg ρ hSq₀
  have hO₁ : (ρ (x 2) - ρ (x 0)) * (ρ (y 2) - ρ (y 0)) = 0 := by
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * (s + n) ≠ 0), zero_mul] using congrArg ρ hSq₁
  have hCross : (ρ (x 1) - ρ (x 2)) * (ρ (y 1) - ρ (y 2)) ≠ 0 := by
    have he : R 3 ^ 2 = (x 1 - x 2) * (y 1 - y 2) := hSq 3
    have h : ρ (R 3) ^ 2 = (ρ (x 1) - ρ (x 2)) * (ρ (y 1) - ρ (y 2)) := by
      simpa only [map_pow, map_mul, map_sub] using congrArg ρ he
    rw [← h]
    exact pow_ne_zero 2 hR₃
  rcases infinity_adjacent_circular_orientation (ρ ∘ x) (ρ ∘ y) hO₀ hO₁ hCross with h | h
  · apply infinity_adjacent_false_of_weighted_tangent_chart (B₀ := B₀) D D₀ d₀ hd₀ hDim hz b m s n hs hn ω
      x y w u v r U hU W hD hDz ?_ ?_ hSq₀ hSq₁ hx hy hI hOuter hPotential h01 h10 h02 h20 hWeak hRatio hw hX hY
    · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact h.1.1)
    · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact h.2.1)
  · apply infinity_adjacent_false_of_weighted_tangent_chart (B₀ := B₀) D D₀ d₀ hd₀ hDim hz b m s n hs hn (-ω)
      y x w u v r U hU W hD hDz ?_ ?_ ?_ ?_ hy hx ?_ ?_ hPotential h01 h10 h02 h20 hWeak hRatio hw hY ?_
    · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact h.1.1)
    · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact h.2.1)
    · rwa [mul_comm]
    · rwa [mul_comm]
    · exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans hI
    · intro i p
      rw [mul_comm]
      exact hOuter i
    · simpa only [neg_neg] using hX

end SaariVerification
