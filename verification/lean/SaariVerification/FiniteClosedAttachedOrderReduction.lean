import SaariVerification.FiniteAttachedTriangleOrders
import SaariVerification.FiniteTransverseAttachedOppositeOrders
import SaariVerification.FiniteTransverseAttachedUniformOrders

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4100 in
set_option maxHeartbeats 12700000 in
/-- A closed attached triangle either has a critical order pattern
or has common inner orders and cancellation of the leading plus force. -/
theorem finite_closed_attached_orders_or_force_cancellation {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (N s : ℕ) (hs : 0 < s) (a : K) (ha : a ≠ 0)
    (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (hMax : ∀ i, n i ≤ s) (hTop : ∃ i, n i = s)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ) (vA : K⟦X⟧ˣ)
    (x y extX extY : Fin 3 → K⟦X⟧) (hLarge : IsUnit (y 2)) (hX₁ : IsUnit (x 1)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let R (i : Fin 4) := z ^ n i * (u i : A)
    let W (i : Fin 4) := (f (R i))⁻¹ ^ 3
    y 0 = z ^ (2 * n 0) * (v 0 : A) →
    y 1 = z ^ (2 * n 1) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A) →
    x 2 = z ^ (2 * n 3) * (vA : A) →
    (u 0 : A) ^ 2 = x 0 * (v 0 : A) → (u 1 : A) ^ 2 = x 1 * (v 1 : A) →
    (u 2 : A) ^ 2 = (x 1 - x 0) * (v 2 : A) →
    (∑ i, (f (R i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y) W i + f (extY i)) →
    (∃ m : ℕ, 0 < m ∧ N = 4 * m ∧
      (n = ![2 * m, 2 * m, 2 * m, m] ∨ n = ![m, m, 2 * m, 2 * m])) ∨
      (∃ d : ℕ, 0 < d ∧ d < s ∧ n = ![s, s, s, d] ∧
        ρ (x 0) * (ρ (u 0 : A))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : A))⁻¹ ^ 3 = 0) := by
  intro A L z f t ρ D R W hy₀ hy₁ hy₂ hx₂ hSq₀ hSq₁ hSq₂ hPot hFX hFY
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have hIrred : Irreducible z := PowerSeries.X_irreducible
  have hz : z ≠ 0 := hIrred.ne_zero
  have hzρ : ρ z = 0 := PowerSeries.constantCoeff_X
  have hzδ : IsLocalRing.residue A z = 0 := by
    let b : IsLocalRing.ResidueField A ≃+* K := PowerSeries.residueFieldOfPowerSeries
    apply b.injective
    change ρ z = b 0
    rw [map_zero]
    exact hzρ
  let vSigned : Fin 3 → Aˣ := ![v 0, -v 1, v 2]
  have hSmall : (∑ i : Fin 3, z ^ (2 * n i.castSucc) * (vSigned i : A)) = 0 := by
    rw [Fin.sum_univ_three]
    change z ^ (2 * n 0) * (v 0 : A) + z ^ (2 * n 1) * (↑(-(v 1)) : A) +
      z ^ (2 * n 2) * (v 2 : A) = 0
    rw [Units.val_neg, mul_neg, ← hy₀, ← hy₁, ← hy₂]
    ring
  have hTransfer (n' : Fin 4 → ℕ) (hN : n = n') (p ext : Fin 3 → A)
      (h : ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p) W i + f (ext i)) :
      ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p)
        (fun j => (f (z ^ n' j * (u j : A)))⁻¹ ^ 3) i + f (ext i) := by
    simpa only [← hN, R, W] using h
  rcases finite_attached_triangle_length_orders f hf hz hzδ n s hs hMax hTop u vSigned hSmall hPot
    with hAll | ⟨hAttach, i, hi, d, hds, hOther⟩
  · let d := n 3
    have hd : 0 < d := hn 3
    have hS₀ : n 0 = s := hAll 0
    have hS₁ : n 1 = s := hAll 1
    have hS₂ : n 2 = s := hAll 2
    have hy0 : y 0 = z ^ (2 * s) * (v 0 : A) := by simpa only [hS₀] using hy₀
    have hy1 : y 1 = z ^ (2 * s) * (v 1 : A) := by simpa only [hS₁] using hy₁
    have hy2 : y 1 - y 0 = z ^ (2 * s) * (v 2 : A) := by simpa only [hS₂] using hy₂
    let n' : Fin 4 → ℕ := ![s, s, s, d]
    have hN : n = n' := by
      funext i
      fin_cases i
      · exact hAll 0
      · exact hAll 1
      · exact hAll 2
      · rfl
    let leading := ρ (x 0) * (ρ (u 0 : A))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : A))⁻¹ ^ 3
    have hCases : (d < s → leading ≠ 0) ∨ (d < s ∧ leading = 0) := by
      by_cases hdlt : d < s
      · by_cases hLead : leading = 0
        · exact Or.inr ⟨hdlt, hLead⟩
        · exact Or.inl (fun _ => hLead)
      · exact Or.inl (fun h => (hdlt h).elim)
    rcases hCases with hInternal | ⟨hSmall, hLead⟩
    · obtain ⟨hT, hD⟩ := finite_transverse_attached_uniform_critical_orders (k := k)
        N s d hd (hMax 3) a ha u v vA x y extX extY hLarge hInternal
        hy0 hy1 hy2 hx₂ (hTransfer n' hN x extX hFX) (hTransfer n' hN y extY hFY)
      refine Or.inl ⟨d, hd, by omega, Or.inl ?_⟩
      rw [hN, hD]
    · exact Or.inr ⟨d, hd, hSmall, hN, hLead⟩
  · let b (j : Fin 2) : Aˣ := v j.castSucc
    have hy (j : Fin 2) : y j.castSucc = z ^ (2 * n j.castSucc.castSucc) * (b j : A) := by
      fin_cases j
      · exact hy₀
      · exact hy₁
    have hBounds := finite_transverse_attached_maximal_incident_bounds (k := k)
      N s hs a ha n hn hMax hAttach u y extY b hLarge hy hFY
    have hOpposite : i = 2 := by
      fin_cases i
      · have hMax₁ := (finite_transverse_attached_maximal_incident_orders N s hs n hMax (Or.inl hi) hBounds).2.1
        have hd₁ : n 1 = d := hOther 1 (by decide)
        exact (hds.ne (hd₁.symm.trans hMax₁)).elim
      · have hMax₀ := (finite_transverse_attached_maximal_incident_orders N s hs n hMax (Or.inr hi) hBounds).1
        have hd₀ : n 0 = d := hOther 0 (by decide)
        exact (hds.ne (hd₀.symm.trans hMax₀)).elim
      · rfl
    subst i
    have h₀ : n 0 = d := hOther 0 (by decide)
    have h₁ : n 1 = d := hOther 1 (by decide)
    have hd : 0 < d := h₀ ▸ hn 0
    let n' : Fin 4 → ℕ := ![d, d, s, s]
    have hN : n = n' := by
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact hi
      · exact hAttach
    obtain ⟨hT, hD⟩ := finite_transverse_attached_opposite_critical_orders (k := k)
      N s d hd hds a ha u v y extY hLarge
      (by simpa only [h₀] using hy₀) (by simpa only [h₁] using hy₁) (by simpa only [show n 2 = s from hi] using hy₂)
      (hTransfer n' hN y extY hFY)
    refine Or.inl ⟨d, hd, by omega, Or.inr ?_⟩
    rw [hN, hD]

end

end SaariVerification
