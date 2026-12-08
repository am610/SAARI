import SaariVerification.FiniteAttachedTriangleOrders
import SaariVerification.FiniteTransverseAttachedGeometry
import SaariVerification.FiniteTransverseAttachedOppositeOrders
import SaariVerification.FiniteTransverseAttachedUniformOrders

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4100 in
set_option maxHeartbeats 12700000 in
/-- The exact attached-triangle Laurent equations along a varying
finite curve force one of the two critical length-order patterns. -/
theorem finite_transverse_attached_orders_of_relative_equations {k K : Type*}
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
    ρ (x 0) / ρ (x 1) ∉ (algebraMap k K).range →
    y 0 = z ^ (2 * n 0) * (v 0 : A) →
    y 1 = z ^ (2 * n 1) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A) →
    x 2 = z ^ (2 * n 3) * (vA : A) →
    (u 0 : A) ^ 2 = x 0 * (v 0 : A) → (u 1 : A) ^ 2 = x 1 * (v 1 : A) →
    (u 2 : A) ^ 2 = (x 1 - x 0) * (v 2 : A) →
    (∑ i, (f (R i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y) W i + f (extY i)) →
    ∃ m : ℕ, 0 < m ∧ N = 4 * m ∧
      (n = ![2 * m, 2 * m, 2 * m, m] ∨ n = ![m, m, 2 * m, 2 * m]) := by
  intro A L z f t ρ D R W hVar hy₀ hy₁ hy₂ hx₂ hSq₀ hSq₁ hSq₂ hPot hFX hFY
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
    have hInternal (hds : d < s) :
        ρ (x 0) * (ρ (u 0 : A))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : A))⁻¹ ^ 3 ≠ 0 := by
      obtain ⟨P, hP⟩ := scaled_reciprocal_sum_of_regular f hf hz n u s hMax hPot
      have h := congrArg ρ hP
      rw [map_sum ρ, map_mul ρ, map_pow ρ, hzρ, zero_pow hs.ne', zero_mul, Fin.sum_univ_four] at h
      have hLead (i : Fin 4) (hi : n i = s) : ρ (z ^ (s - n i) * (↑(u i)⁻¹ : A)) =
          (ρ (u i : A))⁻¹ := by
        rw [hi, Nat.sub_self, pow_zero, one_mul, map_units_inv]
      have hEnd : ρ (z ^ (s - n 3) * (↑(u 3)⁻¹ : A)) = 0 := by
        rw [map_mul, map_pow, hzρ, zero_pow (by change s - d ≠ 0; omega), zero_mul]
      have hSum : (ρ (u 0 : A))⁻¹ + (ρ (u 1 : A))⁻¹ + (ρ (u 2 : A))⁻¹ = 0 := by
        simpa only [hLead 0 hS₀, hLead 1 hS₁, hLead 2 hS₂, hEnd, add_zero] using h
      have hβ (i : Fin 4) : ρ (u i : A) ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
      exact attached_triangle_internal_plus_force_ne_zero_of_nonconstant_ratio
        (ρ (x 0)) (ρ (x 1)) (ρ (v 0 : A)) (ρ (v 1 : A)) (ρ (u 0 : A)) (ρ (u 1 : A)) (ρ (u 2 : A))
        (hX₁.map ρ).ne_zero (hβ 0) (hβ 1) (hβ 2)
        (by simpa only [map_pow, map_mul] using congrArg ρ hSq₀)
        (by simpa only [map_pow, map_mul] using congrArg ρ hSq₁)
        (by
          have hV : ρ (v 2 : A) = ρ (v 1 : A) - ρ (v 0 : A) := by
            have hE : z ^ (2 * s) * (v 2 : A) = z ^ (2 * s) * ((v 1 : A) - (v 0 : A)) := by
              rw [← hy2, hy0, hy1, mul_sub]
            exact (congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hz) hE)).trans (map_sub ρ _ _)
          simpa only [map_pow, map_mul, map_sub, hV] using congrArg ρ hSq₂)
        hSum hVar
    obtain ⟨hT, hD⟩ := finite_transverse_attached_uniform_critical_orders (k := k)
      N s d hd (hMax 3) a ha u v vA x y extX extY hLarge hInternal
      hy0 hy1 hy2 hx₂ (hTransfer n' hN x extX hFX) (hTransfer n' hN y extY hFY)
    refine ⟨d, hd, by omega, Or.inl ?_⟩
    rw [hN, hD]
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
    refine ⟨d, hd, by omega, Or.inr ?_⟩
    rw [hN, hD]

end

end SaariVerification
