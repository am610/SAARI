import SaariVerification.FiniteTransverseAttachedMaximal
import SaariVerification.FiniteTransverseAttachedOppositeResonance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4100 in
set_option maxHeartbeats 11000000 in
/-- A common-order triangle with a varying ratio forces the attachment
to have half that length order and the time order to be twice it. -/
theorem finite_transverse_attached_uniform_critical_orders {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s d : ℕ) (hd : 0 < d) (hds : d ≤ s) (a : K) (ha : a ≠ 0)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ) (vA : K⟦X⟧ˣ)
    (x y extX extY : Fin 3 → K⟦X⟧) (hLarge : IsUnit (y 2)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let n : Fin 4 → ℕ := ![s, s, s, d]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    let κ (i : Fin 4) := (ρ (u i : A))⁻¹ ^ 3
    (d < s → ρ (x 0) * κ 0 + ρ (x 1) * κ 1 ≠ 0) →
    y 0 = z ^ (2 * s) * (v 0 : A) →
    y 1 = z ^ (2 * s) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * s) * (v 2 : A) →
    x 2 = z ^ (2 * d) * (vA : A) →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    N = 2 * s ∧ 2 * d = s := by
  intro A L z f t ρ D n r κ hInternal hy₀ hy₁ hy₂ hx₂ hFX hFY
  have hs : 0 < s := hd.trans_le hds
  have hn (i : Fin 4) : 0 < n i := by fin_cases i; exacts [hs, hs, hs, hd]
  have hMax (i : Fin 4) : n i ≤ s := by fin_cases i; exacts [le_rfl, le_rfl, le_rfl, hds]
  have hOpp (hi : 3 * s < 2 * N) : 2 * s = N :=
    finite_transverse_attached_opposite_resonance (k := k) N s hs a ha n
      (fun i => hMax i.castSucc) rfl u v y extY hy₀ hy₁ hy₂ hFY hi
  have hLess : d < s := by
    refine lt_of_le_of_ne hds ?_
    intro he
    let b (i : Fin 2) : Aˣ := v i.castSucc
    have hy (i : Fin 2) : y i.castSucc = z ^ (2 * n i.castSucc.castSucc) * (b i : A) := by
      fin_cases i
      · exact hy₀
      · exact hy₁
    have hBounds := finite_transverse_attached_maximal_incident_bounds (k := k)
      N s hs a ha n hn hMax he u y extY b hLarge hy hFY
    obtain ⟨_, _, hTime⟩ := finite_transverse_attached_maximal_incident_orders
      N s hs n hMax (Or.inl rfl) hBounds
    have h := hOpp (by omega)
    omega
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : g z = t := PowerSeries.coe_X
  have hzρ : ρ z = 0 := PowerSeries.constantCoeff_X
  let w := attachedTriangleScaledWeight z s n u
  let F := attachedTriangleRelativeForce x w 2 + z ^ (3 * s) * extX 2
  have hScale : f F = t ^ (3 * s) * D (D (f (x 2))) := by
    simpa only [hz] using attached_triangle_scaled_accelerations g D (hz.symm ▸ ht)
      s n hMax u x extX hFX 2
  have hResidue (i : Fin 4) (hi : n i = s) : ρ (w i) = κ i := by
    change ρ (z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3) = _
    rw [hi, Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv]
  have hx₂₀ : ρ (x 2) = 0 := by
    rw [hx₂, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * d ≠ 0), zero_mul]
  have hRes : ρ F = -(ρ (x 0) * κ 0 + ρ (x 1) * κ 1) := by
    change ρ (-x 0 * w 0 - x 1 * w 1 - 2 * x 2 * w 3 + z ^ (3 * s) * extX 2) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_pow, hzρ, hx₂₀,
      zero_pow (by omega : 3 * s ≠ 0), hResidue 0 rfl, hResidue 1 rfl,
      mul_zero, zero_mul, sub_zero, add_zero]
    ring
  have hScale' : f F = t ^ (3 * s) * D (D (f (z ^ (2 * d) * (vA : A)))) := hx₂ ▸ hScale
  have hBound := monomial_time_factored_position_order_le (k := k) N (3 * s) (2 * d)
    a (vA : A) F hScale' (hRes.trans_ne (neg_ne_zero.mpr (hInternal hLess)))
  have hTime : 2 * s = N := hOpp (by omega)
  have hExact : 2 * d + 3 * s = 2 * N := by
    apply le_antisymm hBound
    apply le_of_not_gt
    intro h
    have hR := monomial_time_factored_position_resonance (k := k) N (3 * s) (2 * d)
      (by omega) a ha (vA : A) F (vA.map ρ.toMonoidHom).ne_zero hScale' h
    omega
  exact ⟨hTime.symm, by omega⟩

end

end SaariVerification
