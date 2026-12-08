import SaariVerification.FiniteAttachedTriangleMaximal
import SaariVerification.MonomialTimeFactoredPosition

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3800 in
set_option maxHeartbeats 8400000 in
/-- A maximal attachment gives a nonzero scaled force for both small
incident differences. A leading difference before that force is resonant. -/
theorem finite_transverse_attached_maximal_incident_bounds {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s : ℕ) (hs : 0 < s) (a : K) (ha : a ≠ 0)
    (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (hMax : ∀ i, n i ≤ s) (hAtt : n 3 = s)
    (u : Fin 4 → K⟦X⟧ˣ)
    (y ext : Fin 3 → K⟦X⟧) (v : Fin 2 → K⟦X⟧ˣ)
    (hLarge : IsUnit (y 2)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i : Fin 2, y i.castSucc = z ^ (2 * n i.castSucc.castSucc) * (v i : A)) →
    (∀ i, D (D (f (y i))) =
      attachedTriangleRelativeForce (f ∘ y) (fun j => (f (r j))⁻¹ ^ 3) i + f (ext i)) →
    ∀ i : Fin 2, 2 * n i.castSucc.castSucc + 3 * s ≤ 2 * N ∧
      (2 * n i.castSucc.castSucc + 3 * s < 2 * N → 2 * n i.castSucc.castSucc = N) := by
  intro A L z f t D r hy hForce
  let ρ := PowerSeries.constantCoeff K
  let δ := IsLocalRing.residue A
  let b : IsLocalRing.ResidueField A ≃+* K := PowerSeries.residueFieldOfPowerSeries
  have hb (d : A) : b (δ d) = ρ d := rfl
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : g z = t := PowerSeries.coe_X
  have hzδ : δ z = 0 := by
    apply b.injective
    change b (δ z) = b 0
    rw [hb, map_zero]
    exact PowerSeries.constantCoeff_X
  have hyδ (i : Fin 2) : δ (y i.castSucc) = 0 := by
    rw [hy i, map_mul, map_pow, hzδ, zero_pow (by have h := hn i.castSucc.castSucc; omega), zero_mul]
  let w := attachedTriangleScaledWeight z s n u
  let force (i : Fin 3) := attachedTriangleRelativeForce y w i + z ^ (3 * s) * ext i
  have hScaled (i : Fin 3) : f (force i) = t ^ (3 * s) * D (D (f (y i))) := by
    simpa only [hz] using attached_triangle_scaled_accelerations g D (hz.symm ▸ ht)
      s n hMax u y ext hForce i
  have hRes (i : Fin 2) : ρ (force i.castSucc) = -ρ (y 2) * (ρ (u 3 : A))⁻¹ ^ 3 := by
    have h := attached_triangle_scaled_minus_residues hzδ s hs n hAtt u y ext (hyδ 0) (hyδ 1) i
    change δ (force i.castSucc) = -δ (y 2) * (δ (u 3 : A))⁻¹ ^ 3 at h
    have he : b (δ (force i.castSucc)) = b (-δ (y 2) * (δ (u 3 : A))⁻¹ ^ 3) :=
      congrArg (fun c : IsLocalRing.ResidueField A => b c) h
    rw [map_mul b, map_neg b, map_pow b, map_inv₀ b, hb, hb, hb] at he
    exact he
  have hResNZ (i : Fin 2) : ρ (force i.castSucc) ≠ 0 := by
    rw [hRes i]
    exact mul_ne_zero (neg_ne_zero.mpr (hLarge.map ρ).ne_zero)
      (pow_ne_zero 3 (inv_ne_zero ((u 3).map ρ.toMonoidHom).ne_zero))
  have hLift (i : Fin 2) : f (force i.castSucc) =
      t ^ (3 * s) * D (D (f (z ^ (2 * n i.castSucc.castSucc) * (v i : A)))) := by
    rw [← hy i]
    exact hScaled i.castSucc
  have hBound (i : Fin 2) : 2 * n i.castSucc.castSucc + 3 * s ≤ 2 * N :=
    monomial_time_factored_position_order_le (k := k) N (3 * s) (2 * n i.castSucc.castSucc)
      a (v i : A) (force i.castSucc) (hLift i) (hResNZ i)
  have hResonant (i : Fin 2) (h : 2 * n i.castSucc.castSucc + 3 * s < 2 * N) :
      2 * n i.castSucc.castSucc = N :=
    monomial_time_factored_position_resonance (k := k) N (3 * s) (2 * n i.castSucc.castSucc)
      (by have h := hn i.castSucc.castSucc; omega) a ha (v i : A) (force i.castSucc)
      ((v i).map ρ.toMonoidHom).ne_zero (hLift i) h
  exact fun i => ⟨hBound i, hResonant i⟩

/-- If one incident edge shares the maximal attachment order, the
two incident length orders coincide and determine the time order. -/
theorem finite_transverse_attached_maximal_incident_orders
    (N s : ℕ) (hs : 0 < s) (n : Fin 4 → ℕ) (hMax : ∀ i, n i ≤ s)
    (hIncident : n 0 = s ∨ n 1 = s)
    (hBounds : ∀ i : Fin 2, 2 * n i.castSucc.castSucc + 3 * s ≤ 2 * N ∧
      (2 * n i.castSucc.castSucc + 3 * s < 2 * N → 2 * n i.castSucc.castSucc = N)) :
    n 0 = s ∧ n 1 = s ∧ 5 * s = 2 * N := by
  have hB₀ : 2 * n 0 + 3 * s ≤ 2 * N := (hBounds 0).1
  have hB₁ : 2 * n 1 + 3 * s ≤ 2 * N := (hBounds 1).1
  have hTime : 5 * s = 2 * N := by
    apply le_antisymm
    · rcases hIncident with h | h <;> omega
    · apply le_of_not_gt
      intro hLt
      rcases hIncident with h | h
      · have hR : 2 * n 0 = N := (hBounds 0).2 (by change 2 * n 0 + 3 * s < 2 * N; omega)
        omega
      · have hR : 2 * n 1 = N := (hBounds 1).2 (by change 2 * n 1 + 3 * s < 2 * N; omega)
        omega
  have hEnd (i : Fin 2) : n i.castSucc.castSucc = s := by
    have hLe := hMax i.castSucc.castSucc
    apply le_antisymm hLe
    apply le_of_not_gt
    intro h
    have hN := (hBounds i).2 (by omega)
    omega
  exact ⟨hEnd 0, hEnd 1, hTime⟩

end

end SaariVerification
