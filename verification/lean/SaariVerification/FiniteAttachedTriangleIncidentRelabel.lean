import SaariVerification.FiniteAttachedTriangleIncident

namespace SaariVerification

open scoped BigOperators

private theorem attached_triangle_relative_force_swap {R : Type*} [CommRing R]
    (x : Fin 3 → R) (w : Fin 4 → R) (i : Fin 3) :
    attachedTriangleRelativeForce (x ∘ Equiv.swap 0 1) (w ∘ Equiv.swap 0 1) i =
      attachedTriangleRelativeForce x w (Equiv.swap 0 1 i) := by
  fin_cases i
  · change -2 * x 1 * w 1 - x 0 * w 0 + (x 0 - x 1) * w 2 - x 2 * w 3 =
      -x 0 * w 0 - 2 * x 1 * w 1 + (x 0 - x 1) * w 2 - x 2 * w 3
    ring
  · change -x 1 * w 1 - 2 * x 0 * w 0 + (x 1 - x 0) * w 2 - x 2 * w 3 =
      -2 * x 0 * w 0 - x 1 * w 1 + (x 1 - x 0) * w 2 - x 2 * w 3
    ring
  · change -x 1 * w 1 - x 0 * w 0 - 2 * x 2 * w 3 =
      -x 0 * w 0 - x 1 * w 1 - 2 * x 2 * w 3
    ring

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 6000000 in
/-- Exchanging the two nonincident triangle vertices covers the second
labeling of a maximal incident edge. -/
theorem finite_attached_triangle_second_incident_maximum_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (U : A) :
    let n : Fin 4 → ℕ := ![t, s, t, s]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 →
    r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) → r 3 ^ 2 = y 2 * x 2 →
    (∑ i, (f (r i))⁻¹) = f U →
    let ρ := IsLocalRing.residue A
    let p := ρ (x 0)
    let q := ρ (x 1)
    let w := ρ (y 2)
    p ≠ 0 → q ≠ 0 → w ≠ 0 →
    (d (d p) = 0 → d (d q) = 0 → d (d w) = 0 →
      d w = 0 ∧ d (p + q) = 0 ∧ (p + q) ≠ 0 ∧ d p ≠ 0) →
    False := by
  intro n r hForceX hForceY hSq₀ hSq₁ hSq₂ hSq₃ hPot ρ p q w hp hq hw hGeometry
  let σ := Equiv.swap (0 : Fin 3) 1
  let τ := Equiv.swap (0 : Fin 4) 1
  let u' := u ∘ τ
  let n' : Fin 4 → ℕ := ![s, t, t, s]
  let r' (i : Fin 4) := z ^ n' i * (u' i : A)
  have hr (i : Fin 4) : r' i = r (τ i) := by fin_cases i <;> rfl
  have hForce (g ext : Fin 3 → A)
      (hf₀ : ∀ i, Dtime (Dtime (f (g i))) = attachedTriangleRelativeForce (f ∘ g)
        (fun j => (f (r j))⁻¹ ^ 3) i + f (ext i)) :
      ∀ i, Dtime (Dtime (f ((g ∘ σ) i))) = attachedTriangleRelativeForce (f ∘ (g ∘ σ))
        (fun j => (f (r' j))⁻¹ ^ 3) i + f ((ext ∘ σ) i) := by
    intro i
    have h := attached_triangle_relative_force_swap (f ∘ g) (fun j => (f (r j))⁻¹ ^ 3) i
    rw [Function.comp_apply, Function.comp_apply, hf₀, ← h]
    simp only [Function.comp_def, hr, σ, τ]
  have hSq₂' : r' 2 ^ 2 = ((x ∘ σ) 1 - (x ∘ σ) 0) * ((y ∘ σ) 1 - (y ∘ σ) 0) := by
    change r 2 ^ 2 = (x 0 - x 1) * (y 0 - y 1)
    rw [hSq₂]
    ring
  have hPot' : (∑ i : Fin 4, (f (r' i))⁻¹) = f U := by
    simp only [hr]
    exact (Equiv.sum_comp τ (fun i => (f (r i))⁻¹)).trans hPot
  apply finite_attached_triangle_incident_maximum_false f hf Dtime D d hd hz hDz m s t ht hst hD
    u' (x ∘ σ) (y ∘ σ) (extX ∘ σ) (extY ∘ σ) U (hForce x extX hForceX) (hForce y extY hForceY)
    hSq₁ hSq₀ hSq₂' hSq₃ hPot' hq hp hw
  intro hQa hPa hWa
  obtain ⟨hW, hSum, hSumNe, hMove⟩ := hGeometry hPa hQa hWa
  have hN : d q ≠ 0 := by
    have he := hSum
    rw [map_add] at he
    exact (eq_neg_of_add_eq_zero_right he).trans_ne (neg_ne_zero.mpr hMove)
  exact ⟨hW, by rw [add_comm]; exact hSum, by rw [add_comm]; exact hSumNe, hN⟩

end SaariVerification
