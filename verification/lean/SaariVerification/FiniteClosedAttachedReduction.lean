import SaariVerification.FiniteClosedAttachedOrderReduction
import SaariVerification.FiniteTransverseAttachedUniformNewtonian
import SaariVerification.FiniteTransverseAttachedOppositeNewtonian
import SaariVerification.FiniteAlternatingPathCritical

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4300 in
set_option maxHeartbeats 12500000 in
/-- An exact finite closed attached triangle must have common
inner orders and cancellation of its leading exterior plus force. -/
theorem finite_closed_attached_uniform_cancellation_of_relative_equations {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (r : Fin 4 → K⟦X⟧)
    (x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (x 0)) (hLarge₁ : IsUnit (x 1))
    (hLarge₂ : IsUnit (x 1 - x 0)) (hLargeA : IsUnit (y 2))
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, PowerSeries.constantCoeff K (r i) = 0) :
    let L := K⸨X⸩
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 4) := (f (r i))⁻¹ ^ 3
    x 0 * y 0 = r 0 ^ 2 → x 1 * y 1 = r 1 ^ 2 →
    (x 1 - x 0) * (y 1 - y 0) = r 2 ^ 2 → y 2 * x 2 = r 3 ^ 2 →
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y) W i + f (extY i)) →
    ∃ (s d : ℕ) (u : Fin 4 → K⟦X⟧ˣ), 0 < d ∧ d < s ∧
      (∀ i, r i = (PowerSeries.X : K⟦X⟧) ^ (![s, s, s, d] : Fin 4 → ℕ) i * (u i : K⟦X⟧)) ∧
      ρ (x 0) * (ρ (u 0 : K⟦X⟧))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : K⟦X⟧))⁻¹ ^ 3 = 0 := by
  intro L f t ρ D W h₀ h₁ h₂ h₃ hPot hFX hFY
  let A := K⟦X⟧
  let z : A := PowerSeries.X
  have hz : Irreducible z := PowerSeries.X_irreducible
  have hFactors (i : Fin 4) : ∃ n : ℕ, ∃ u : Aˣ, r i = z ^ n * (u : A) := by
    obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hNonzero i) hz
    exact ⟨n, u, h.trans (mul_comm _ _)⟩
  choose n u hr using hFactors
  have hn (i : Fin 4) : 0 < n i := by
    apply Nat.pos_of_ne_zero
    intro h
    have he := hZero i
    rw [hr i, h, pow_zero, one_mul] at he
    exact ((u i).map ρ.toMonoidHom).ne_zero he
  let orders := Finset.univ.image n
  have hOrders : orders.Nonempty := ⟨n 0, Finset.mem_image_of_mem n (Finset.mem_univ 0)⟩
  let s := orders.max' hOrders
  have hMax (i : Fin 4) : n i ≤ s := Finset.le_max' orders _ (Finset.mem_image_of_mem n (Finset.mem_univ i))
  have hs : 0 < s := (hn 0).trans_le (hMax 0)
  obtain ⟨maximizer, _, hMaximizer⟩ := Finset.mem_image.mp (Finset.max'_mem orders hOrders)
  obtain ⟨v₀, hy₀, hSq₀⟩ := path_small_factor (z := z) (s := n 0)
    (x 0) (y 0) hLarge₀ (u 0) (by rw [← hr]; exact h₀)
  obtain ⟨v₁, hy₁, hSq₁⟩ := path_small_factor (z := z) (s := n 1)
    (x 1) (y 1) hLarge₁ (u 1) (by rw [← hr]; exact h₁)
  obtain ⟨v₂, hy₂, hSq₂⟩ := path_small_factor (z := z) (s := n 2)
    (x 1 - x 0) (y 1 - y 0) hLarge₂ (u 2) (by rw [← hr]; exact h₂)
  obtain ⟨vA, hx₂, hSqA⟩ := path_small_factor (z := z) (s := n 3)
    (y 2) (x 2) hLargeA (u 3) (by rw [← hr]; exact h₃)
  let v : Fin 3 → Aˣ := ![v₀, v₁, v₂]
  let X : Fin 3 → A := ![x 0, x 1, x 1 - x 0]
  have hSq (i : Fin 3) : (u i.castSucc : A) ^ 2 = X i * (v i : A) := by
    fin_cases i
    · exact hSq₀.symm
    · exact hSq₁.symm
    · exact hSq₂.symm
  have hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.range := by
    simpa only [← hr] using hPot
  have hForce (p ext : Fin 3 → A)
      (h : ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p) W i + f (ext i)) :
      ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p)
        (fun j => (f (z ^ n j * (u j : A)))⁻¹ ^ 3) i + f (ext i) := by
    simpa only [← hr, W] using h
  have hCases := finite_closed_attached_orders_or_force_cancellation (k := k)
    N s hs a ha n hn hMax ⟨maximizer, hMaximizer⟩ u v vA x y extX extY hLargeA hLarge₁
    hy₀ hy₁ hy₂ hx₂ hSq₀.symm hSq₁.symm hSq₂.symm hPotential
    (hForce x extX hFX) (hForce y extY hFY)
  rcases hCases with ⟨m, hm, hTime, hCases⟩ | ⟨d, hd, hds, hOrder, hLeading⟩
  · exfalso
    subst N
    have hApply (n' : Fin 4 → ℕ) (h : n = n') (p ext : Fin 3 → A)
        (hF : ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p) W i + f (ext i)) :
        ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p)
          (fun j => (f (z ^ n' j * (u j : A)))⁻¹ ^ 3) i + f (ext i) := by
      simpa only [← h] using hForce p ext hF
    rcases hCases with h | h
    · exact finite_transverse_attached_uniform_newtonian_false (k := k) m hm a ha u v vA x y extX extY
        (by simpa only [← h] using hy₀) (by simpa only [← h] using hy₁)
        (by simpa only [← h] using hy₂) (by simpa only [← h] using hx₂)
        hSq hSqA.symm (by simpa only [← h] using hPotential)
        (hApply _ h x extX hFX) (hApply _ h y extY hFY)
    · have hDistinct : ρ (x 0) ≠ ρ (x 1) := by
        have hNZ := (hLarge₂.map ρ).ne_zero
        change ρ (x 1 - x 0) ≠ 0 at hNZ
        rw [map_sub, sub_ne_zero] at hNZ
        exact hNZ.symm
      exact finite_transverse_attached_opposite_newtonian_false (k := k) m hm a ha u v vA x y extX extY
        hDistinct (by simpa only [← h] using hy₀) (by simpa only [← h] using hy₁)
        (by simpa only [← h] using hy₂) (by simpa only [← h] using hx₂)
        hSq hSqA.symm (by simpa only [← h] using hPotential)
        (hApply _ h x extX hFX) (hApply _ h y extY hFY)
  · exact ⟨s, d, u, hd, hds, (by simpa only [hOrder] using hr), hLeading⟩

end

end SaariVerification
