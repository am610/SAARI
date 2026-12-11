import SaariVerification.FiniteTransverseAttachedMaximal
import SaariVerification.FiniteTransverseAttachedOppositeResonance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4000 in
set_option maxHeartbeats 7100000 in
/-- If the attachment and the opposite edge have maximal order, the
two weaker incident lengths have half that order and the opposite
small difference is linear in time. -/
theorem finite_transverse_attached_opposite_critical_orders {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s d : ℕ) (hd : 0 < d) (hds : d < s) (a : K) (ha : a ≠ 0)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ)
    (y ext : Fin 3 → K⟦X⟧) (hLarge : IsUnit (y 2)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let n : Fin 4 → ℕ := ![d, d, s, s]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    y 0 = z ^ (2 * d) * (v 0 : A) →
    y 1 = z ^ (2 * d) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * s) * (v 2 : A) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (ext i)) →
    N = 2 * s ∧ 2 * d = s := by
  intro A L z f t D n r hy₀ hy₁ hy₂ hFY
  have hs : 0 < s := hd.trans hds
  have hn (i : Fin 4) : 0 < n i := by fin_cases i; exacts [hd, hd, hs, hs]
  have hMax (i : Fin 4) : n i ≤ s := by fin_cases i; exacts [hds.le, hds.le, le_rfl, le_rfl]
  let b (i : Fin 2) : Aˣ := v i.castSucc
  have hy (i : Fin 2) : y i.castSucc = z ^ (2 * n i.castSucc.castSucc) * (b i : A) := by
    fin_cases i
    · exact hy₀
    · exact hy₁
  have h := finite_transverse_attached_maximal_incident_bounds (k := k)
    N s hs a ha n hn hMax rfl u y ext b hLarge hy hFY 0
  have hBound : 2 * d + 3 * s ≤ 2 * N := h.1
  have hTime := finite_transverse_attached_opposite_resonance (k := k) N s hs a ha n
    (fun i => hMax i.castSucc) rfl u v y ext hy₀ hy₁ hy₂ hFY (by omega)
  have hExact : 2 * d + 3 * s = 2 * N := by
    apply le_antisymm hBound
    apply le_of_not_gt
    intro hh
    have hR : 2 * d = N := h.2 hh
    omega
  exact ⟨hTime.symm, by omega⟩

end

end SaariVerification
