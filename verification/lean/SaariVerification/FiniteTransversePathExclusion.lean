import SaariVerification.FiniteTransversePathMiddleMaximal
import SaariVerification.FiniteTransversePathEndOrders
import SaariVerification.FiniteTransversePathCriticalNewtonian

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3900 in
set_option maxHeartbeats 11100000 in
/-- A varying finite transverse alternating path is incompatible
with the exact relative Newtonian equations and regular signed potential. -/
theorem finite_transverse_path_false_of_relative_equations {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0)
    (r x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (y 0)) (hLarge₁ : IsUnit (x 1)) (hLarge₂ : IsUnit (y 2))
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, PowerSeries.constantCoeff K (r i) = 0) :
    let L := K⸨X⸩
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 3) := (f (r i))⁻¹ ^ 3
    ρ (y 0) + ρ (y 2) ≠ 0 →
    (∀ i, x i * y i = r i ^ 2) →
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = alternatingPathRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = alternatingPathRelativeForce (f ∘ y) W i + f (extY i)) →
    False := by
  intro L f t ρ D W hVar hSquare hPot hFX hFY
  let A := K⟦X⟧
  let z : A := PowerSeries.X
  have hz : Irreducible z := PowerSeries.X_irreducible
  have hFactors (i : Fin 3) : ∃ n : ℕ, ∃ u : Aˣ, r i = z ^ n * (u : A) := by
    obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hNonzero i) hz
    exact ⟨n, u, h.trans (mul_comm _ _)⟩
  choose n u hr using hFactors
  have hn (i : Fin 3) : 0 < n i := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := hZero i
    rw [hr i, he, pow_zero, one_mul] at h
    exact ((u i).map ρ.toMonoidHom).ne_zero h
  let orders := Finset.univ.image n
  have hOrders : orders.Nonempty := ⟨n 0, Finset.mem_image_of_mem n (Finset.mem_univ 0)⟩
  let s := orders.max' hOrders
  have hMax (i : Fin 3) : n i ≤ s := Finset.le_max' orders _ (Finset.mem_image_of_mem n (Finset.mem_univ i))
  have hs : 0 < s := (hn 0).trans_le (hMax 0)
  obtain ⟨maximizer, _, hMaximizer⟩ := Finset.mem_image.mp (Finset.max'_mem orders hOrders)
  let R (i : Fin 3) := z ^ n i * (u i : A)
  have hR (i : Fin 3) : r i = R i := hr i
  have hSq (i : Fin 3) : x i * y i = R i ^ 2 := (hSquare i).trans (congrArg (fun d : A => d ^ 2) (hR i))
  have hP : (∑ i, (f (R i))⁻¹) ∈ f.range := by simpa only [← hR] using hPot
  have hForce (p ext : Fin 3 → A)
      (h : ∀ i, D (D (f (p i))) = alternatingPathRelativeForce (f ∘ p) W i + f (ext i)) :
      ∀ i, D (D (f (p i))) =
        alternatingPathRelativeForce (f ∘ p) (fun j => (f (R j))⁻¹ ^ 3) i + f (ext i) := by
    simpa only [← hR, W] using h
  have hMiddle := finite_transverse_path_middle_order_lt_max (k := k) N s hs a ha n u hn hMax
    x y extX extY hLarge₀ hLarge₁ hLarge₂ hSq hP (hForce x extX hFX) (hForce y extY hFY)
  have hCases := alternating_path_maximal_orders f HahnSeries.ofPowerSeries_injective hz s hs n u hMax
    ⟨maximizer, hMaximizer⟩ hP
  have hEnd : n 0 = s ∧ n 2 = s ∧ ρ (u 2 : A) = -ρ (u 0 : A) := by
    rcases hCases with h | h | h | h
    · exact (hMiddle.ne h.2.1).elim
    · exact (hMiddle.ne h.2.1).elim
    · exact (hMiddle.ne h.2.1).elim
    · let e : IsLocalRing.ResidueField A ≃+* K := PowerSeries.residueFieldOfPowerSeries
      have he : e (IsLocalRing.residue A (u 2 : A)) = e (-IsLocalRing.residue A (u 0 : A)) :=
        congrArg e h.2.2.2
      rw [map_neg] at he
      exact ⟨h.1, h.2.2.1, he⟩
  let m := n 1
  have hm : 0 < m := hn 1
  let n' : Fin 3 → ℕ := ![s, m, s]
  have hn' : n = n' := funext (fun i => by fin_cases i; exacts [hEnd.1, rfl, hEnd.2.1])
  let r' (i : Fin 3) := z ^ n' i * (u i : A)
  have hR' (i : Fin 3) : r i = r' i := by simp only [r', ← hn', hr]
  have hSq' (i : Fin 3) : x i * y i = r' i ^ 2 := by rw [← hR']; exact hSquare i
  have hForce' (p ext : Fin 3 → A)
      (h : ∀ i, D (D (f (p i))) = alternatingPathRelativeForce (f ∘ p) W i + f (ext i)) :
      ∀ i, D (D (f (p i))) =
        alternatingPathRelativeForce (f ∘ p) (fun j => (f (r' j))⁻¹ ^ 3) i + f (ext i) := by
    simpa only [← hR', W] using h
  obtain ⟨hN, hm₂⟩ := finite_transverse_path_critical_orders (k := k) N s m hm hMiddle
    a ha u x y extX extY hLarge₀ hLarge₁ hLarge₂ hEnd.2.2 hVar hSq'
    (hForce' x extX hFX) (hForce' y extY hFY)
  have hTime : N = 4 * m := by omega
  let r'' (i : Fin 3) := z ^ (![2 * m, m, 2 * m] i) * (u i : A)
  have hR'' (i : Fin 3) : r i = r'' i := by
    rw [hR' i]
    change z ^ (![s, m, s] i) * (u i : A) = z ^ (![2 * m, m, 2 * m] i) * (u i : A)
    rw [hm₂]
  let E := scaledLaurentEuler (t ^ (-((4 * m : ℕ) : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
  have hE : E = D := by dsimp only [E, D]; rw [hTime]
  have hForce'' (p ext : Fin 3 → A)
      (h : ∀ i, D (D (f (p i))) = alternatingPathRelativeForce (f ∘ p) W i + f (ext i)) :
      ∀ i, E (E (f (p i))) =
        alternatingPathRelativeForce (f ∘ p) (fun j => (f (r'' j))⁻¹ ^ 3) i + f (ext i) := by
    rw [hE]
    simpa only [← hR'', W] using h
  exact finite_transverse_path_critical_newtonian_false (k := k) m hm a ha
    u x y extX extY hLarge₀ hLarge₁ hLarge₂ hEnd.2.2
    (fun i => by change x i * y i = r'' i ^ 2; rw [← hR'']; exact hSquare i)
    (by change (∑ i, (f (r'' i))⁻¹) ∈ f.range; simpa only [← hR''] using hPot)
    (hForce'' x extX hFX) (hForce'' y extY hFY)

end

end SaariVerification
