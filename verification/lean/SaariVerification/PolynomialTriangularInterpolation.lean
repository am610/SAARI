import SaariVerification.PolynomialBivariateInterpolation

namespace SaariVerification

open Polynomial

private noncomputable def consecutiveSamples (K : Type*) [Field K] (n offset : ℕ) : Finset K := by
  classical
  exact (Finset.range n).image (fun j => ((j+offset : ℕ) : K))

private theorem card_consecutiveSamples (K : Type*) [Field K] [CharZero K] (n offset : ℕ) :
    (consecutiveSamples K n offset).card = n := by
  classical
  rw [consecutiveSamples, Finset.card_image_of_injective, Finset.card_range]
  exact fun _ _ he => Nat.add_right_cancel (Nat.cast_injective he)

/-- A total-degree bound gives a triangular set of interpolation points.
Once the higher angle coefficients vanish, each additional scale slice
requires one fewer angle value. -/
theorem bivariate_zero_of_triangular_samples {K : Type*} [Field K] [CharZero K]
    (p : K[X][X]) (d : ℕ)
    (hd : ∀ k, p.coeff k ≠ 0 → (p.coeff k).natDegree + k ≤ d)
    (he : ∀ s t : ℕ, s+t ≤ d → p.eval₂ (evalRingHom ((s+1 : ℕ) : K)) (t : K) = 0) : p = 0 := by
  classical
  have top (k : ℕ) (higher : ∀ l, k < l → p.coeff l = 0) : p.coeff k = 0 := by
    by_contra hn
    have hk := hd k hn
    have hp : p.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr higher
    apply hn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (consecutiveSamples K (d-k+1) 1)
    · intro x hx
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      have hsk : s < d-k+1 := Finset.mem_range.mp hs
      have slice : p.map (evalRingHom ((s+1 : ℕ) : K)) = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (consecutiveSamples K (k+1) 0)
        · intro y hy
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
          have htk : t < k+1 := Finset.mem_range.mp ht
          simpa only [Nat.add_zero, eval_map] using he s t (by omega)
        · rw [card_consecutiveSamples]
          exact (natDegree_map_le.trans hp).trans_lt (Nat.lt_succ_self _)
      have hc := congrArg (fun q : K[X] => q.coeff k) slice
      simpa only [coeff_map, coe_evalRingHom, coeff_zero] using hc
    · rw [card_consecutiveSamples]
      omega
  have descend (r : ℕ) : ∀ k, d < k+r → p.coeff k = 0 := by
    induction r with
    | zero =>
      intro k hk
      by_contra hn
      have := hd k hn
      omega
    | succ r ih =>
      intro k hk
      apply top
      intro l hl
      exact ih l (by omega)
  apply Polynomial.ext
  intro k
  simpa only [coeff_zero] using descend (d+1) k (by omega)

theorem bivariate_eq_of_triangular_samples {K : Type*} [Field K] [CharZero K]
    (p q : K[X][X]) (d : ℕ)
    (hp : ∀ k, p.coeff k ≠ 0 → (p.coeff k).natDegree + k ≤ d)
    (hq : ∀ k, q.coeff k ≠ 0 → (q.coeff k).natDegree + k ≤ d)
    (he : ∀ s t : ℕ, s+t ≤ d →
      p.eval₂ (evalRingHom ((s+1 : ℕ) : K)) (t : K) =
      q.eval₂ (evalRingHom ((s+1 : ℕ) : K)) (t : K)) : p = q := by
  apply sub_eq_zero.mp
  apply bivariate_zero_of_triangular_samples (p-q) d
  · intro k hn
    rw [coeff_sub] at hn ⊢
    by_cases h1 : p.coeff k = 0
    · have h2 : q.coeff k ≠ 0 := fun h => hn (by rw [h1,h,sub_zero])
      simpa only [h1,zero_sub,natDegree_neg] using hq k h2
    by_cases h2 : q.coeff k = 0
    · simpa only [h2,sub_zero] using hp k h1
    have hl := hp k h1
    have hr := hq k h2
    have h := natDegree_sub_le (p.coeff k) (q.coeff k)
    omega
  · intro s t hs
    rw [eval₂_sub,he s t hs,sub_self]

end SaariVerification
