import SaariVerification.DVRUniformizerOrder

namespace SaariVerification

set_option maxHeartbeats 3800000 in
/-- A regular rotating circular acceleration at a tangent place
preserves every uniformizer power dividing the position. -/
theorem tangent_weighted_circular_acceleration_factor
    {k A F : Type*} [Field k] [CommRing A] [Field F] [Algebra A F] [Algebra k F]
    (D : Derivation k F F) {z : A} (hz : algebraMap A F z ≠ 0)
    (b ω γ : A) (n : ℤ) (u : A) :
    let f := algebraMap A F
    let T (v : F) := D v + f ω * v
    (∀ a, D (f a) ∈ f.range) → D (f z) = f (z * b) →
    ∃ v : A, T (T (f z ^ n * f u)) - f γ * T (f z ^ n * f u) = f z ^ n * f v := by
  intro f T hReg hD
  have hReg' (a : A) : ∃ v : A, D (f a) = f v := by
    obtain ⟨v, hv⟩ := hReg a
    exact ⟨v, hv.symm⟩
  have hT (a : A) : ∃ v : A, T (f z ^ n * f a) = f z ^ n * f v := by
    obtain ⟨v, hv⟩ := tangent_derivation_uniformizer_term D hReg' hz hD a n
    refine ⟨v + ω * a, ?_⟩
    change D (f z ^ n * f a) + f ω * (f z ^ n * f a) = _
    rw [hv, map_add, map_mul]
    ring
  obtain ⟨v, hv⟩ := hT u
  obtain ⟨w, hw⟩ := hT v
  refine ⟨w - γ * v, ?_⟩
  rw [hv, hw, map_sub, map_mul]
  ring

/-- In a tangent chart, the weighted acceleration cannot have a smaller
order than the corresponding circular position. -/
theorem tangent_weighted_circular_force_order_ge
    {k A F : Type*} [Field k] [CommRing A] [IsLocalRing A] [Field F]
    [Algebra A F] [Algebra k F]
    (D : Derivation k F F) {z : A} (hz : algebraMap A F z ≠ 0)
    (hM : z ∈ IsLocalRing.maximalIdeal A)
    (b ω γ u : A) (n m : ℤ) :
    let f := algebraMap A F
    let T (v : F) := D v + f ω * v
    Function.Injective f → (∀ a, D (f a) ∈ f.range) → D (f z) = f (z * b) →
    HasUniformizerOrder f z (T (T (f z ^ n * f u)) - f γ * T (f z ^ n * f u)) m → n ≤ m := by
  intro f T hf hReg hDz hOrder
  obtain ⟨v, hv⟩ := tangent_weighted_circular_acceleration_factor D hz b ω γ n u hReg hDz
  have he : f z ^ (-n) * (T (T (f z ^ n * f u)) - f γ * T (f z ^ n * f u)) ∈ f.range := by
    rw [hv, ← mul_assoc, ← zpow_add₀ hz, neg_add_cancel, zpow_zero, one_mul]
    exact ⟨v, rfl⟩
  have hBound := ((hOrder.scale hz (-n)).regular_iff hf hz hM).mp he
  omega

end SaariVerification
