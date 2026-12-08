import SaariVerification.PotentialMinimumCritical
import SaariVerification.RectangleAtFixedInertia

namespace SaariVerification

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

private theorem shapePotential_scale (c : ℝ) (hc : 0 < c) (x y : ι → ℝ) :
    newtonPotential (fun k => c * x k) (fun k => c * y k) = newtonPotential x y / c := by
  simpa only [div_eq_mul_inv, mul_comm] using newtonPotential_coordinate_scale x y c hc.le

theorem shapeAcceleration_scale (c : ℝ) (hc : 0 < c) (x y z : ι → ℝ) (i : ι) :
    newtonAcceleration (fun k => c * x k) (fun k => c * y k) (fun k => c * z k) i =
      newtonAcceleration x y z i / c ^ 2 := by
  rw [newtonAcceleration, newtonAcceleration, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [newtonDistance_coordinate_scale x y c hc.le, mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  have he : c * (c ^ 3)⁻¹ = (c ^ 2)⁻¹ := by
    field_simp [hc.ne']
    ring
  calc
    _ = (c * (c ^ 3)⁻¹) * ((z j - z i) * (newtonDistance x y i j ^ 3)⁻¹) := by ring
    _ = _ := by rw [he]; ring

/-- Normalize a positive-inertia shape to unit inertia and rescale its
noncentral potential variation to the original inertia. -/
theorem centered_noncentral_fixedInertia_variation (I : ℝ) (x y : ι → ℝ) (hI : 0 < I)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hMoment : inertia x y = I)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (hNoncentral : ¬((∀ i, newtonAcceleration x y x i = -(newtonPotential x y / I) * x i) ∧
      (∀ i, newtonAcceleration x y y i = -(newtonPotential x y / I) * y i))) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (∑ i, X t i) = 0 ∧ (∑ i, Y t i) = 0 ∧ inertia (X t) (Y t) = I ∧
        ∀ i j, i ≠ j → (X t i, Y t i) ≠ (X t j, Y t j)) ∧
      (∀ i, DifferentiableAt ℝ (fun t => X t i) 0) ∧ (∀ i, DifferentiableAt ℝ (fun t => Y t i) 0) ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => newtonPotential (X t) (Y t)) d 0 := by
  let c := Real.sqrt I
  let k := c⁻¹
  let x' (i : ι) := k * x i
  let y' (i : ι) := k * y i
  have hc : 0 < c := Real.sqrt_pos.mpr hI
  have hk : 0 < k := inv_pos.mpr hc
  have hcSq : c ^ 2 = I := Real.sq_sqrt hI.le
  have hScale : c * k = 1 := mul_inv_cancel₀ hc.ne'
  have hkSq : k ^ 2 = I⁻¹ := by dsimp only [k]; rw [inv_pow, hcSq]
  have hDistinctScale (s : ℝ) (hs : s ≠ 0) (p q : ι → ℝ) (i j : ι)
      (h : (p i, q i) ≠ (p j, q j)) : (s * p i, s * q i) ≠ (s * p j, s * q j) := by
    intro he
    exact h (Prod.ext (mul_left_cancel₀ hs (congrArg Prod.fst he)) (mul_left_cancel₀ hs (congrArg Prod.snd he)))
  have hUnit : (x', y') ∈ centeredUnitShapeSet ι := by
    refine ⟨?_, ?_, ?_, fun i j hij => hDistinctScale k hk.ne' x y i j (hDistinct i j hij)⟩
    · simp only [x', ← Finset.mul_sum, hx, mul_zero]
    · simp only [y', ← Finset.mul_sum, hy, mul_zero]
    · dsimp only [x', y']
      rw [inertia_coordinate_scale, hkSq, hMoment, inv_mul_cancel₀ hI.ne']
  have hNoncentral' : ¬((∀ i, newtonAcceleration x' y' x' i = -newtonPotential x' y' * x' i) ∧
      (∀ i, newtonAcceleration x' y' y' i = -newtonPotential x' y' * y' i)) := by
    intro h
    apply hNoncentral
    constructor <;> intro i
    · have he := h.1 i
      dsimp only [x', y'] at he
      rw [shapeAcceleration_scale k hk, shapePotential_scale k hk] at he
      have ht := (div_eq_iff (pow_ne_zero 2 hk.ne')).mp he
      rw [hkSq] at ht
      refine ht.trans ?_
      field_simp [hk.ne', hI.ne']
      ring
    · have he := h.2 i
      dsimp only [x', y'] at he
      rw [shapeAcceleration_scale k hk, shapePotential_scale k hk] at he
      have ht := (div_eq_iff (pow_ne_zero 2 hk.ne')).mp he
      rw [hkSq] at ht
      refine ht.trans ?_
      field_simp [hk.ne', hI.ne']
      ring
  obtain ⟨X, Y, hX₀, hY₀, hShape, hDX, hDY, d, hd, hD⟩ :=
    centeredUnit_noncentral_potential_regular_differentiable x' y' hUnit hNoncentral'
  refine ⟨fun t i => c * X t i, fun t i => c * Y t i, ?_, ?_, ?_,
    fun i => (hDX i).const_mul c, fun i => (hDY i).const_mul c, d / c, div_pos hd hc, ?_⟩
  · change (fun i => c * X 0 i) = x
    rw [hX₀]
    funext i
    simp only [x', ← mul_assoc, hScale, one_mul]
  · change (fun i => c * Y 0 i) = y
    rw [hY₀]
    funext i
    simp only [y', ← mul_assoc, hScale, one_mul]
  · filter_upwards [hShape] with t ht
    obtain ⟨hX, hY, hMom, hDistinct⟩ := ht
    refine ⟨?_, ?_, ?_, fun i j hij => hDistinctScale c hc.ne' (X t) (Y t) i j (hDistinct i j hij)⟩
    · simp only [← Finset.mul_sum, hX, mul_zero]
    · simp only [← Finset.mul_sum, hY, mul_zero]
    · rw [inertia_coordinate_scale, hcSq, hMom, mul_one]
  · simpa only [shapePotential_scale c hc] using hD.div_const c

end SaariVerification
