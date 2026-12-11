import SaariVerification.InfinityLaurentSystem

namespace SaariVerification

open scoped BigOperators LaurentSeries

/-- Partner label when the two short edges are 01 and 23. -/
def binaryPartner (i : Fin 4) : Fin 4 := ![1, 0, 3, 2] i

private theorem binaryPartner_ne_self : ∀ i, binaryPartner i ≠ i := by decide

/-- Circular force on a body from the two bodies in the other binary. -/
noncomputable def binaryCrossForce {K : Type*} [Field K] (X : Fin 4 → K⸨X⸩)
    (W : Fin 4 → Fin 4 → K⸨X⸩) (i : Fin 4) : K⸨X⸩ :=
  ∑ j ∈ (Finset.univ.erase i).erase (binaryPartner i), (X j - X i) * W i j ^ 3

/-- The center product and the two internal squares decompose the inertia. -/
theorem binary_center_product {K : Type*} [Field K] [CharZero K] (X Y : Fin 4 → K)
    (hx : ∑ a, X a = 0) (hy : ∑ a, Y a = 0) :
    (∑ a, X a * Y a) = (X 0 + X 1) * (Y 0 + Y 1) +
      ((X 0 - X 1) * (Y 0 - Y 1) + (X 2 - X 3) * (Y 2 - Y 3)) / 2 := by
  simp only [Fin.sum_univ_four] at hx hy ⊢
  linear_combination (Y 2 + Y 3) / 2 * hx - (X 0 + X 1) / 2 * hy

/-- The two factors of a nonzero Laurent product have orders adding to its order. -/
theorem LaurentTermAt.factor_orders {K : Type*} [Field K] {f g : K⸨X⸩} {s : ℤ} {a : K}
    (h : LaurentTermAt (f * g) s a) (ha : a ≠ 0) : f ≠ 0 ∧ g ≠ 0 ∧ f.order + g.order = s := by
  have hf := left_ne_zero_of_mul (h.ne_zero ha)
  have hg := right_ne_zero_of_mul (h.ne_zero ha)
  have hn := ((LaurentTermAt.of_series f).mul (LaurentTermAt.of_series g)).compare h
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_iff.mpr hf) (HahnSeries.leadingCoeff_ne_iff.mpr hg)) ha
  exact ⟨hf, hg, hn.1⟩

set_option maxHeartbeats 3200000 in
/-- With two vanishing complementary lengths, the binary center product
has leading coefficient equal to the conserved moment of inertia. -/
theorem LaurentCircularNewtonianSystem.binary_center_product_term {K : Type*} [Field K] [CharZero K]
    {D : K⸨X⸩ → K⸨X⸩} {I J U : K} (S : LaurentCircularNewtonianSystem K D I J U)
    (s : ℤ) (hs : 0 < s) (a b : K)
    (ha : LaurentTermAt (S.edge 0) s a) (hb : LaurentTermAt (S.edge 5) s b) :
    LaurentTermAt ((S.x 0 + S.x 1) * (S.y 0 + S.y 1)) 0 I := by
  letI : CharZero K⸨X⸩ := ⟨by
    intro m n h
    let C : K →+* K⸨X⸩ := HahnSeries.C
    have he : C (m : K) = C (n : K) := by simpa only [map_natCast] using h
    exact Nat.cast_injective (HahnSeries.C_injective he)⟩
  have hNorm := binary_center_product S.x S.y S.centered_x S.centered_y
  rw [S.moment, S.square 0 1 (by decide), S.square 2 3 (by decide), div_eq_mul_inv] at hNorm
  have hEq : (S.x 0 + S.x 1) * (S.y 0 + S.y 1) =
      HahnSeries.single 0 I - ((S.edge 0) ^ 2 + (S.edge 5) ^ 2) * (2 : K⸨X⸩)⁻¹ := by
    exact eq_sub_of_add_eq hNorm.symm
  have hTwo : (2 : K⸨X⸩) = HahnSeries.single 0 (2 : K) := by
    simpa only [HahnSeries.C_apply] using (map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2).symm
  have hInv : LaurentTermAt ((2 : K⸨X⸩)⁻¹) 0 ((2 : K)⁻¹) := by
    rw [hTwo]
    simpa only [neg_zero] using (LaurentTermAt.const (2 : K)).inv (by norm_num)
  have hSmall := (((ha.sq).add hb.sq).mul hInv).earlier (show (0 : ℤ) < 2 * s + 0 by omega)
  rw [hEq]
  simpa only [sub_zero] using (LaurentTermAt.const I).sub hSmall

/-- On a four-pole Laurent chart the crossing force has support at order
at least twice the magnitude of the largest position pole. -/
theorem binary_cross_force_lower {K : Type*} [Field K]
    (X : Fin 4 → K⸨X⸩) (W : Fin 4 → Fin 4 → K⸨X⸩) (p : ℤ) (x : Fin 4 → K)
    (hX : ∀ i, LaurentTermAt (X i) p (x i))
    (hW : ∀ i j, j ≠ i → j ≠ binaryPartner i → LaurentTermAt (W i j) (-p) ((W i j).coeff (-p)))
    (i : Fin 4) : LaurentTermAt (binaryCrossForce X W i) (-2 * p) ((binaryCrossForce X W i).coeff (-2 * p)) := by
  have h (j : Fin 4) (hj : j ∈ (Finset.univ.erase i).erase (binaryPartner i)) :
      LaurentTermAt ((X j - X i) * W i j ^ 3) (-2 * p)
        ((x j - x i) * (W i j).coeff (-p) ^ 3) := by
    obtain ⟨hPartner, hj⟩ := Finset.mem_erase.mp hj
    have hSelf := (Finset.mem_erase.mp hj).1
    have he : p + 3 * -p = -2 * p := by omega
    rw [← he]
    exact ((hX j).sub (hX i)).mul (hW i j hSelf hPartner).cube
  have hf := LaurentTermAt.finset_sum _ h
  exact hf.coeff.symm ▸ hf

set_option maxHeartbeats 3000000 in
/-- Summing the accelerations of a binary removes its internal force.
Taking their difference keeps twice that internal force. -/
theorem binary_center_and_relative_forces {K : Type*} [Field K]
    (T : K⸨X⸩ →+ K⸨X⸩) (X : Fin 4 → K⸨X⸩) (W : Fin 4 → Fin 4 → K⸨X⸩)
    (hSym : ∀ i j, W i j = W j i)
    (hNewton : ∀ i, T (T (X i)) = ∑ j, (X j - X i) * W i j ^ 3) :
    T (T (X 0 + X 1)) = binaryCrossForce X W 0 + binaryCrossForce X W 1 ∧
    T (T (X 0 - X 1)) = -2 * (X 0 - X 1) * W 0 1 ^ 3 + (binaryCrossForce X W 0 - binaryCrossForce X W 1) ∧
    T (T (X 2 - X 3)) = -2 * (X 2 - X 3) * W 2 3 ^ 3 + (binaryCrossForce X W 2 - binaryCrossForce X W 3) := by
  have hBody (i : Fin 4) : T (T (X i)) = binaryCrossForce X W i +
      (X (binaryPartner i) - X i) * W i (binaryPartner i) ^ 3 := by
    rw [hNewton, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), sub_self, zero_mul, add_zero,
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨binaryPartner_ne_self i, Finset.mem_univ _⟩)]
    rfl
  have h₀ := hBody 0
  have h₁ := hBody 1
  have h₂ := hBody 2
  have h₃ := hBody 3
  change _ = _ + (X 1 - X 0) * W 0 1 ^ 3 at h₀
  change _ = _ + (X 0 - X 1) * W 1 0 ^ 3 at h₁
  change _ = _ + (X 3 - X 2) * W 2 3 ^ 3 at h₂
  change _ = _ + (X 2 - X 3) * W 3 2 ^ 3 at h₃
  rw [hSym 1 0] at h₁
  rw [hSym 3 2] at h₃
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_add, h₀, h₁]
    ring
  · rw [map_sub, map_sub, h₀, h₁]
    ring
  · rw [map_sub, map_sub, h₂, h₃]
    ring

end SaariVerification
