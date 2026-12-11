import SaariVerification.FiniteTriangleCenteredInvariants
import SaariVerification.HorizontalAffineResidue

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 2400000 in
/-- The exterior length residues of a triangle with one true edge have
two affine squared lengths. A varying exterior length forces the large
internal circular separation to vary. -/
theorem finite_true_triangle_outer_residues {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (d : Derivation k F F)
    (X Y : Fin 4 → F) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (hTrue : X 2 = X 1) (hY₂ : Y 2 = Y 1) (hY₃ : Y 3 = Y 1)
    (e : Fin 3 → F) (hSq : ∀ i, e i ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ))
    (I : k) (hI : algebraMap k F I ≠ 0)
    (hInertia : (∑ i, X i * Y i) = algebraMap k F I)
    (hAffineX : d (d (X 0)) = 0) (hAffineY : d (d (Y 0)) = 0)
    (hVar : ∃ i, d (e i) ≠ 0) :
    let a := 4 * X 0 / 3
    let b := 4 * Y 0 / 3
    let h := X 3 - X 1
    a ≠ 0 ∧ b ≠ 0 ∧ d (X 0) = 0 ∧ d (Y 0) = 0 ∧ d h ≠ 0 ∧
    e 0 ^ 2 = b * (a + h / 3) ∧ e 1 ^ 2 = b * (a + h / 3) ∧
    e 2 ^ 2 = b * (a - 2 * h / 3) := by
  intro a b h
  have hXsum : X 0 + X 1 + X 2 + X 3 = 0 := by
    rw [Fin.sum_univ_four] at hX
    linear_combination hX
  have hYsum : Y 0 + Y 1 + Y 2 + Y 3 = 0 := by
    rw [Fin.sum_univ_four] at hY
    linear_combination hY
  have hInner : Y 1 = -(Y 0) / 3 := by
    rw [hY₂, hY₃] at hYsum
    linear_combination hYsum / 3
  have hInertia' : 4 * (X 0 * Y 0) = 3 * algebraMap k F I := by
    rw [Fin.sum_univ_four, hY₂, hY₃, hInner] at hInertia
    linear_combination 3 * hInertia + Y 0 * hXsum
  have hProduct : X 0 * Y 0 = 3 * algebraMap k F I / 4 := by
    linear_combination hInertia' / 4
  have hProd₀ : X 0 * Y 0 ≠ 0 := by
    rw [hProduct]
    exact div_ne_zero (mul_ne_zero (by norm_num) hI) (by norm_num)
  have hx₀ : X 0 ≠ 0 := fun hx => hProd₀ (by rw [hx, zero_mul])
  have hy₀ : Y 0 ≠ 0 := fun hy => hProd₀ (by rw [hy, mul_zero])
  have hTwo : d (2 : F) = 0 := d.map_natCast 2
  have hThree : d (3 : F) = 0 := d.map_natCast 3
  have hFour : d (4 : F) = 0 := d.map_natCast 4
  have hDProduct : d (X 0 * Y 0) = 0 := by
    have hLeft : d (4 * (X 0 * Y 0)) = 4 * d (X 0 * Y 0) := by
      rw [d.leibniz]
      simp only [smul_eq_mul, hFour, mul_zero, add_zero]
    have hRight : d (3 * algebraMap k F I) = 0 := by
      rw [d.leibniz]
      simp only [smul_eq_mul, hThree, d.map_algebraMap, mul_zero, add_zero]
    have he := congrArg d hInertia'
    rw [hLeft, hRight] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  obtain ⟨hDX, hDY⟩ := derivation_affine_pair_of_constant_product d (X 0) (Y 0)
    hx₀ hy₀ hAffineX hAffineY hDProduct
  have hx₁ : X 0 - X 1 = a + h / 3 := by
    dsimp only [a, h]
    linear_combination -hXsum / 3 + hTrue / 3
  have hx₂ : X 0 - X 2 = a + h / 3 := by rw [hTrue, hx₁]
  have hx₃ : X 0 - X 3 = a - 2 * h / 3 := by
    dsimp only [a, h]
    linear_combination -hXsum / 3 + hTrue / 3
  have hy₁ : Y 0 - Y 1 = b := by
    dsimp only [b]
    linear_combination -hInner
  have hSq₀ : e 0 ^ 2 = b * (a + h / 3) := by
    have he : e 0 ^ 2 = (X 0 - X 1) * (Y 0 - Y 1) := hSq 0
    rw [he, hx₁, hy₁, mul_comm]
  have hSq₁ : e 1 ^ 2 = b * (a + h / 3) := by
    have he : e 1 ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) := hSq 1
    rw [he, hx₂, hY₂, hy₁, mul_comm]
  have hSq₂ : e 2 ^ 2 = b * (a - 2 * h / 3) := by
    have he : e 2 ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) := hSq 2
    rw [he, hx₃, hY₃, hy₁, mul_comm]
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) hx₀) (by norm_num),
    div_ne_zero (mul_ne_zero (by norm_num) hy₀) (by norm_num), hDX, hDY, ?_,
    hSq₀, hSq₁, hSq₂⟩
  intro hh
  have hDa : d a = 0 := by
    simp only [a, d.leibniz_div, d.leibniz, smul_eq_mul, hThree, hFour, hDX,
      mul_zero, add_zero, zero_mul, sub_zero, zero_div]
  have hDb : d b = 0 := by
    simp only [b, d.leibniz_div, d.leibniz, smul_eq_mul, hThree, hFour, hDY,
      mul_zero, add_zero, zero_mul, sub_zero, zero_div]
  obtain ⟨i, hi⟩ := hVar
  have he : d (e i ^ 2) = 0 := by
    have h12 : d (b * (a + h / 3)) = 0 := by
      simp only [d.leibniz, d.leibniz_div, map_add, smul_eq_mul, hThree,
        hDa, hDb, hh, mul_zero, add_zero, zero_mul, sub_zero]
    have h3 : d (b * (a - 2 * h / 3)) = 0 := by
      simp only [d.leibniz, d.leibniz_div, map_sub, smul_eq_mul, hTwo, hThree,
        hDa, hDb, hh, mul_zero, add_zero, zero_mul, sub_zero]
    fin_cases i
    · exact (congrArg d hSq₀).trans h12
    · exact (congrArg d hSq₁).trans h12
    · exact (congrArg d hSq₂).trans h3
  have hEi : e i ≠ 0 := fun hz => hi (by rw [hz, map_zero])
  rw [pow_two, d.leibniz] at he
  simp only [smul_eq_mul] at he
  apply hi
  have hCancel : 2 * e i * d (e i) = 0 := by linear_combination he
  exact (mul_eq_zero.mp hCancel).resolve_left (mul_ne_zero (by norm_num) hEi)

set_option maxHeartbeats 3300000 in
/-- The outer Newton equation has only unit denominators. For positive
horizontal time order, it makes both outer circular residues affine. -/
theorem finite_true_triangle_newtonian_outer_residues {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m : ℕ) (hm : 0 < m)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (e : Fin 3 → Aˣ) (hSq : ∀ i, (e i : A) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ))
    (hForceX : Dtime (Dtime (f (X 0))) =
      ∑ i, (f (X i.succ) - f (X 0)) * (f (e i : A))⁻¹ ^ 3)
    (hForceY : Dtime (Dtime (f (Y 0))) =
      ∑ i, (f (Y i.succ) - f (Y 0)) * (f (e i : A))⁻¹ ^ 3)
    (I : k) (hI : I ≠ 0) (hInertia : (∑ i, X i * Y i) = algebraMap k A I) :
    let ρ := IsLocalRing.residue A
    ρ (X 2) = ρ (X 1) → ρ (Y 2) = ρ (Y 1) → ρ (Y 3) = ρ (Y 1) →
    (∃ i, d (ρ (e i : A)) ≠ 0) →
    let a := 4 * ρ (X 0) / 3
    let b := 4 * ρ (Y 0) / 3
    let h := ρ (X 3) - ρ (X 1)
    a ≠ 0 ∧ b ≠ 0 ∧ d (ρ (X 0)) = 0 ∧ d (ρ (Y 0)) = 0 ∧ d h ≠ 0 ∧
    ρ (e 0 : A) ^ 2 = b * (a + h / 3) ∧ ρ (e 1 : A) ^ 2 = b * (a + h / 3) ∧
    ρ (e 2 : A) ^ 2 = b * (a - 2 * h / 3) := by
  intro ρ hTrue hY₂ hY₃ hVar
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := by
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hAffine (v : Fin 4 → A) (hForce : Dtime (Dtime (f (v 0))) =
      ∑ i, (f (v i.succ) - f (v 0)) * (f (e i : A))⁻¹ ^ 3) :
      d (d (ρ (v 0))) = 0 := by
    let w : A := ∑ i, (v i.succ - v 0) * (↑(e i)⁻¹ : A) ^ 3
    have hw : f w = f z ^ (0 : ℕ) * Dtime (Dtime (f z ^ (0 : ℕ) * f (v 0))) := by
      simp only [w, map_sum, map_mul, map_sub, map_pow, map_units_inv, hForce, pow_zero, one_mul]
    exact horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      (v 0) w 0 0 (by omega) hw
  have hC (v : Fin 4 → A) (hv : ∑ i, v i = 0) : (∑ i, ρ (v i)) = 0 := by
    rw [← map_sum ρ, hv, map_zero]
  have hI' : (∑ i, ρ (X i) * ρ (Y i)) = algebraMap k K I := by
    simp only [← map_mul, ← map_sum, hInertia]
    rfl
  have hSq' (i : Fin 3) : ρ (e i : A) ^ 2 =
      (ρ (X 0) - ρ (X i.succ)) * (ρ (Y 0) - ρ (Y i.succ)) := by
    simpa only [map_pow, map_mul, map_sub] using congrArg ρ (hSq i)
  exact finite_true_triangle_outer_residues d (ρ ∘ X) (ρ ∘ Y) (hC X hX) (hC Y hY)
    hTrue hY₂ hY₃ (fun i => ρ (e i : A)) hSq' I
    ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hI) hI'
    (hAffine X hForceX) (hAffine Y hForceY) hVar

end SaariVerification
