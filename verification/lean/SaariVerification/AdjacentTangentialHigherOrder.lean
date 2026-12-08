import SaariVerification.AdjacentTangentialLowerOrder
import SaariVerification.DerivationModuloPowers
import SaariVerification.FiniteBinaryBoundary

/-!
At and above the common length order, the third derivative of the
divided potential identity has a prescribed residue.
-/
namespace SaariVerification

set_option maxHeartbeats 2500000 in
/-- When the large components accelerate only above order `n`, the
    order-`n` residue of the third derivative of their product difference
    is set by the first nonzero divided small-component accelerations. -/
theorem adjacent_higher_order_third_residue {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (n j : ℕ) (hjn : n ≤ j)
    (h l a b p q s : A)
    (hLarge : z ^ (n + 1) ∣ D (D h)) (lLarge : z ^ (n + 1) ∣ D (D l))
    (aSmall : ∃ e, D (D a) = z ^ j * p + z ^ (n + 1) * e)
    (bSmall : ∃ e, D (D b) = z ^ j * q + z ^ (n + 1) * e)
    (hPotential : h * a - l * b = z ^ n * s) :
    let ρ := IsLocalRing.residue A
    d (d (d (ρ s))) = ρ (z ^ (j - n)) *
      (3 * d (ρ h) * ρ p + ρ h * d (ρ p) -
       (3 * d (ρ l) * ρ q + ρ l * d (ρ q))) := by
  intro ρ
  obtain ⟨h₂, hh₂⟩ := hLarge
  obtain ⟨l₂, hl₂⟩ := lLarge
  obtain ⟨a₂, ha₂⟩ := aSmall
  obtain ⟨b₂, hb₂⟩ := bSmall
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hPow : z ^ j = z ^ n * z ^ (j - n) := by rw [← pow_add, Nat.add_sub_of_le hjn]
  let active (u v : A) := 3 * D u * v + u * D v
  let rest (u v U V : A) := D U * v + 3 * U * D v + active u V
  have hThird (u v U V w : A) (hU : D (D u) = z ^ (n + 1) * U)
      (hV : D (D v) = z ^ j * w + z ^ (n + 1) * V) :
      D (D (D (u * v))) =
        z ^ j * active u w + z ^ (n + 1) * rest u v U V := by
    rw [derivation_three_apply_mul, hU, hV]
    simp only [map_add, derivation_mul_horizontal_pow D hDz, active, rest]
    ring
  have hBoth := congrArg (fun x => D (D (D x))) hPotential
  simp only [map_sub, derivation_mul_horizontal_pow D hDz] at hBoth
  rw [hThird h a h₂ a₂ p hh₂ ha₂, hThird l b l₂ b₂ q hl₂ hb₂, hPow, pow_succ] at hBoth
  have hCancel : D (D (D s)) = z ^ (j - n) * (active h p - active l q) +
      z * (rest h a h₂ a₂ - rest l b l₂ b₂) := by
    apply mul_left_cancel₀ (pow_ne_zero n hz)
    linear_combination -hBoth
  have hd' (a : A) : d (ρ a) = ρ (D a) := hd a
  simpa only [active, map_add, map_mul, map_sub, map_ofNat, hzρ, zero_mul, add_zero, hd']
    using congrArg ρ hCancel

set_option maxHeartbeats 4500000 in
/-- At the remaining adjacent orders, the signed reciprocal sum satisfies
    the third-derivative identity obtained from the two Newtonian forces.
    The right side vanishes when the first force order exceeds `n`. -/
theorem adjacent_higher_order_horizontal_force_identity {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    [Field F] [Algebra k F] (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz₀ : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hOrder : 6 * n ≤ 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (h l a b e₁ e₂ c : A) (u v : Aˣ)
    (hLarge : ∀ a ∈ ({h, l} : Set A), (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range)
    (ha : Dtime (Dtime (f z ^ (2 * n) * f a)) =
      -2 * (f z ^ (2 * n) * f a) / (f z ^ n * f (u : A)) ^ 3 -
      f l / (f z ^ n * f (v : A)) ^ 3 + f e₁)
    (hb : Dtime (Dtime (f z ^ (2 * n) * f b)) =
      -2 * (f z ^ (2 * n) * f b) / (f z ^ n * f (v : A)) ^ 3 -
      f h / (f z ^ n * f (u : A)) ^ 3 + f e₂)
    (hSquare : h * a = (u : A) ^ 2) (lSquare : l * b = (v : A) ^ 2)
    (hPotential : f c = (f (z ^ n * (u : A)))⁻¹ + (f (z ^ n * (v : A)))⁻¹)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A)) :
    let ρ := IsLocalRing.residue A
    let β := ρ (u : A)
    let T := ρ h * ρ l
    let P := -2 * β ^ 3 * ρ c
    d (d (d P)) * β ^ 5 =
      ρ (z ^ (2 * m - 6 * n)) * (4 * d T * β ^ 2 - 3 * T * d (β ^ 2)) := by
  intro ρ β T P
  let j := 2 * m - 5 * n
  have hjn : n ≤ j := by dsimp [j]; omega
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz₀
  have hStrict : 5 * n < 2 * m := by omega
  have hBig (a : A) (ha : a ∈ ({h, l} : Set A)) : z ^ (n + 1) ∣ D (D a) := by
    obtain ⟨s, hs⟩ := hLarge a ha
    have hs' : f s = f z ^ (3 * n) * Dtime (Dtime (f z ^ (0 : ℕ) * f a)) := by
      simpa only [pow_zero, one_mul, ← pow_mul, Nat.mul_comm n 3] using hs
    have hEq := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hz m hD a s
      0 (3 * n) (2 * m - 3 * n) (by omega) hs'
    rw [hEq]
    exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
  let p := -(l * (↑v⁻¹ : A) ^ 3)
  let q := -(h * (↑u⁻¹ : A) ^ 3)
  let s := c * (u : A) * (v : A) * ((u : A) - (v : A))
  have hProd : h * a - l * b = z ^ n * s := by
    rw [hSquare, lSquare]
    exact binary_boundary_unit_square_difference_eq f.toRingHom hf hz₀ n u v c hPotential
  have hThird := adjacent_higher_order_third_residue D d hd hz₀ hzM hz n j hjn
    h l a b p q s (hBig h (by simp)) (hBig l (by simp))
    (horizontal_adjacent_force_expansion f hf Dtime D hzF hzM hz m n hn hStrict hD u v a l e₁ ha)
    (horizontal_adjacent_force_expansion f hf Dtime D hzF hzM hz m n hn hStrict hD v u b h e₂ hb)
    hProd
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hOpp' : ρ (v : A) = -ρ (u : A) := hOpp
  have hP : ρ s = P := by
    dsimp only [s, P]
    simp only [map_mul, map_sub, hOpp']
    dsimp only [β]
    ring
  have hp : ρ p = ρ l / β ^ 3 := by
    simp only [p, map_neg, map_mul, map_pow, map_units_inv, hOpp', inv_neg]
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  have hq : ρ q = -ρ h / β ^ 3 := by
    simp only [q, map_neg, map_mul, map_pow, map_units_inv, div_eq_mul_inv, inv_pow, neg_mul]
    rfl
  have hExponent : j - n = 2 * m - 6 * n := by dsimp only [j]; omega
  change d (d (d (ρ s))) = ρ (z ^ (j - n)) *
    (3 * d (ρ h) * ρ p + ρ h * d (ρ p) -
      (3 * d (ρ l) * ρ q + ρ l * d (ρ q))) at hThird
  rw [hP, hp, hq, hExponent] at hThird
  have hLead := adjacent_third_force_coefficient d (ρ h) (ρ l) β hβ
  dsimp only at hLead
  rw [hThird, mul_assoc, hLead]

end SaariVerification
