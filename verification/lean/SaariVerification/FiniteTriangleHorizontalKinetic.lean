import SaariVerification.DerivationModuloPowers
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
Recovering the leading triangle kinetic product from the centered four-body
kinetic identity in a horizontal local coordinate.
-/
namespace SaariVerification

open scoped BigOperators

/-- The radial and angular identities bound both center velocity orders
by any common lower bound on the two forcing orders.
The inner moment and the inner angular term carry the common power
`z^(2*n)`, and both center components are units. -/
theorem horizontal_triangle_center_velocity_dvd_of_le {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hDz : D z = 0)
    (n m j : ℕ) (hjm : j ≤ m) (hjn : j ≤ 2 * n) (wPlus wMinus : Aˣ) (I : k) (P L J : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J) :
    (z ^ j ∣ D (wPlus : A)) ∧ z ^ j ∣ D (wMinus : A) := by
  let p := z ^ (m - j)
  let q := z ^ (2 * n - j)
  let a := D (wPlus : A) * (wMinus : A)
  let b := (wPlus : A) * D (wMinus : A)
  have hPower : z ^ (2 * n) = z ^ j * q := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  have hPowerJ : z ^ m = z ^ j * p := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  have hTwelve (v : A) : D (12 * v) = 12 * D v := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, show D (12 : A) = 0 from D.map_natCast 12,
      mul_zero, add_zero]
  have hRadial : 12 * (b + a) = z ^ j * (-(q * D P)) := by
    have h := congrArg D hInertia
    rw [map_add D, hTwelve, derivation_mul_horizontal_pow D hDz, D.map_algebraMap,
      D.leibniz, smul_eq_mul, smul_eq_mul, hPower, mul_comm (wMinus : A) (D (wPlus : A))] at h
    change 12 * (b + a) + z ^ j * q * D P = 0 at h
    linear_combination h
  have hWedge : 12 * (b - a) = z ^ j * (p * J - q * L) := by
    change 12 * (b - a) + z ^ (2 * n) * L = z ^ m * J at hAngular
    rw [hPower, hPowerJ] at hAngular
    linear_combination hAngular
  let c : Aˣ := (Units.mk0 (24 : k) (by norm_num)).map (algebraMap k A).toMonoidHom
  have hc : (c : A) = 24 := by
    change algebraMap k A (24 : k) = 24
    rw [map_ofNat]
  have hCancel (u : Aˣ) (x y : A) (h : (u : A) * x = z ^ j * y) : z ^ j ∣ x := by
    refine ⟨(↑u⁻¹ : A) * y, ?_⟩
    calc
      x = (↑u⁻¹ : A) * ((u : A) * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = z ^ j * ((↑u⁻¹ : A) * y) := by rw [h, mul_left_comm]
  have ha : 24 * a = z ^ j * (-(q * D P) - (p * J - q * L)) := by
    linear_combination hRadial - hWedge
  have hb : 24 * b = z ^ j * (-(q * D P) + (p * J - q * L)) := by
    linear_combination hRadial + hWedge
  refine ⟨hCancel (c * wMinus) _ (-(q * D P) - (p * J - q * L)) ?_,
    hCancel (c * wPlus) _ (-(q * D P) + (p * J - q * L)) ?_⟩
  · rw [Units.val_mul, hc, mul_assoc, mul_comm (wMinus : A)]
    exact ha
  · rw [Units.val_mul, hc, mul_assoc]
    exact hb

/-- The radial and angular identities give both center velocity orders.
The inner moment and the inner angular term carry the common power
`z^(2*n)`, and both center components are units. -/
theorem horizontal_triangle_center_velocity_dvd {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hDz : D z = 0)
    (n m : ℕ) (hm : m ≤ 2 * n) (wPlus wMinus : Aˣ) (I : k) (P L J : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J) :
    (z ^ m ∣ D (wPlus : A)) ∧ z ^ m ∣ D (wMinus : A) := by
  exact horizontal_triangle_center_velocity_dvd_of_le D hDz n m m le_rfl hm wPlus wMinus I P L J
    hInertia hAngular

/-- Both outer circular velocities vanish in the jet through the
    potential degree of an isolated horizontal triangle. -/
theorem horizontal_triangle_center_velocity_vanishes_in_jet {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hDz : D z = 0)
    (n m : ℕ) (hn : 0 < n) (hOrder : 3 * n ≤ 2 * m)
    (wPlus wMinus : Aˣ) (I : k) (P L J : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J) :
    D (wPlus : A) ∈ Ideal.span {z ^ (n + 1)} ∧
      D (wMinus : A) ∈ Ideal.span {z ^ (n + 1)} := by
  obtain ⟨h₁, h₂⟩ := horizontal_triangle_center_velocity_dvd_of_le D hDz n m (n + 1)
    (by omega) (by omega) wPlus wMinus I P L J hInertia hAngular
  exact ⟨Ideal.mem_span_singleton.mpr h₁, Ideal.mem_span_singleton.mpr h₂⟩

/-- If the exterior center velocity and the scaled kinetic energy are
of orders at least `m` and `2*m` respectively, the divided triangle
has zero kinetic product in the residue field whenever `n < m`.
The variables `wPlus, wMinus` are one quarter of the exterior separation. -/
theorem horizontal_triangle_kinetic_residue_zero {k A : Type*}
    [CommRing k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (n m : ℕ) (hm : n < m) (x y : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (wPlus wMinus aPlus aMinus E : A) (hPlus : D wPlus = z ^ m * aPlus) (hMinus : D wMinus = z ^ m * aMinus)
    (hE : (∑ i : Fin 4, D (Fin.cons (α := fun _ => A) (3 * wPlus) (fun j => x j - wPlus) i) *
      D (Fin.cons (α := fun _ => A) (3 * wMinus) (fun j => z ^ (2 * n) * y j - wMinus) i)) = z ^ (2 * m) * E) :
    (∑ i, d (IsLocalRing.residue A (x i)) * d (IsLocalRing.residue A (y i))) = 0 := by
  have hxD : (∑ i, D (x i)) = 0 := by rw [← map_sum D, hx, map_zero]
  have hyD : (∑ i, D (y i)) = 0 := by rw [← map_sum D, hy, map_zero]
  have hThree (a : A) : D (3 * a) = 3 * D a := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, show D (3 : A) = 0 from D.map_natCast 3, mul_zero, add_zero]
  have hScaled (i : Fin 3) : D (z ^ (2 * n) * y i) = z ^ (2 * n) * D (y i) :=
    derivation_mul_horizontal_pow D hDz (2 * n) (y i)
  have hSplit :
      (∑ i : Fin 4, D (Fin.cons (α := fun _ => A) (3 * wPlus) (fun j => x j - wPlus) i) *
        D (Fin.cons (α := fun _ => A) (3 * wMinus) (fun j => z ^ (2 * n) * y j - wMinus) i)) =
      z ^ (2 * n) * (∑ i, D (x i) * D (y i)) + 12 * D wPlus * D wMinus := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hThree, map_sub, hScaled]
    simp only [Fin.sum_univ_three] at hxD hyD ⊢
    have hx₂ : D (x 2) = -D (x 0) - D (x 1) := by linear_combination hxD
    have hy₂ : D (y 2) = -D (y 0) - D (y 1) := by linear_combination hyD
    rw [hx₂, hy₂]
    ring
  rw [hSplit, hPlus, hMinus] at hE
  have hCenter : 12 * (z ^ m * aPlus) * (z ^ m * aMinus) = z ^ (2 * m) * (12 * aPlus * aMinus) := by
    rw [two_mul, pow_add]
    ring
  rw [hCenter] at hE
  have hDivided : z ^ (2 * n) * (∑ i, D (x i) * D (y i)) =
      z ^ (2 * m) * (E - 12 * aPlus * aMinus) := by linear_combination hE
  rw [show 2 * m = 2 * n + (2 * m - 2 * n) by omega, pow_add, mul_assoc] at hDivided
  have hCoefficient := mul_left_cancel₀ (pow_ne_zero (2 * n) hz) hDivided
  have hResidue := congrArg (IsLocalRing.residue A) hCoefficient
  simpa only [hd, map_sum, map_mul, map_pow, hzR, zero_pow (show 2 * m - 2 * n ≠ 0 by omega),
    zero_mul] using hResidue

end SaariVerification
