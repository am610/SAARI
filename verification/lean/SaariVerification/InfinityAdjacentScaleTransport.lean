import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.Ring

namespace SaariVerification

open scoped BigOperators

private theorem inverse_power_cancel {A : Type*} [CommRing A] (u : Aˣ) (n : ℕ) :
    (u : A) ^ n * (↑u⁻¹ : A) ^ n = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

/-- The reciprocal of a transported unit has the inverse scale. -/
theorem infinity_adjacent_transport_unit_inverse {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (t : Bˣ) (a : Aˣ) (m : ℕ) :
    (↑(t ^ m * a.map j.toMonoidHom)⁻¹ : B) = (↑t⁻¹ : B) ^ m * j (↑a⁻¹ : A) := by
  have hMap : (a.map j.toMonoidHom)⁻¹ = (a⁻¹).map j.toMonoidHom :=
    (map_inv (Units.map j.toMonoidHom) a).symm
  rw [mul_inv_rev, ← inv_pow, hMap, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.coe_map, mul_comm]
  rfl

/-- Products of circular differences acquire just the square of the
common position scale under rotation and change of uniformizer. -/
theorem infinity_adjacent_scaled_square_transport {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (R T : Bˣ) (n : ℕ) (x y x' y' : A) :
    let X (c : A) := (R : B) * (T : B) ^ n * j c
    let Y (c : A) := (↑R⁻¹ : B) * (T : B) ^ n * j c
    (X x - X x') * (Y y - Y y') = (T : B) ^ (2 * n) * j ((x - x') * (y - y')) := by
  intro X Y
  simp only [X, Y, map_mul, map_sub, ← mul_sub]
  rw [pow_mul, pow_two]
  calc
    _ = ((R : B) * (↑R⁻¹ : B)) * ((T : B) ^ n * (T : B) ^ n *
        ((j x - j x') * (j y - j y'))) := by ring
    _ = _ := by rw [Units.mul_inv, one_mul, mul_pow]

/-- Time rescaling of a divided vanishing length preserves the exact
scaled length square. -/
theorem infinity_adjacent_vanishing_square_transport {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (z : A) (T : Bˣ) (u : Aˣ) (s n : ℕ) :
    (j z * (T : B)) ^ (2 * (s + n)) * ((↑T⁻¹ : B) ^ s * j (u : A)) ^ 2 =
      (T : B) ^ (2 * n) * j (z ^ (2 * (s + n)) * (u : A) ^ 2) := by
  rw [map_mul, map_pow, map_pow, mul_pow, mul_pow,
    show 2 * (s + n) = 2 * s + 2 * n by omega, pow_add (T : B),
    ← pow_mul, Nat.mul_comm s 2]
  calc
    _ = ((T : B) ^ (2 * s) * (↑T⁻¹ : B) ^ (2 * s)) *
        ((T : B) ^ (2 * n) * (j z ^ (2 * s + 2 * n) * j (u : A) ^ 2)) := by ring
    _ = _ := by rw [inverse_power_cancel, one_mul]

/-- The regular weighted reciprocal remains divisible by the common
weight power after replacing the uniformizer by a unit multiple. -/
theorem infinity_adjacent_reciprocal_weight_transport {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (z w : A) (T : Bˣ) (s n : ℕ) (h : z ^ (s + n) ∣ w) :
    (j z * (T : B)) ^ (s + n) ∣ (T : B) ^ s * j w := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(↑T⁻¹ : B) ^ n * j a, ?_⟩
  rw [ha, map_mul, map_pow, mul_pow, pow_add (T : B)]
  calc
    _ = ((T : B) ^ n * (↑T⁻¹ : B) ^ n) * ((T : B) ^ s * (j z ^ (s + n) * j a)) := by
      rw [inverse_power_cancel, one_mul]
    _ = _ := by ring

/-- A change of uniformizer transports the weighted potential while the
unscaled potential value remains the same. -/
theorem infinity_adjacent_potential_scale_transport {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (z U : A) (T : Bˣ) (s n : ℕ) (u v : Aˣ) (r : Fin 4 → Aˣ)
    (h : (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ s * (U - z ^ n * (∑ i, (↑(r i)⁻¹ : A)))) :
    let P := j z * (T : B)
    let u' := T⁻¹ ^ s * u.map j.toMonoidHom
    let v' := T⁻¹ ^ s * v.map j.toMonoidHom
    let r' (i : Fin 4) := T ^ n * (r i).map j.toMonoidHom
    (↑u'⁻¹ : B) + (↑v'⁻¹ : B) = P ^ s * (j U - P ^ n * (∑ i, (↑(r' i)⁻¹ : B))) := by
  intro P u' v' r'
  have hE (i : Fin 4) : (↑(r' i)⁻¹ : B) = (↑T⁻¹ : B) ^ n * j (↑(r i)⁻¹ : A) :=
    infinity_adjacent_transport_unit_inverse j T (r i) n
  have hU' : (↑u'⁻¹ : B) = (T : B) ^ s * j (↑u⁻¹ : A) := by
    dsimp only [u']
    rw [infinity_adjacent_transport_unit_inverse, inv_inv]
  have hV' : (↑v'⁻¹ : B) = (T : B) ^ s * j (↑v⁻¹ : A) := by
    dsimp only [v']
    rw [infinity_adjacent_transport_unit_inverse, inv_inv]
  rw [hU', hV', ← mul_add, ← map_add, h, map_mul, map_pow, map_sub, map_mul, map_pow, map_sum]
  simp_rw [hE]
  rw [← Finset.mul_sum]
  have hOuter : P ^ n * ((↑T⁻¹ : B) ^ n * ∑ i, j (↑(r i)⁻¹ : A)) =
      j z ^ n * ∑ i, j (↑(r i)⁻¹ : A) := by
    rw [show P = j z * (T : B) from rfl, mul_pow, mul_assoc, ← mul_assoc ((T : B) ^ n), inverse_power_cancel, one_mul]
  rw [hOuter, show P = j z * (T : B) from rfl, mul_pow]
  ring

end SaariVerification
