import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTriangleHorizontal

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 5200000 in
/-- Replacing the parameter by a unit multiple and rotating the
circular frame preserves the centered star representation, the
divided signed-length equations, and the physical reciprocal scales. -/
theorem infinity_star_gauge_coordinate_transport {A B F : Type*}
    [CommRing A] [CommRing B] [Field F]
    (j : A →+* B) (f : B →+* F) (time rotation : Bˣ)
    (z : A) (n s : ℕ)
    (x y : Fin 3 → A) (u e : Fin 3 → Aˣ)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) :
    let T := f (time : B)
    let R := f (rotation : B)
    let Z := f (j z)
    let Z' := T * Z
    let α : Bˣ := time ^ (2 * n) * rotation
    let β : Bˣ := time⁻¹ ^ (2 * (n + s)) * rotation⁻¹
    let x' (i : Fin 3) := (α : B) * j (x i)
    let y' (i : Fin 3) := (β : B) * j (y i)
    let u' (i : Fin 3) := time⁻¹ ^ s * (u i).map j.toMonoidHom
    let e' (i : Fin 3) := time⁻¹ ^ n * (e i).map j.toMonoidHom
    (∑ i, x' i) = 0 ∧ (∑ i, y' i) = 0 ∧
    (∀ i, (u' i : B) ^ 2 = triangleEdgeProduct x' y' i) ∧
    (∀ i, Z' ^ (-(2 * (n : ℤ))) * f (x' i) = R * (Z ^ (-(2 * (n : ℤ))) * f (j (x i)))) ∧
    (∀ i, Z' ^ (2 * (n + s)) * f (y' i) = R⁻¹ * (Z ^ (2 * (n + s)) * f (j (y i)))) ∧
    (∀ i, Z' ^ s * f (u' i : B) = Z ^ s * f (j (u i : A))) ∧
    (∀ i, Z' ^ n * f (e' i : B) = Z ^ n * f (j (e i : A))) := by
  intro T R Z Z' α β x' y' u' e'
  have hT : T ≠ 0 := (time.isUnit.map f).ne_zero
  have hCenter (v : Fin 3 → A) (w : B) (hv : (∑ i, v i) = 0) : (∑ i, w * j (v i)) = 0 := by
    rw [← Finset.mul_sum, ← map_sum, hv, map_zero, mul_zero]
  have hαβ : α * β = time⁻¹ ^ (2 * s) := by
    dsimp only [α, β]
    rw [show 2 * (n + s) = 2 * n + 2 * s by omega, pow_add]
    calc
      _ = ((time ^ (2 * n) * time⁻¹ ^ (2 * n)) * (rotation * rotation⁻¹)) * time⁻¹ ^ (2 * s) := by ac_rfl
      _ = _ := by rw [← mul_pow, mul_inv_cancel, one_pow, mul_inv_cancel, one_mul, one_mul]
  have hProduct (i : Fin 3) :
      triangleEdgeProduct x' y' i = ((α : B) * (β : B)) * triangleEdgeProduct (j ∘ x) (j ∘ y) i := by
    have hPair (v w : Fin 3) : (x' v - x' w) * (y' v - y' w) =
        ((α : B) * (β : B)) * ((j (x v) - j (x w)) * (j (y v) - j (y w))) := by
      dsimp only [x', y']
      ring
    fin_cases i
    · exact hPair 1 0
    · exact hPair 2 1
    · exact hPair 0 2
  have hSq' (i : Fin 3) : (u' i : B) ^ 2 = triangleEdgeProduct x' y' i := by
    rw [hProduct, ← Units.val_mul, hαβ, ← map_triangle_edge_product, ← hSq]
    simp only [u', Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe,
      map_pow, mul_pow, ← pow_mul, Nat.mul_comm s 2]
    rfl
  have hShift (r : ℕ) (v : F) : (T * Z) ^ r * (T⁻¹ ^ r * v) = Z ^ r * v := by
    rw [mul_pow, inv_pow]
    calc
      _ = (T ^ r * (T ^ r)⁻¹) * (Z ^ r * v) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero r hT), one_mul]
  refine ⟨hCenter x (α : B) hx, hCenter y (β : B) hy, hSq', ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [x', α, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, ← show f (time : B) = T from rfl,
      ← show f (rotation : B) = R from rfl]
    change (T * Z) ^ (-(2 * (n : ℤ))) * (T ^ (2 * n) * R * f (j (x i))) =
      R * (Z ^ (-(2 * (n : ℤ))) * f (j (x i)))
    rw [mul_zpow, show -(2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    calc
      _ = (T ^ (2 * n) * (T ^ (2 * n))⁻¹) * (R * ((Z ^ (2 * n))⁻¹ * f (j (x i)))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hT), one_mul]
  · intro i
    simp only [y', β, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv]
    change (T * Z) ^ (2 * (n + s)) * (T⁻¹ ^ (2 * (n + s)) * R⁻¹ * f (j (y i))) =
      R⁻¹ * (Z ^ (2 * (n + s)) * f (j (y i)))
    rw [mul_assoc (T⁻¹ ^ (2 * (n + s))), hShift]
    ring
  · intro i
    simp only [u', Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe,
      map_mul, map_pow, map_units_inv]
    change (T * Z) ^ s * (T⁻¹ ^ s * f (j (u i : A))) = _
    exact hShift s _
  · intro i
    simp only [e', Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe,
      map_mul, map_pow, map_units_inv]
    change (T * Z) ^ n * (T⁻¹ ^ n * f (j (e i : A))) = _
    exact hShift n _

end SaariVerification
