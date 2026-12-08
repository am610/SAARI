import SaariVerification.FiniteTrueTriangleOrders
import SaariVerification.HorizontalAffineResidue

namespace SaariVerification

open scoped BigOperators

/-- Differences along the path 01, 12, 23, with the first end oriented from 1 to 0. -/
def alternatingPathDifferences {A : Type*} [Sub A] (x : Fin 4 → A) : Fin 3 → A :=
  ![x 0 - x 1, x 2 - x 1, x 3 - x 2]

/-- Force from path edges on each body. The weights are inverse cubes. -/
def alternatingPathBodyForce {A : Type*} [Ring A] (d v : Fin 3 → A) : Fin 4 → A :=
  ![-d 0 * v 0, d 0 * v 0 + d 1 * v 1, -d 1 * v 1 + d 2 * v 2, -d 2 * v 2]

/-- The differences of the path forces give these relative accelerations. -/
def alternatingPathRelativeForce {A : Type*} [Ring A] (d v : Fin 3 → A) : Fin 3 → A :=
  ![-2 * d 0 * v 0 - d 1 * v 1,
    -d 0 * v 0 - 2 * d 1 * v 1 + d 2 * v 2,
    d 1 * v 1 - 2 * d 2 * v 2]

/-- The complement of the path consists of edges 02, 03 and 13. -/
def alternatingPathExteriorForce {A : Type*} [Ring A] (x : Fin 4 → A)
    (v : Fin 3 → A) : Fin 4 → A :=
  ![(x 2 - x 0) * v 0 + (x 3 - x 0) * v 1,
    (x 3 - x 1) * v 2,
    (x 0 - x 2) * v 0,
    (x 0 - x 3) * v 1 + (x 1 - x 3) * v 2]

set_option maxHeartbeats 3600000 in
/-- The exact four-body equations split into a singular path force and
regular forces from the three complementary edges. -/
theorem alternating_path_exact_accelerations {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) (x : Fin 4 → A)
    (r : Fin 3 → A) (e : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → F)
    (hSym : ∀ i j, W i j = W j i)
    (h01 : W 0 1 = (f (r 0))⁻¹) (h12 : W 1 2 = (f (r 1))⁻¹) (h23 : W 2 3 = (f (r 2))⁻¹)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹)
    (h13 : W 1 3 = (f (e 2 : A))⁻¹)
    (hForce : ∀ i, D (D (f (x i))) = ∑ j, (f (x j) - f (x i)) * W i j ^ 3) :
    let d := alternatingPathDifferences x
    let v (j : Fin 3) := (f (r j))⁻¹ ^ 3
    let ext := alternatingPathExteriorForce x (fun j => (↑(e j)⁻¹ : A) ^ 3)
    (∀ i, D (D (f (x i))) = alternatingPathBodyForce (f ∘ d) v i + f (ext i)) ∧
    (∀ i, D (D (f (d i))) = alternatingPathRelativeForce (f ∘ d) v i +
      f ((alternatingPathDifferences ext) i)) := by
  intro d v ext
  have h10 := (hSym 1 0).trans h01
  have h20 := (hSym 2 0).trans h02
  have h21 := (hSym 2 1).trans h12
  have h30 := (hSym 3 0).trans h03
  have h31 := (hSym 3 1).trans h13
  have h32 := (hSym 3 2).trans h23
  have hBody (i : Fin 4) : D (D (f (x i))) = alternatingPathBodyForce (f ∘ d) v i + f (ext i) := by
    fin_cases i
    · change D (D (f (x 0))) = _
      rw [hForce 0, Fin.sum_univ_four]
      simp only [h01, h02, h03, sub_self, zero_mul, zero_add]
      change _ = -f (x 0 - x 1) * v 0 +
        f ((x 2 - x 0) * (↑(e 0)⁻¹ : A) ^ 3 + (x 3 - x 0) * (↑(e 1)⁻¹ : A) ^ 3)
      simp only [v, map_add, map_mul, map_sub, map_pow, map_units_inv]
      ring
    · change D (D (f (x 1))) = _
      rw [hForce 1, Fin.sum_univ_four]
      simp only [h10, h12, h13, sub_self, zero_mul, add_zero]
      change _ = f (x 0 - x 1) * v 0 + f (x 2 - x 1) * v 1 +
        f ((x 3 - x 1) * (↑(e 2)⁻¹ : A) ^ 3)
      simp only [v, map_mul, map_sub, map_pow, map_units_inv]
    · change D (D (f (x 2))) = _
      rw [hForce 2, Fin.sum_univ_four]
      simp only [h20, h21, h23, sub_self, zero_mul, add_zero]
      change _ = -f (x 2 - x 1) * v 1 + f (x 3 - x 2) * v 2 +
        f ((x 0 - x 2) * (↑(e 0)⁻¹ : A) ^ 3)
      simp only [v, map_mul, map_sub, map_pow, map_units_inv]
      ring
    · change D (D (f (x 3))) = _
      rw [hForce 3, Fin.sum_univ_four]
      simp only [h30, h31, h32, sub_self, zero_mul, add_zero]
      change _ = -f (x 3 - x 2) * v 2 +
        f ((x 0 - x 3) * (↑(e 1)⁻¹ : A) ^ 3 + (x 1 - x 3) * (↑(e 2)⁻¹ : A) ^ 3)
      simp only [v, map_add, map_mul, map_sub, map_pow, map_units_inv]
      ring
  refine ⟨hBody, ?_⟩
  intro i
  fin_cases i
  · change D (D (f (x 0 - x 1))) =
      -2 * f (d 0) * v 0 - f (d 1) * v 1 + f (ext 0 - ext 1)
    rw [map_sub, map_sub, map_sub, hBody 0, hBody 1, map_sub]
    change -f (d 0) * v 0 + f (ext 0) - (f (d 0) * v 0 + f (d 1) * v 1 + f (ext 1)) = _
    ring
  · change D (D (f (x 2 - x 1))) =
      -f (d 0) * v 0 - 2 * f (d 1) * v 1 + f (d 2) * v 2 + f (ext 2 - ext 1)
    rw [map_sub, map_sub, map_sub, hBody 2, hBody 1, map_sub]
    change -f (d 1) * v 1 + f (d 2) * v 2 + f (ext 2) -
      (f (d 0) * v 0 + f (d 1) * v 1 + f (ext 1)) = _
    ring
  · change D (D (f (x 3 - x 2))) = f (d 1) * v 1 - 2 * f (d 2) * v 2 + f (ext 3 - ext 2)
    rw [map_sub, map_sub, map_sub, hBody 3, hBody 2, map_sub]
    change -f (d 2) * v 2 + f (ext 3) - (-f (d 1) * v 1 + f (d 2) * v 2 + f (ext 2)) = _
    ring

/-- The path inverse cube after multiplication by the largest length cubed. -/
def alternatingPathScaledWeight {A : Type*} [CommRing A]
    (z : A) (s : ℕ) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (i : Fin 3) : A :=
  z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3

/-- Dividing the common pole across the path force uses only powers
of its exact signed unit factors. -/
theorem map_alternating_path_scaled_weight {A F : Type*} [CommRing A] [Field F]
    (f : A →+* F) {z : A} (hz : f z ≠ 0)
    (s : ℕ) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (i : Fin 3) (hi : n i ≤ s) :
    f (alternatingPathScaledWeight z s n u i) =
      f z ^ (3 * s) * (f (z ^ n i * (u i : A)))⁻¹ ^ 3 := by
  let Z := f z
  have hPow : Z ^ (3 * s) = Z ^ (3 * (s - n i)) * (Z ^ n i) ^ 3 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hZi : (Z ^ n i) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero (n i) hz)
  change f (z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3) =
    Z ^ (3 * s) * (f (z ^ n i * (u i : A)))⁻¹ ^ 3
  rw [hPow]
  simp only [map_mul, map_pow, map_units_inv, ← show Z = f z from rfl]
  rw [mul_inv_rev, mul_pow]
  calc
    _ = Z ^ (3 * (s - n i)) * (f (u i : A))⁻¹ ^ 3 *
        ((Z ^ n i) ^ 3 * ((Z ^ n i) ^ 3)⁻¹) := by rw [mul_inv_cancel₀ hZi, mul_one]
    _ = _ := by rw [inv_pow]; ring

/-- A nonzero scaled acceleration residue bounds the time order from below
on a horizontal chart. -/
theorem horizontal_scaled_acceleration_le_of_residue_ne_zero {k A F : Type*}
    [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m : ℕ) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a p : A) (i s : ℕ) (hp : f p = f z ^ s * Dtime (Dtime (f z ^ i * f a)))
    (hUnit : IsLocalRing.residue A p ≠ 0) : i + s ≤ 2 * m := by
  by_contra! hLess
  let e := i + s - 2 * m
  have he : 0 < e := by dsimp only [e]; omega
  have hScale := horizontal_scaled_second_derivative f Dtime D hz hDz m hD a i
  have hPow : f z ^ (i + s) = f z ^ e * f z ^ (2 * m) := by
    rw [← pow_add]
    congr 1
    dsimp only [e]
    omega
  have hEq : p = z ^ e * D (D a) := by
    apply hf
    apply mul_left_cancel₀ (pow_ne_zero i hz)
    rw [hp, ← mul_assoc, ← pow_add, hPow, mul_assoc, hScale, map_mul, map_pow]
    ring
  exact hUnit (by rw [hEq, map_mul, map_pow, hzR, zero_pow he.ne', zero_mul])

end SaariVerification
