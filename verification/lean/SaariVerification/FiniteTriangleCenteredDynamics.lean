import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTriangleHorizontalExclusion

/-!
The four inertial equations in centered triangle coordinates. The
acceleration of the inner center subtracts the mean exterior force.
-/
namespace SaariVerification

open scoped BigOperators

private theorem inner_force_sum {F : Type*} [Field F]
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (f p : Fin 3 → F)
    (h01 : W (Fin.succ 0) (Fin.succ 1) = f 0)
    (h12 : W (Fin.succ 1) (Fin.succ 2) = f 1)
    (h20 : W (Fin.succ 2) (Fin.succ 0) = f 2)
    (i : Fin 3) :
    (∑ j : Fin 3, (p j - p i) * W i.succ j.succ ^ 3) =
      triangleWeightedForce (fun j => f j ^ 3) p i := by
  have h10 := (hSym (Fin.succ 1) (Fin.succ 0)).trans h01
  have h21 := (hSym (Fin.succ 2) (Fin.succ 1)).trans h12
  have h02 := (hSym (Fin.succ 0) (Fin.succ 2)).trans h20
  rw [Fin.sum_univ_three]
  fin_cases i
  · change (p 0 - p 0) * _ + (p 1 - p 0) * W (Fin.succ 0) (Fin.succ 1) ^ 3 +
        (p 2 - p 0) * W (Fin.succ 0) (Fin.succ 2) ^ 3 = _
    rw [sub_self, zero_mul, zero_add, h01, h02]
    rfl
  · change (p 0 - p 1) * W (Fin.succ 1) (Fin.succ 0) ^ 3 + (p 1 - p 1) * _ +
        (p 2 - p 1) * W (Fin.succ 1) (Fin.succ 2) ^ 3 = _
    rw [sub_self, zero_mul, add_zero, h10, h12]
    rfl
  · change (p 0 - p 2) * W (Fin.succ 2) (Fin.succ 0) ^ 3 +
        (p 1 - p 2) * W (Fin.succ 2) (Fin.succ 1) ^ 3 + (p 2 - p 2) * _ = _
    rw [sub_self, zero_mul, add_zero, h20, h21]
    change _ = (p 1 - p 2) * f 1 ^ 3 + (p 0 - p 2) * f 2 ^ 3
    rw [add_comm]

/-- Split an inner body's acceleration into triangle forces and the
force from the fourth body. The triangle lengths need not be equal. -/
theorem finite_triangle_inner_acceleration {F : Type*} [Field F]
    (D : F → F) (X : Fin 4 → F) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (w : Fin 3 → F) (h01 : W 1 2 = w 0) (h12 : W 2 3 = w 1) (h20 : W 3 1 = w 2)
    (hForce : ∀ i, D (D (X i)) = ∑ j, (X j - X i) * W i j ^ 3) (i : Fin 3) :
    D (D (X i.succ)) = triangleWeightedForce (fun j => w j ^ 3) (X ∘ Fin.succ) i +
      (X 0 - X i.succ) * W i.succ 0 ^ 3 := by
  rw [hForce, Fin.sum_univ_succ, add_comm]
  exact congrArg (fun u => u + (X 0 - X i.succ) * W i.succ 0 ^ 3)
    (inner_force_sum W hSym w (X ∘ Fin.succ) h01 h12 h20 i)

/-- The centered triangle equations hold even when one exterior
weight has a pole. The mean exterior force acts on the center. -/
theorem finite_triangle_centered_field_acceleration {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (X : Fin 4 → F) (x : Fin 3 → F) (p : F)
    (hX : X = Fin.cons (α := fun _ => F) (3 * p) (fun i => x i - p))
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) (w : Fin 3 → F)
    (h01 : W 1 2 = w 0) (h12 : W 2 3 = w 1) (h20 : W 3 1 = w 2)
    (hForce : ∀ i, D (D (X i)) = ∑ j, (X j - X i) * W i j ^ 3) :
    let E (i : Fin 3) := (4 * p - x i) * W 0 i.succ ^ 3
    D (D p) = -(∑ i, E i) / 3 ∧
    ∀ i, D (D (x i)) = triangleWeightedForce (fun j => w j ^ 3) x i + E i - (∑ j, E j) / 3 := by
  intro E
  have h₀ : X 0 = 3 * p := by rw [hX, Fin.cons_zero]
  have h₁ (i : Fin 3) : X i.succ = x i - p := by rw [hX, Fin.cons_succ]
  have hDiff (i : Fin 3) : X 0 - X i.succ = 4 * p - x i := by rw [h₀, h₁]; ring
  have hD (v : F) : D (3 * v) = 3 * D v := by
    rw [D.leibniz, show D (3 : F) = 0 from D.map_natCast 3, smul_eq_mul, smul_zero, add_zero]
  have hOut : D (D p) = -(∑ i, E i) / 3 := by
    have h := hForce 0
    have he : (∑ i : Fin 3, (X i.succ - X 0) * W 0 i.succ ^ 3) = -(∑ i, E i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (X i.succ - X 0) * W 0 i.succ ^ 3 = -((4 * p - x i) * W 0 i.succ ^ 3)
      rw [← hDiff]
      ring
    rw [Fin.sum_univ_succ, sub_self, zero_mul, zero_add, he, h₀, hD, hD] at h
    apply (eq_div_iff (by norm_num : (3 : F) ≠ 0)).2
    linear_combination h
  refine ⟨hOut, fun i => ?_⟩
  have h := finite_triangle_inner_acceleration D X W hSym w h01 h12 h20 hForce i
  have he : (X 0 - X i.succ) * W i.succ 0 ^ 3 = E i := by
    rw [hDiff, hSym i.succ 0]
  have hInner : triangleWeightedForce (fun j => w j ^ 3) (X ∘ Fin.succ) i =
      triangleWeightedForce (fun j => w j ^ 3) x i := by
    have hP : X ∘ Fin.succ = fun j => x j - p := funext h₁
    rw [hP]
    fin_cases i <;> simp only [triangleWeightedForce, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, sub_sub_sub_cancel_right]
  rw [he, hInner, h₁, map_sub D, map_sub D, hOut] at h
  linear_combination h

set_option maxHeartbeats 1700000 in
/-- Centering a circular column of the three inner bodies subtracts
    the mean exterior force. The inner contribution to the acceleration
    has physical order `t - 3*n` when the column is divided by `z^t`. -/
theorem finite_nontrue_triangle_centered_acceleration {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) {z : A} (hz : f z ≠ 0)
    (n t : ℕ) (ht : t ≤ 3 * n) (u e : Fin 3 → Aˣ)
    (x : Fin 4 → A) (p : Fin 3 → A) (w : A)
    (hX : x = Fin.cons (α := fun _ => A) (3 * w) (fun j => z ^ t * p j - w))
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹)
    (h01 : W (Fin.succ 0) (Fin.succ 1) = (f z ^ n * f (u 0 : A))⁻¹)
    (h12 : W (Fin.succ 1) (Fin.succ 2) = (f z ^ n * f (u 1 : A))⁻¹)
    (h20 : W (Fin.succ 2) (Fin.succ 0) = (f z ^ n * f (u 2 : A))⁻¹)
    (hForce : ∀ i, D (D (f (x i))) = ∑ j, (f (x j) - f (x i)) * W i j ^ 3) :
    let c (j : Fin 3) := 4 * w - z ^ t * p j
    (D (D (f w)) = -(algebraMap k F (3 : k)⁻¹ *
      (∑ j, f (c j * (↑(e j)⁻¹ : A) ^ 3)))) ∧
    ∀ i, D (D (f z ^ t * f (p i))) =
      (f z ^ (3 * n - t))⁻¹ * f (triangleLiftedForce u p i) +
      f (triangleCenteredExteriorForce (k := k) e c i) := by
  intro c
  let Q (j : Fin 3) := f (c j * (↑(e j)⁻¹ : A) ^ 3)
  let Z (j : Fin 3) := f z ^ t * f (p j)
  have h₀ : x 0 = 3 * w := by rw [hX, Fin.cons_zero]
  have h₁ (j : Fin 3) : x j.succ = z ^ t * p j - w := by rw [hX, Fin.cons_succ]
  have h₁f (j : Fin 3) : f (x j.succ) = Z j - f w := by
    rw [h₁, map_sub, map_mul, map_pow]
  have hOuter (j : Fin 3) : f (x 0) - f (x j.succ) = f (c j) := by
    rw [h₀, map_mul, map_ofNat, h₁f]
    simp only [c, map_sub, map_mul, map_ofNat, map_pow, Z]
    ring
  have hQ (j : Fin 3) : Q j = f (c j) * ((f (e j : A))⁻¹) ^ 3 := by
    dsimp only [Q]
    rw [map_mul, map_pow, map_units_inv]
  have hOutside : D (D (f (x 0))) = -(∑ j, Q j) := by
    rw [hForce, Fin.sum_univ_succ, sub_self, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hExt, hQ, ← hOuter]
    ring
  have hCenter : D (D (f w)) = -(algebraMap k F (3 : k)⁻¹ * (∑ j, Q j)) := by
    have hw : f w = algebraMap k F (3 : k)⁻¹ * f (x 0) := by
      rw [h₀, map_mul, map_ofNat]
      have hInv : algebraMap k F (3 : k)⁻¹ * (3 : F) = 1 := by
        rw [← map_ofNat (algebraMap k F) 3, ← map_mul,
          inv_mul_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
      rw [← mul_assoc, hInv, one_mul]
    rw [hw, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero,
      D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero, hOutside, mul_neg]
  have hLift (i : Fin 3) : f (triangleLiftedForce u p i) =
      triangleWeightedForce (fun j => ((f (u j : A))⁻¹) ^ 3) (f ∘ p) i := by
    change f.toRingHom (triangleWeightedForce (fun j => (↑(u j)⁻¹ : A) ^ 3) p i) = _
    rw [map_triangle_weighted_force]
    have he : (f.toRingHom ∘ fun j => (↑(u j)⁻¹ : A) ^ 3) =
        fun j => ((f (u j : A))⁻¹) ^ 3 := by
      funext j
      change f ((↑(u j)⁻¹ : A) ^ 3) = _
      rw [map_pow, map_units_inv]
    rw [he]
    rfl
  have hInner (i : Fin 3) :
      (∑ j : Fin 3, (Z j - Z i) * W i.succ j.succ ^ 3) =
        (f z ^ (3 * n - t))⁻¹ * f (triangleLiftedForce u p i) := by
    rw [inner_force_sum W hSym (fun j => (f z ^ n * f (u j : A))⁻¹) Z h01 h12 h20,
      hLift]
    let wgt (j : Fin 3) := ((f (u j : A))⁻¹) ^ 3
    have hWeights (j : Fin 3) : ((f z ^ n * f (u j : A))⁻¹) ^ 3 =
        (f z ^ (3 * n))⁻¹ * wgt j := by
      simp only [wgt, mul_inv_rev, mul_pow, ← inv_pow, ← pow_mul, Nat.mul_comm n 3]
      exact mul_comm _ _
    have hPower : f z ^ t * (f z ^ (3 * n))⁻¹ = (f z ^ (3 * n - t))⁻¹ := by
      have he := pow_add (f z) t (3 * n - t)
      rw [Nat.add_sub_of_le ht] at he
      rw [he, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
    simp only [hWeights]
    change triangleWeightedForce (fun j => (f z ^ (3 * n))⁻¹ * wgt j) Z i = _
    have hScale (w x : Fin 3 → F) (a b : F) (j : Fin 3) :
        triangleWeightedForce (fun j => a * w j) (fun j => b * x j) j =
          (b * a) * triangleWeightedForce w x j := by
      fin_cases j <;> simp [triangleWeightedForce] <;> ring
    rw [show Z = (fun j => f z ^ t * (f ∘ p) j) from rfl, hScale, hPower]
  have hExtScaled (i : Fin 3) : f (triangleCenteredExteriorForce (k := k) e c i) =
      Q i - algebraMap k F (3 : k)⁻¹ * (∑ j, Q j) := by
    simp only [triangleCenteredExteriorForce, map_add, map_sub, map_mul, map_sum, f.commutes, Q]
  refine ⟨hCenter, fun i => ?_⟩
  change D (D (Z i)) = _
  have hZi : Z i = f (x i.succ) + f w := by rw [h₁f, sub_add_cancel]
  rw [hZi, map_add, map_add, hForce, Fin.sum_univ_succ, hCenter, hExtScaled]
  have hOuterTerm : (f (x 0) - f (x i.succ)) * W i.succ 0 ^ 3 = Q i := by
    rw [hSym i.succ 0, hExt, hOuter, hQ]
  have hInnerTerms : (∑ j : Fin 3, (f (x j.succ) - f (x i.succ)) * W i.succ j.succ ^ 3) =
      (f z ^ (3 * n - t))⁻¹ * f (triangleLiftedForce u p i) := by
    simp only [h₁f, sub_sub_sub_cancel_right]
    exact hInner i
  rw [hOuterTerm, hInnerTerms]
  ring

end SaariVerification
