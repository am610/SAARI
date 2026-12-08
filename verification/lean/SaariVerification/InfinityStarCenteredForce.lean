import SaariVerification.FiniteTriangleHorizontal

namespace SaariVerification

open scoped BigOperators

private theorem star_inner_force_sum {F : Type*} [Field F]
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) (u x : Fin 3 → F)
    (h01 : W (Fin.succ 0) (Fin.succ 1) = u 0)
    (h12 : W (Fin.succ 1) (Fin.succ 2) = u 1)
    (h20 : W (Fin.succ 2) (Fin.succ 0) = u 2) (i : Fin 3) :
    (∑ j : Fin 3, (x j - x i) * W i.succ j.succ ^ 3) =
      triangleWeightedForce (fun j => u j ^ 3) x i := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change (x 0 - x 0) * _ + (x 1 - x 0) * W (Fin.succ 0) (Fin.succ 1) ^ 3 +
        (x 2 - x 0) * W (Fin.succ 0) (Fin.succ 2) ^ 3 = _
    rw [sub_self, zero_mul, zero_add, h01, hSym (Fin.succ 0) (Fin.succ 2), h20]
    rfl
  · change (x 0 - x 1) * W (Fin.succ 1) (Fin.succ 0) ^ 3 + (x 1 - x 1) * _ +
        (x 2 - x 1) * W (Fin.succ 1) (Fin.succ 2) ^ 3 = _
    rw [sub_self, zero_mul, add_zero, hSym (Fin.succ 1) (Fin.succ 0), h01, h12]
    rfl
  · change (x 0 - x 2) * W (Fin.succ 2) (Fin.succ 0) ^ 3 +
        (x 1 - x 2) * W (Fin.succ 2) (Fin.succ 1) ^ 3 + (x 2 - x 2) * _ = _
    rw [sub_self, zero_mul, add_zero, h20, hSym (Fin.succ 2) (Fin.succ 1), h12]
    exact add_comm _ _

set_option maxHeartbeats 4700000 in
/-- The centered star force separates into the scaled internal Newtonian
force and the crossing residual after the center acceleration is removed.
The weights are signed, so this also covers the polar circular column. -/
theorem infinity_star_centered_force_of_scaled_column {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (T : F →ₗ[k] F) {z : A} (hz : f z ≠ 0)
    (a b : ℤ) (n s : ℕ) (x r : Fin 3 → A) (p : A) (u e : Fin 3 → Aˣ)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) :
    let Z := f z
    let v (i : Fin 3) := Z ^ a * f (x i)
    let C := Fin.cons (α := fun _ => F) (3 * f p) (fun i => v i - f p)
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ i, 4 * f p - v i = Z ^ b * f (r i)) →
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 →
    W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, T (T (C i)) = ∑ j, (C j - C i) * W i j ^ 3) →
    ∃ q : A, T (T (f p)) = Z ^ (b + 3 * (n : ℤ)) * f q ∧
      ∀ i, T (T (v i)) =
        Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) +
        Z ^ (b + 3 * (n : ℤ)) * f (r i * (e i : A) ^ 3 + q) := by
  intro Z v C l hRel hOuter h01 h12 h20 hAccel
  let t := Z ^ (b + 3 * (n : ℤ))
  let R (i : Fin 3) := r i * (e i : A) ^ 3
  have hR (i : Fin 3) : (C 0 - C i.succ) * W 0 i.succ ^ 3 = t * f (R i) := by
    have he : C 0 - C i.succ = 4 * f p - v i := by
      change 3 * f p - (v i - f p) = _
      ring
    have hp : (Z ^ n) ^ 3 = Z ^ (3 * (n : ℤ)) := by
      rw [← zpow_natCast Z n, ← zpow_natCast _ 3, ← zpow_mul, mul_comm]
      rfl
    rw [he, hRel, hOuter, mul_pow, hp]
    change _ = Z ^ (b + 3 * (n : ℤ)) * f (r i * (e i : A) ^ 3)
    rw [zpow_add₀ (show Z ≠ 0 from hz), map_mul, map_pow]
    ring
  have hOut : T (T (C 0)) = -(t * ∑ i, f (R i)) := by
    rw [hAccel, Fin.sum_univ_succ, sub_self, zero_mul, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hR]
    ring
  let q := -(algebraMap k A (3 : k)⁻¹ * ∑ i, R i)
  have hCenter : T (T (f p)) = t * f q := by
    have hInv : algebraMap k F (3 : k)⁻¹ * (3 : F) = 1 := by
      rw [← map_ofNat (algebraMap k F) 3, ← map_mul, inv_mul_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
    have he : f p = (3 : k)⁻¹ • C 0 := by
      change f p = (3 : k)⁻¹ • (3 * f p)
      rw [Algebra.smul_def, ← mul_assoc, hInv, one_mul]
    rw [he, map_smul, map_smul, hOut, Algebra.smul_def]
    simp only [q, map_neg, map_mul, map_sum, f.commutes]
    ring
  have hWeights (i : Fin 3) : l i ^ 3 = (Z ^ (3 * s))⁻¹ * ((f (u i : A))⁻¹) ^ 3 := by
    simp only [l, mul_inv_rev, mul_pow, ← inv_pow, ← pow_mul, Nat.mul_comm s 3]
    rw [mul_comm]
  have hInner (i : Fin 3) : (∑ j : Fin 3, (v j - v i) * W i.succ j.succ ^ 3) =
      Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) := by
    rw [star_inner_force_sum W hSym l v h01 h12 h20, show f (triangleLiftedForce u x i) =
      f.toRingHom (triangleWeightedForce (fun j => (↑(u j)⁻¹ : A) ^ 3) x i) from rfl, map_triangle_weighted_force]
    have he : (f.toRingHom ∘ fun j => (↑(u j)⁻¹ : A) ^ 3) =
        fun j => ((f (u j : A))⁻¹) ^ 3 := by
      funext j
      change f ((↑(u j)⁻¹ : A) ^ 3) = _
      rw [map_pow, map_units_inv]
    have hScale (w x : Fin 3 → F) (a b : F) (j : Fin 3) :
        triangleWeightedForce (fun j => a * w j) (fun j => b * x j) j =
          b * a * triangleWeightedForce w x j := by
      fin_cases j <;> simp [triangleWeightedForce] <;> ring
    simp only [hWeights, he]
    change triangleWeightedForce (fun j => (Z ^ (3 * s))⁻¹ * ((f (u j : A))⁻¹) ^ 3)
      (fun j => Z ^ a * (f.toRingHom ∘ x) j) i = _
    rw [hScale]
    ring
  refine ⟨q, hCenter, fun i => ?_⟩
  have hv : v i = C i.succ + f p := by
    change v i = v i - f p + f p
    exact (sub_add_cancel _ _).symm
  have hContrib : (C 0 - C i.succ) * W i.succ 0 ^ 3 = t * f (R i) := by
    rw [hSym i.succ 0, hR]
  have hTerms : (∑ j : Fin 3, (C j.succ - C i.succ) * W i.succ j.succ ^ 3) =
      Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) := by
    simp only [C, Fin.cons_succ, sub_sub_sub_cancel_right]
    exact hInner i
  conv_lhs => rw [hv]
  rw [map_add, map_add, hAccel, Fin.sum_univ_succ, hCenter, hContrib, hTerms, map_add]
  ring

set_option maxHeartbeats 3900000 in
/-- For the two circular weights of a star, the crossing accelerations
have orders at least `n` and `3*n` in the frame with regular centers. -/
theorem infinity_star_centered_force_equations {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (P M : F →ₗ[k] F) {z : A} (hz : f z ≠ 0)
    (n s : ℕ) (x y : Fin 3 → A) (p q : A) (u e : Fin 3 → Aˣ)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) :
    let Z := f z
    let a : ℤ := -(2 * (n : ℤ))
    let b : ℤ := 2 * ((n : ℤ) + (s : ℤ))
    let X := Fin.cons (α := fun _ => F) (3 * f p) (fun i => Z ^ a * f (x i) - f p)
    let Y := Fin.cons (α := fun _ => F) (3 * f q) (fun i => Z ^ b * f (y i) - f q)
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 →
    W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * W i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * W i j ^ 3) →
    ∃ (ep eq : A) (ex ey : Fin 3 → A),
      P (P (f p)) = Z ^ (n : ℤ) * f ep ∧
      M (M (f q)) = Z ^ (3 * (n : ℤ)) * f eq ∧
      (∀ i, P (P (Z ^ a * f (x i))) =
        Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ (n : ℤ) * f (ex i)) ∧
      (∀ i, M (M (Z ^ b * f (y i))) =
        Z ^ b * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u y i)) + Z ^ (3 * (n : ℤ)) * f (ey i)) := by
  intro Z a b X Y l hOuter h01 h12 h20 hForceX hForceY
  let rx (i : Fin 3) := 4 * (z ^ (2 * n) * p) - x i
  let ry (i : Fin 3) := 4 * q - z ^ (2 * (n + s)) * y i
  have hScale : Z ^ a * Z ^ (2 * n) = 1 := by
    rw [← zpow_natCast Z (2 * n), ← zpow_add₀ hz, show a + ((2 * n : ℕ) : ℤ) = 0 by
      dsimp only [a]; push_cast; omega, zpow_zero]
  have hx (i : Fin 3) : 4 * f p - Z ^ a * f (x i) = Z ^ a * f (rx i) := by
    simp only [rx, map_sub, map_mul, map_pow, map_ofNat]
    change 4 * f p - Z ^ a * f (x i) = Z ^ a * (4 * (Z ^ (2 * n) * f p) - f (x i))
    linear_combination -(4 * f p) * hScale
  have hy (i : Fin 3) : 4 * f q - Z ^ b * f (y i) = Z ^ (0 : ℤ) * f (ry i) := by
    simp only [ry, zpow_zero, one_mul, map_sub, map_mul, map_pow, map_ofNat]
    change 4 * f q - Z ^ b * f (y i) = 4 * f q - Z ^ (2 * (n + s)) * f (y i)
    have hb : b = ((2 * (n + s) : ℕ) : ℤ) := by dsimp only [b]; push_cast; ring
    rw [hb, zpow_natCast]
  obtain ⟨ep, hp, hpx⟩ := infinity_star_centered_force_of_scaled_column f P hz a a n s x rx p u e W hSym
    hx hOuter h01 h12 h20 hForceX
  obtain ⟨eq, hq, hqy⟩ := infinity_star_centered_force_of_scaled_column f M hz b 0 n s y ry q u e W hSym
    hy hOuter h01 h12 h20 hForceY
  have ha : a + 3 * (n : ℤ) = (n : ℤ) := by dsimp only [a]; omega
  simp only [ha, zero_add] at hp hq hpx hqy
  exact ⟨ep, eq, _, _, hp, hq, hpx, hqy⟩

end SaariVerification
