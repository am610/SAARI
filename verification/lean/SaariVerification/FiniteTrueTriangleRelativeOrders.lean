import SaariVerification.FiniteTrueTriangleOrders
import SaariVerification.FiniteTrueTriangleCritical
import SaariVerification.FiniteTrueTriangleStrictGap

namespace SaariVerification

private theorem triangle_relative_force_reverse {F : Type*} [Field F]
    (p q r₁ r₂ r₃ ext : F) :
    -triangleRelativeNewtonForce p q r₁ r₂ r₃ ext =
      triangleRelativeNewtonForce (-p) (q - p) r₁ r₃ r₂ (-ext) := by
  unfold triangleRelativeNewtonForce
  ring

private theorem triangle_relative_force_change_origin {F : Type*} [Field F]
    (p q r₁ r₂ r₃ smallExt largeExt : F) :
    triangleRelativeNewtonForce q p r₂ r₁ r₃ largeExt -
      triangleRelativeNewtonForce p q r₁ r₂ r₃ smallExt =
      triangleRelativeNewtonForce (q - p) (-p) r₃ r₁ r₂ (largeExt - smallExt) := by
  unfold triangleRelativeNewtonForce
  ring

set_option maxHeartbeats 8600000 in
private theorem finite_true_triangle_oriented_horizontal_order {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v r H P B : Aˣ) (X Y otherY extX extH extY extOtherY : A)
    (hX : X = z ^ (2 * (s - t)) * (P : A)) (hY : Y = z ^ (2 * t) * (B : A))
    (hSquareX : X * Y = (z ^ s * (u : A)) ^ 2)
    (hSquareH : (H : A) * otherY = (z ^ s * (v : A)) ^ 2)
    (hSmallSquare : ((H : A) - X) * (otherY - Y) = (z ^ t * (r : A)) ^ 2)
    (hOpp : IsLocalRing.residue A (u : A) = -IsLocalRing.residue A (v : A))
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (r : A)))⁻¹ ∈ f.toRingHom.range) :
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    Dtime (Dtime (f X)) = triangleRelativeNewtonForce (f X) (f (H : A)) r₁ r₂ r₃ (f extX) →
    Dtime (Dtime (f (H : A))) = triangleRelativeNewtonForce (f (H : A)) (f X) r₂ r₁ r₃ (f extH) →
    Dtime (Dtime (f Y)) = triangleRelativeNewtonForce (f Y) (f otherY) r₁ r₂ r₃ (f extY) →
    Dtime (Dtime (f otherY)) = triangleRelativeNewtonForce (f otherY) (f Y) r₂ r₁ r₃ (f extOtherY) →
    3 * s + 2 * (s - t) < 2 * m ∧
      (d (IsLocalRing.residue A (H : A)) ≠ 0 → 3 * s + 3 * (s - t) < 2 * m) := by
  intro r₁ r₂ r₃ hForX hForH hForY hForOtherY
  let Q := (↑H⁻¹ : A) * (v : A) ^ 2
  have hProductP : (P : A) * (B : A) = (u : A) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz.ne_zero)
    have hEq := hSquareX
    rw [hX, hY, mul_mul_mul_comm, ← pow_add, show 2 * (s - t) + 2 * t = 2 * s by omega,
      mul_pow, ← pow_mul, Nat.mul_comm s 2] at hEq
    exact hEq
  have hProductQ : Q * (H : A) = (v : A) ^ 2 := by
    dsimp only [Q]
    rw [mul_right_comm, Units.inv_mul, one_mul]
  have hQ : otherY = z ^ (2 * s) * Q := by
    apply mul_left_cancel₀ H.ne_zero
    rw [hSquareH, mul_pow, ← pow_mul, Nat.mul_comm s 2, mul_left_comm,
      mul_comm (H : A) Q, hProductQ]
  have hOpp' : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) := by
    rw [hOpp, neg_neg]
  have hF₁ : Dtime (Dtime (f z ^ (2 * (s - t)) * f (P : A))) =
      triangleRelativeNewtonForce (f z ^ (2 * (s - t)) * f (P : A)) (f (H : A))
        r₁ r₂ r₃ (f extX) := by simpa only [hX, map_mul, map_pow] using hForX
  have hF₂ : Dtime (Dtime (f (H : A))) =
      triangleRelativeNewtonForce (f (H : A)) (f z ^ (2 * (s - t)) * f (P : A))
        r₂ r₁ r₃ (f extH) := by simpa only [hX, map_mul, map_pow] using hForH
  have hF₃ : Dtime (Dtime (f z ^ (2 * t) * f (B : A))) =
      triangleRelativeNewtonForce (f z ^ (2 * t) * f (B : A)) (f z ^ (2 * s) * f Q)
        r₁ r₂ r₃ (f extY) := by simpa only [hY, hQ, map_mul, map_pow] using hForY
  have hF₄ : Dtime (Dtime (f z ^ (2 * s) * f Q)) =
      triangleRelativeNewtonForce (f z ^ (2 * s) * f Q) (f z ^ (2 * t) * f (B : A))
        r₂ r₁ r₃ (f extOtherY) := by simpa only [hY, hQ, map_mul, map_pow] using hForOtherY
  have hSmall : ((H : A) - z ^ (2 * (s - t)) * (P : A)) *
      (z ^ (2 * s) * Q - z ^ (2 * t) * (B : A)) = (z ^ t * (r : A)) ^ 2 := by
    simpa only [hX, hY, hQ] using hSmallSquare
  exact ⟨finite_true_triangle_newtonian_horizontal_order_strict f hf Dtime D d hd hz hDz m s t hst hD
    u v r H B (P : A) Q extX extH extY extOtherY hProductP hProductQ hOpp' hF₁ hF₂ hF₃ hF₄,
    fun hVar => (finite_true_triangle_newtonian_strict_gap f hf Dtime D d hd hz hDz m s t ht hst hD
      u v r H B (P : A) Q extX extH extY extOtherY hProductP hProductQ hOpp' hSmall hPotential hVar
      hF₁ hF₂ hF₃ hF₄).1⟩

set_option maxHeartbeats 14200000 in
/-- The two possible orientations of the true edge give the same
strict force-order bound and the same strengthened bound when the
large circular residue varies. -/
theorem finite_true_triangle_relative_order_bounds {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (x y : Fin 3 → A) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (hn : ∀ a, 0 < n a)
    (hX₀ : IsLocalRing.residue A (x 0) = 0) (hX₁ : IsUnit (x 1)) (hX₂ : IsUnit (x 2))
    (hX : x 0 = x 1 - x 2) (hY : y 0 = y 1 - y 2)
    (hSquare : ∀ a, x a * y a = (z ^ n a * (u a : A)) ^ 2)
    (hPotential : (∑ a, (f (z ^ n a * (u a : A)))⁻¹) ∈ f.toRingHom.range)
    (extX extH extY extOtherY : A) :
    let r (a : Fin 3) := f (z ^ n a * (u a : A))
    Dtime (Dtime (f (x 0))) = triangleRelativeNewtonForce (f (x 0)) (f (x 1)) (r 0) (r 1) (r 2) (f extX) →
    Dtime (Dtime (f (x 1))) = triangleRelativeNewtonForce (f (x 1)) (f (x 0)) (r 1) (r 0) (r 2) (f extH) →
    Dtime (Dtime (f (y 0))) = triangleRelativeNewtonForce (f (y 0)) (f (y 1)) (r 0) (r 1) (r 2) (f extY) →
    Dtime (Dtime (f (y 1))) = triangleRelativeNewtonForce (f (y 1)) (f (y 0)) (r 1) (r 0) (r 2) (f extOtherY) →
    3 * n 0 + 2 * (n 0 - min (n 1) (n 2)) < 2 * m ∧
      (d (IsLocalRing.residue A (x 1)) ≠ 0 →
        3 * n 0 + 3 * (n 0 - min (n 1) (n 2)) < 2 * m) := by
  intro r hForX hForH hForY hForOtherY
  obtain ⟨t, _, ht, he, P, B, hP, hB⟩ :=
    finite_true_triangle_orders f.toRingHom hf hz x y n u hn hX₀ hX₁ hX₂ hY hSquare hPotential
  let s := n 0
  have hPot : (r 0)⁻¹ + (r 1)⁻¹ + (r 2)⁻¹ ∈ f.toRingHom.range := by
    simpa only [Fin.sum_univ_three, r] using hPotential
  have hPot' : (r 0)⁻¹ + (r 2)⁻¹ + (r 1)⁻¹ ∈ f.toRingHom.range := by
    rw [add_right_comm]
    exact hPot
  have hRes : IsLocalRing.residue A (x 2) = IsLocalRing.residue A (x 1) := by
    have he := congrArg (IsLocalRing.residue A) hX
    exact (sub_eq_zero.mp (by simpa only [map_sub, hX₀] using he.symm)).symm
  have hDiff (v : Fin 3 → A) (hv : v 0 = v 1 - v 2) : v 1 - v 0 = v 2 := by rw [hv]; ring
  have hReverse (v : Fin 3 → A) (hv : v 0 = v 1 - v 2) : v 2 - -v 0 = v 1 := by rw [hv]; ring
  rcases he with ⟨h₁, h₂, hOpp⟩ | ⟨h₂, h₁, hOpp⟩
  · let H := hX₁.unit
    have hH : (H : A) = x 1 := hX₁.unit_spec
    have hSquare' : (H : A) * y 1 = (z ^ s * (u 1 : A)) ^ 2 := by
      simpa only [hH, h₁] using hSquare 1
    have hSmall : ((H : A) - x 0) * (y 1 - y 0) = (z ^ t * (u 2 : A)) ^ 2 := by
      rw [hH, hDiff x hX, hDiff y hY, ← h₂]
      exact hSquare 2
    have he := finite_true_triangle_oriented_horizontal_order f hf Dtime D d hd hz hDz m s t (show 0 < t by rw [← h₂]; exact hn _) ht hD
      (u 0) (u 1) (u 2) H P B (x 0) (y 0) (y 1) extX extH extY extOtherY hP hB (hSquare 0) hSquare' hSmall hOpp
      (by simpa only [r, h₁, h₂] using hPot)
      (by simpa only [r, map_mul, map_pow, hH, h₁, h₂] using hForX)
      (by simpa only [r, map_mul, map_pow, hH, h₁, h₂] using hForH)
      (by simpa only [r, map_mul, map_pow, h₁, h₂] using hForY)
      (by simpa only [r, map_mul, map_pow, h₁, h₂] using hForOtherY)
    simpa only [h₁, h₂, min_eq_right ht.le, s, hH] using he
  · let H := hX₂.unit
    have hH : (H : A) = x 2 := hX₂.unit_spec
    have hSquare' : (H : A) * y 2 = (z ^ s * (u 2 : A)) ^ 2 := by
      simpa only [hH, h₂] using hSquare 2
    have hSmall : ((H : A) - -x 0) * (y 2 - -y 0) = (z ^ t * (u 1 : A)) ^ 2 := by
      rw [hH, hReverse x hX, hReverse y hY, ← h₁]
      exact hSquare 1
    have hX₂' : f (x 2) = f (x 1) - f (x 0) := by
      rw [← map_sub]
      congr 1
      rw [hX]
      ring
    have hY₂' : f (y 2) = f (y 1) - f (y 0) := by
      rw [← map_sub]
      congr 1
      rw [hY]
      ring
    have hForX' : Dtime (Dtime (f (-x 0))) =
        triangleRelativeNewtonForce (f (-x 0)) (f (x 2)) (r 0) (r 2) (r 1) (f (-extX)) := by
      rw [map_neg, map_neg, map_neg, hForX, hX₂']
      simpa only [map_neg] using triangle_relative_force_reverse (f (x 0)) (f (x 1)) (r 0) (r 1) (r 2) (f extX)
    have hForH' : Dtime (Dtime (f (x 2))) =
        triangleRelativeNewtonForce (f (x 2)) (f (-x 0)) (r 2) (r 0) (r 1) (f (extH - extX)) := by
      simp only [hX₂', map_sub, hForH, hForX, map_neg]
      exact triangle_relative_force_change_origin (f (x 0)) (f (x 1)) (r 0) (r 1) (r 2) (f extX) (f extH)
    have hForY' : Dtime (Dtime (f (-y 0))) =
        triangleRelativeNewtonForce (f (-y 0)) (f (y 2)) (r 0) (r 2) (r 1) (f (-extY)) := by
      rw [map_neg, map_neg, map_neg, hForY, hY₂']
      simpa only [map_neg] using triangle_relative_force_reverse (f (y 0)) (f (y 1)) (r 0) (r 1) (r 2) (f extY)
    have hForOtherY' : Dtime (Dtime (f (y 2))) =
        triangleRelativeNewtonForce (f (y 2)) (f (-y 0)) (r 2) (r 0) (r 1) (f (extOtherY - extY)) := by
      simp only [hY₂', map_sub, hForOtherY, hForY, map_neg]
      exact triangle_relative_force_change_origin (f (y 0)) (f (y 1)) (r 0) (r 1) (r 2) (f extY) (f extOtherY)
    have he := finite_true_triangle_oriented_horizontal_order f hf Dtime D d hd hz hDz m s t (show 0 < t by rw [← h₁]; exact hn _) ht hD
      (u 0) (u 2) (u 1) H (-P) (-B) (-x 0) (-y 0) (y 2) (-extX) (extH - extX) (-extY) (extOtherY - extY)
      (by rw [hP, Units.val_neg, mul_neg]) (by rw [hB, Units.val_neg, mul_neg])
      (by simpa only [neg_mul_neg] using hSquare 0) hSquare' hSmall hOpp
      (by simpa only [r, h₁, h₂] using hPot')
      (by simpa only [r, map_mul, map_pow, hH, h₁, h₂] using hForX')
      (by simpa only [r, map_mul, map_pow, hH, h₁, h₂] using hForH')
      (by simpa only [r, map_mul, map_pow, h₁, h₂] using hForY')
      (by simpa only [r, map_mul, map_pow, h₁, h₂] using hForOtherY')
    have hHres : IsLocalRing.residue A (H : A) = IsLocalRing.residue A (x 1) :=
      (congrArg (IsLocalRing.residue A) hH).trans hRes
    simpa only [h₁, h₂, min_eq_left ht.le, s, hHres] using he

/-- The exact relative Newton equations exclude the lower and critical
horizontal orders for either choice of the larger nontrue length. -/
theorem finite_true_triangle_relative_order_gap {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (x y : Fin 3 → A) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (hn : ∀ a, 0 < n a)
    (hX₀ : IsLocalRing.residue A (x 0) = 0) (hX₁ : IsUnit (x 1)) (hX₂ : IsUnit (x 2))
    (hX : x 0 = x 1 - x 2) (hY : y 0 = y 1 - y 2)
    (hSquare : ∀ a, x a * y a = (z ^ n a * (u a : A)) ^ 2)
    (hPotential : (∑ a, (f (z ^ n a * (u a : A)))⁻¹) ∈ f.toRingHom.range)
    (extX extH extY extOtherY : A) :
    let r (a : Fin 3) := f (z ^ n a * (u a : A))
    Dtime (Dtime (f (x 0))) = triangleRelativeNewtonForce (f (x 0)) (f (x 1)) (r 0) (r 1) (r 2) (f extX) →
    Dtime (Dtime (f (x 1))) = triangleRelativeNewtonForce (f (x 1)) (f (x 0)) (r 1) (r 0) (r 2) (f extH) →
    Dtime (Dtime (f (y 0))) = triangleRelativeNewtonForce (f (y 0)) (f (y 1)) (r 0) (r 1) (r 2) (f extY) →
    Dtime (Dtime (f (y 1))) = triangleRelativeNewtonForce (f (y 1)) (f (y 0)) (r 1) (r 0) (r 2) (f extOtherY) →
    3 * n 0 + 2 * (n 0 - min (n 1) (n 2)) < 2 * m := by
  intro r hForX hForH hForY hForOtherY
  exact (finite_true_triangle_relative_order_bounds f hf Dtime D d hd hz hDz m hD
    x y n u hn hX₀ hX₁ hX₂ hX hY hSquare hPotential extX extH extY extOtherY
    hForX hForH hForY hForOtherY).1

end SaariVerification
