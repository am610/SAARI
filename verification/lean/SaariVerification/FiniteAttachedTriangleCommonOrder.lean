import SaariVerification.FiniteAttachedTriangleDynamics
import SaariVerification.FiniteAlternatingPathForces
import SaariVerification.FiniteTrueTriangleOrders

/-!
At common signed-length order, a divided small triangle component
gives the critical time bound. The residue equations distinguish the
critical order from the strictly delayed affine system.
-/

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3400000 in
private theorem attached_triangle_common_scaled_accelerations {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0)
    (s : ℕ) (u : Fin 4 → Aˣ) (x ext : Fin 3 → A)
    (hForce : ∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (z ^ s * (u j : A)))⁻¹ ^ 3) i + f (ext i)) :
    let w (i : Fin 4) := (↑(u i)⁻¹ : A) ^ 3
    ∀ i, f (attachedTriangleRelativeForce x w i + z ^ (3 * s) * ext i) =
      f z ^ (3 * s) * Dtime (Dtime (f (x i))) := by
  intro w i
  let v (i : Fin 4) := (f (z ^ s * (u i : A)))⁻¹ ^ 3
  have hWeight (i : Fin 4) : f (w i) = f z ^ (3 * s) * v i := by
    change f ((↑(u i)⁻¹ : A) ^ 3) = f z ^ (3 * s) * (f (z ^ s * (u i : A)))⁻¹ ^ 3
    rw [map_pow, map_units_inv, map_mul, map_pow, mul_inv_rev, mul_pow,
      Nat.mul_comm 3 s, pow_mul]
    calc
      _ = ((f z ^ s) ^ 3 * ((f z ^ s)⁻¹ ^ 3)) * (f (u i : A))⁻¹ ^ 3 := by
        rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hz), one_pow, one_mul]
      _ = _ := by ring
  rw [hForce i]
  fin_cases i
  · change f (-2 * x 0 * w 0 - x 1 * w 1 + (x 1 - x 0) * w 2 - x 2 * w 3 +
      z ^ (3 * s) * ext 0) =
      f z ^ (3 * s) * (-2 * f (x 0) * v 0 - f (x 1) * v 1 + (f (x 1) - f (x 0)) * v 2 -
        f (x 2) * v 3 + f (ext 0))
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hWeight]
    ring
  · change f (-x 0 * w 0 - 2 * x 1 * w 1 + (x 0 - x 1) * w 2 - x 2 * w 3 +
      z ^ (3 * s) * ext 1) =
      f z ^ (3 * s) * (-f (x 0) * v 0 - 2 * f (x 1) * v 1 + (f (x 0) - f (x 1)) * v 2 -
        f (x 2) * v 3 + f (ext 1))
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hWeight]
    ring
  · change f (-x 0 * w 0 - x 1 * w 1 - 2 * x 2 * w 3 + z ^ (3 * s) * ext 2) =
      f z ^ (3 * s) * (-f (x 0) * v 0 - f (x 1) * v 1 - 2 * f (x 2) * v 3 + f (ext 2))
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hWeight]
    ring

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 9500000 in
/-- The common-order attached triangle has affine undivided residues.
At its critical time order the divided accelerations are the three
forces of the critical attached-triangle system. -/
theorem finite_attached_triangle_common_order_residues {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (a b c : A)
    (ha : y 0 = z ^ (2 * s) * a) (hb : y 1 = z ^ (2 * s) * b) (hc : x 2 = z ^ (2 * s) * c) :
    let r (i : Fin 4) := z ^ s * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    let p := ρ (x 0)
    let q := ρ (x 1)
    let w := ρ (y 2)
    let β (i : Fin 4) := ρ (u i : A)
    w ≠ 0 →
    5 * s ≤ 2 * m ∧
    (d (d p) = 0 ∧ d (d q) = 0 ∧ d (d w) = 0) ∧
    (∑ i, (β i)⁻¹) = 0 ∧
    (if 2 * m = 5 * s then
      d (d (ρ a)) = -w * (β 3)⁻¹ ^ 3 ∧
      d (d (ρ b)) = -w * (β 3)⁻¹ ^ 3 ∧
      d (d (ρ c)) = -p * (β 0)⁻¹ ^ 3 - q * (β 1)⁻¹ ^ 3
    else d (d (ρ a)) = 0 ∧ d (d (ρ b)) = 0 ∧ d (d (ρ c)) = 0) := by
  intro r hPot hForceX hForceY ρ p q w β hw
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hBeta (j : Fin 4) : β j ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u j).isUnit
  have hZero (n : ℕ) (hn : n ≠ 0) (c : A) : ρ (z ^ n * c) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hn, zero_mul]
  have hy₀ : ρ (y 0) = 0 := by rw [ha, hZero _ (by omega)]
  have hy₁ : ρ (y 1) = 0 := by rw [hb, hZero _ (by omega)]
  have hx₂ : ρ (x 2) = 0 := by rw [hc, hZero _ (by omega)]
  let v (i : Fin 4) := (↑(u i)⁻¹ : A) ^ 3
  let force (x ext : Fin 3 → A) (i : Fin 3) :=
    attachedTriangleRelativeForce x v i + z ^ (3 * s) * ext i
  have hX := attached_triangle_common_scaled_accelerations f Dtime hzF s u x extX hForceX
  have hY := attached_triangle_common_scaled_accelerations f Dtime hzF s u y extY hForceY
  have hV (i : Fin 4) : ρ (v i) = (β i)⁻¹ ^ 3 := by simp only [v, β, map_pow, map_units_inv]
  have hResA : ρ (force y extY 0) = -w * (β 3)⁻¹ ^ 3 := by
    change ρ (-2 * y 0 * v 0 - y 1 * v 1 + (y 1 - y 0) * v 2 - y 2 * v 3 +
      z ^ (3 * s) * extY 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, hy₀, hy₁, hZero _ (by omega : 3 * s ≠ 0),
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_zero, hV, neg_mul, w]
  have hResB : ρ (force y extY 1) = -w * (β 3)⁻¹ ^ 3 := by
    change ρ (-y 0 * v 0 - 2 * y 1 * v 1 + (y 0 - y 1) * v 2 - y 2 * v 3 +
      z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, hy₀, hy₁, hZero _ (by omega : 3 * s ≠ 0),
      neg_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, hV, neg_mul, w]
  have hResC : ρ (force x extX 2) = -p * (β 0)⁻¹ ^ 3 - q * (β 1)⁻¹ ^ 3 := by
    change ρ (-x 0 * v 0 - x 1 * v 1 - 2 * x 2 * v 3 + z ^ (3 * s) * extX 2) = _
    simp only [map_add, map_sub, map_mul, map_neg, hx₂, hZero _ (by omega : 3 * s ≠ 0),
      mul_zero, zero_mul, sub_zero, add_zero, hV, neg_mul, p, q]
  have hScaleSmall (coordinate small coeff : A) (he : coordinate = z ^ (2 * s) * small)
      (hAcc : f coeff = f z ^ (3 * s) * Dtime (Dtime (f coordinate))) :
      f coeff = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f small)) := by
    rwa [he, map_mul, map_pow] at hAcc
  have hA := hScaleSmall (y 0) a (force y extY 0) ha (hY 0)
  have hB := hScaleSmall (y 1) b (force y extY 1) hb (hY 1)
  have hC := hScaleSmall (x 2) c (force x extX 2) hc (hX 2)
  have hLe := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz m hD
    a (force y extY 0) (2 * s) (3 * s) hA
    (hResA.trans_ne (mul_ne_zero (neg_ne_zero.mpr hw) (pow_ne_zero 3 (inv_ne_zero (hBeta 3)))))
  have hLarge (coord coeff : A)
      (he : f coeff = f z ^ (3 * s) * Dtime (Dtime (f coord))) : d (d (ρ coord)) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      coord coeff 0 (3 * s) (by omega) (by simpa only [pow_zero, one_mul] using he)
  have hLeadingPotential : (∑ i, (β i)⁻¹) = 0 := by
    have he := residue_reciprocal_sum_at_max_order f.toRingHom hf hz.ne_zero hzR
      (fun _ : Fin 4 => s) u s hs (fun _ => le_rfl) hPot
    simpa only [if_pos rfl, β] using he
  refine ⟨by omega, ⟨hLarge _ _ (hX 0), hLarge _ _ (hX 1), hLarge _ _ (hY 2)⟩,
    hLeadingPotential, ?_⟩
  by_cases he : 2 * m = 5 * s
  · rw [if_pos he]
    have hCritical (coord coeff : A)
        (hAcc : f coeff = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f coord))) :
        d (d (ρ coord)) = ρ coeff := by
      have h := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
        coord coeff (2 * s) (3 * s) 0 (by omega) hAcc
      rw [hd, hd, h, pow_zero, one_mul]
    exact ⟨(hCritical _ _ hA).trans hResA, (hCritical _ _ hB).trans hResB, (hCritical _ _ hC).trans hResC⟩
  · rw [if_neg he]
    have hAffine (coord coeff : A)
        (hAcc : f coeff = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f coord))) :
        d (d (ρ coord)) = 0 :=
      horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
        coord coeff (2 * s) (3 * s) (by omega) hAcc
    exact ⟨hAffine _ _ hA, hAffine _ _ hB, hAffine _ _ hC⟩

end SaariVerification
