import SaariVerification.FiniteTriangleHorizontalKinetic
import SaariVerification.FiniteTriangleCenteredInvariants

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3600000 in
/-- At the critical star order, the radial and angular equations make
the center velocities too small to contribute to the leading kinetic
term of the divided inner triangle. -/
theorem infinity_star_horizontal_kinetic_residue_zero {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m s : ℕ) (hs : 0 < s) (hCritical : 2 * m = 3 * s)
    (p q : Aˣ) (x y : Fin 3 → A) (I : k) (J E : A)
    (hI : 12 * ((p : A) * (q : A)) + z ^ (2 * s) * (∑ i, x i * y i) = algebraMap k A I)
    (hJ : 12 * ((p : A) * D (q : A) - D (p : A) * (q : A)) +
      z ^ (2 * s) * (∑ i, (x i * D (y i) - D (x i) * y i)) = z ^ m * J)
    (hE : 12 * (D (p : A) * D (q : A)) +
      z ^ (2 * s) * (∑ i, D (x i) * D (y i)) = z ^ (2 * m) * E) :
    (∑ i, d (IsLocalRing.residue A (x i)) * d (IsLocalRing.residue A (y i))) = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := horizontal_triangle_center_velocity_dvd D hDz s m
    (by omega) p q I _ _ J hI hJ
  rw [ha, hb] at hE
  have hCenter : 12 * ((z ^ m * a) * (z ^ m * b)) = z ^ (2 * m) * (12 * a * b) := by
    rw [two_mul, pow_add]
    ring
  rw [hCenter] at hE
  have hSplit : z ^ (2 * s) * (∑ i, D (x i) * D (y i)) =
      z ^ (2 * m) * (E - 12 * a * b) := by linear_combination hE
  rw [show 2 * m = 2 * s + (2 * m - 2 * s) by omega, pow_add, mul_assoc] at hSplit
  let ρ := IsLocalRing.residue A
  have hzρ : ρ z = 0 := hzR
  have hResidue := congrArg ρ (mul_left_cancel₀ (pow_ne_zero (2 * s) hz) hSplit)
  simpa only [hd, map_sum, map_mul, map_pow, hzρ, zero_pow (show 2 * m - 2 * s ≠ 0 by omega),
    zero_mul] using hResidue

set_option maxHeartbeats 3300000 in
/-- The centered pairing is invariant under opposite circular
reweightings. The inner weights enter only through their product. -/
theorem infinity_star_weighted_center_pairing {F : Type*} [CommRing F]
    (x y : Fin 3 → F) (p q a b : F) (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0) :
    (∑ i : Fin 4, Fin.cons (α := fun _ => F) (3 * p) (fun j => a * x j - p) i *
      Fin.cons (α := fun _ => F) (3 * q) (fun j => b * y j - q) i) =
      12 * (p * q) + a * b * (∑ i, x i * y i) := by
  have hX : (∑ i, a * x i) = 0 := by rw [← Finset.mul_sum, hx, mul_zero]
  have hY : (∑ i, b * y i) = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  rw [four_centered_pairing (fun i => a * x i) (fun i => b * y i) p q hX hY]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 5200000 in
/-- Lift the three inertial conservation laws in the horizontal star
chart. The opposite pole weights cancel in each centered pairing. -/
theorem infinity_star_horizontal_centered_invariants {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hDz : D z = 0) (m n s : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (x y : Fin 3 → A) (p q : A) (hX : (∑ i, x i) = 0) (hY : (∑ i, y i) = 0)
    (I J E : k) :
    let Z := f z
    let a : ℤ := -(2 * (n : ℤ))
    let b : ℤ := 2 * ((n : ℤ) + (s : ℤ))
    let X := Fin.cons (α := fun _ => F) (3 * f p) (fun j => Z ^ a * f (x j) - f p)
    let Y := Fin.cons (α := fun _ => F) (3 * f q) (fun j => Z ^ b * f (y j) - f q)
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * Dtime (Y i) - Dtime (X i) * Y i)) = algebraMap k F J →
    (∑ i, Dtime (X i) * Dtime (Y i)) = algebraMap k F E →
    (12 * (p * q) + z ^ (2 * s) * (∑ i, x i * y i) = algebraMap k A I) ∧
    (12 * (p * D q - D p * q) + z ^ (2 * s) * (∑ i, (x i * D (y i) - D (x i) * y i)) =
      z ^ m * algebraMap k A J) ∧
    (12 * (D p * D q) + z ^ (2 * s) * (∑ i, D (x i) * D (y i)) =
      z ^ (2 * m) * algebraMap k A E) := by
  intro Z a b X Y hI hJ hE
  let col (r : ℤ) (v : Fin 3 → A) (c : A) :=
    Fin.cons (α := fun _ => F) (3 * f c) (fun j => Z ^ r * f (v j) - f c)
  let vel (P : Fin 4 → F) (i : Fin 4) := Z ^ m * Dtime (P i)
  have hZ : Dtime Z = 0 := by
    have h := hD z
    rw [hDz, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero m hz)
  have hTerm (r : ℤ) (v : A) : Z ^ m * Dtime (Z ^ r * f v) = Z ^ r * f (D v) := by
    have hPow : Dtime (Z ^ r) = 0 := by simp only [Dtime.leibniz_zpow, hZ, smul_zero, mul_zero]
    rw [Dtime.leibniz, hPow, smul_zero, add_zero, smul_eq_mul, hD]
    ring
  have hVel (r : ℤ) (v : Fin 3 → A) (c : A) : vel (col r v c) = col r (D ∘ v) (D c) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Z ^ m * Dtime (3 * f c) = 3 * f (D c)
      rw [Dtime.leibniz, show Dtime (3 : F) = 0 from Dtime.map_natCast 3,
        smul_zero, add_zero, smul_eq_mul, hD]
      ring
    · change Z ^ m * Dtime (Z ^ r * f (v j) - f c) = Z ^ r * f (D (v j)) - f (D c)
      rw [map_sub Dtime, mul_sub, hTerm, ← hD]
  have hWeight : Z ^ a * Z ^ b = Z ^ (2 * s) := by
    rw [← zpow_add₀ hz, show a + b = ((2 * s : ℕ) : ℤ) by dsimp only [a, b]; push_cast; omega, zpow_natCast]
  have hPair (v w : Fin 3 → A) (c e : A) (hv : (∑ i, v i) = 0) (hw : (∑ i, w i) = 0) :
      (∑ i, col a v c i * col b w e i) =
        f (12 * (c * e) + z ^ (2 * s) * (∑ i, v i * w i)) := by
    have hv' : (∑ i, (f ∘ v) i) = 0 := by
      simpa only [Function.comp_apply, map_sum, map_zero] using congrArg f hv
    have hw' : (∑ i, (f ∘ w) i) = 0 := by
      simpa only [Function.comp_apply, map_sum, map_zero] using congrArg f hw
    change (∑ i : Fin 4, _ * _) = _
    rw [show col a v c = Fin.cons (α := fun _ => F) (3 * f c)
      (fun i => Z ^ a * (f ∘ v) i - f c) from rfl,
      show col b w e = Fin.cons (α := fun _ => F) (3 * f e)
      (fun i => Z ^ b * (f ∘ w) i - f e) from rfl,
      infinity_star_weighted_center_pairing _ _ _ _ _ _ hv' hw', hWeight]
    simp only [map_add, map_sum, map_mul, map_pow, map_ofNat, Function.comp_apply, Z]
  have hDX : (∑ i, (D ∘ x) i) = 0 := by
    simpa only [Function.comp_apply, map_sum, map_zero] using congrArg D hX
  have hDY : (∑ i, (D ∘ y) i) = 0 := by
    simpa only [Function.comp_apply, map_sum, map_zero] using congrArg D hY
  have hXv : vel X = col a (D ∘ x) (D p) := hVel a x p
  have hYv : vel Y = col b (D ∘ y) (D q) := hVel b y q
  refine ⟨hf ?_, hf ?_, hf ?_⟩
  · rw [← hPair x y p q hX hY, f.commutes]
    exact hI
  · have hAng : (∑ i, X i * vel Y i) - (∑ i, vel X i * Y i) = Z ^ m * algebraMap k F J := by
      rw [← Finset.sum_sub_distrib, ← hJ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [vel]
      ring
    change (∑ i, col a x p i * vel Y i) - (∑ i, vel X i * col b y q i) = _ at hAng
    rw [hXv, hYv, hPair x (D ∘ y) p (D q) hX hDY, hPair (D ∘ x) y (D p) q hDX hY, ← map_sub] at hAng
    rw [map_mul, map_pow, f.commutes, ← hAng]
    apply congrArg f
    simp only [Function.comp_apply, Finset.sum_sub_distrib]
    ring
  · have hKin : (∑ i, vel X i * vel Y i) = Z ^ (2 * m) * algebraMap k F E := by
      rw [← hE, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [vel, two_mul, pow_add]
      ring
    rw [hXv, hYv, hPair (D ∘ x) (D ∘ y) (D p) (D q) hDX hDY] at hKin
    rw [map_mul, map_pow, f.commutes]
    exact hKin

end SaariVerification
