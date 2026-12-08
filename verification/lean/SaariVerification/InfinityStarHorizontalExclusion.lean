import SaariVerification.InfinityStarHorizontal
import SaariVerification.InfinityStarHorizontalKinetic
import SaariVerification.InfinityStarResidue
import SaariVerification.InfinityStarCenteredForce

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 4800000 in
/-- The horizontal star equations contradict a varying centered
circular ratio on an affine residue function field of dimension one. -/
theorem infinity_star_horizontal_false {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n s : ℕ) (hs : 0 < s) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y exteriorX exteriorY : Fin 3 → A)
    (hX : (∑ i, x i) = 0) (hY : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hU : (∑ i, (f z ^ s * f (u i : A))⁻¹) ∈ f.toRingHom.range)
    (p q : Aˣ) (I : k) (J E : A)
    (hI : 12 * ((p : A) * (q : A)) + z ^ (2 * s) * (∑ i, x i * y i) = algebraMap k A I)
    (hJ : 12 * ((p : A) * D (q : A) - D (p : A) * (q : A)) +
      z ^ (2 * s) * (∑ i, (x i * D (y i) - D (x i) * y i)) = z ^ m * J)
    (hE : 12 * (D (p : A) * D (q : A)) +
      z ^ (2 * s) * (∑ i, D (x i) * D (y i)) = z ^ (2 * m) * E)
    (pivot : Fin 3) (hVar : ∃ i, d (IsLocalRing.residue A (x i) / IsLocalRing.residue A (x pivot)) ≠ 0)
    (hCurve : let ρ := IsLocalRing.residue A
      let β (i : Fin 3) := ρ (u i : A)
      let X := ρ ∘ x
      let Y := ρ ∘ y
      3 * s ≤ 2 * m → d (ρ (p : A)) = 0 → (∑ i, (β i)⁻¹) = 0 →
      (((∀ i, d (d (X i)) = 0) ∧ (∀ i, d (d (Y i)) = 0)) ∨
        (2 * m = 3 * s ∧ (∑ i, d (X i) * d (Y i)) = 0 ∧
          (∀ i, d (d (X i)) = triangleNewtonForce β X i) ∧
          (∀ i, d (d (Y i)) = triangleNewtonForce β Y i))) →
      Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1) :
    let Z := f z
    let acc (v : F) := Dtime (Dtime v)
    (∀ i, acc (Z ^ (-(2 * (n : ℤ))) * f (x i)) =
      Z ^ (-(2 * (n : ℤ))) * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ n * f (exteriorX i)) →
    (∀ i, acc (Z ^ (2 * n) * (Z ^ (2 * s) * f (y i))) =
      Z ^ (2 * n) * ((Z ^ s)⁻¹ * f (triangleLiftedForce u y i)) + Z ^ (3 * n) * f (exteriorY i)) → False := by
  intro Z acc hForceX hForceY
  let ρ := IsLocalRing.residue A
  let β (i : Fin 3) := ρ (u i : A)
  let X := ρ ∘ x
  let Y := ρ ∘ y
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hSigned (i : Fin 3) : β i ^ 2 = triangleEdgeProduct X Y i := by
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSq i)
  have hx : (∑ i, X i) = 0 := by simpa only [X, Function.comp_apply, map_sum, map_zero] using congrArg ρ hX
  have hy : (∑ i, Y i) = 0 := by simpa only [Y, Function.comp_apply, map_sum, map_zero] using congrArg ρ hY
  obtain ⟨hOrder, hPot, hFX, hFY⟩ := infinity_star_horizontal_residue_dynamics f hf Dtime D d hd hz hzR hDz
    m n s hs.ne' hD u x y exteriorX exteriorY hSq hU hForceX hForceY
  have hCenter : d (ρ (p : A)) = 0 := by
    obtain ⟨⟨v, hv⟩, _⟩ := horizontal_triangle_center_velocity_dvd_of_le D hDz s m 1
      (by omega) (by omega) p q I _ _ J hI hJ
    rw [hd, hv, pow_one, map_mul, show ρ z = 0 from hzR, zero_mul]
  have hDynamics : ((∀ i, d (d (X i)) = 0) ∧ (∀ i, d (d (Y i)) = 0)) ∨
      (2 * m = 3 * s ∧ (∑ i, d (X i) * d (Y i)) = 0 ∧
        (∀ i, d (d (X i)) = triangleNewtonForce β X i) ∧
        (∀ i, d (d (Y i)) = triangleNewtonForce β Y i)) := by
    by_cases hCritical : 2 * m = 3 * s
    · have hK : (∑ i, d (X i) * d (Y i)) = 0 := infinity_star_horizontal_kinetic_residue_zero
        D d hd ((map_ne_zero_iff f hf).mp hz) hzR hDz m s hs hCritical p q x y I J E hI hJ hE
      exact Or.inr ⟨hCritical, hK, fun i => by simpa only [Nat.sub_eq_zero_of_le hCritical.le, pow_zero, one_mul] using hFX i,
        fun i => by simpa only [Nat.sub_eq_zero_of_le hCritical.le, pow_zero, one_mul] using hFY i⟩
    · have hd₀ : 2 * m - 3 * s ≠ 0 := by omega
      exact Or.inl ⟨fun i => by simpa only [hzR, zero_pow hd₀, zero_mul] using hFX i,
        fun i => by simpa only [hzR, zero_pow hd₀, zero_mul] using hFY i⟩
  exact infinity_star_triangle_residue_false_over_constants (B := B) d (hCurve hOrder hCenter hPot hDynamics)
    β X Y hβ hSigned hx hy hPot pivot hVar (hDynamics.imp id And.right)

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 6000000 in
/-- The horizontal inertial four-body equations exclude a star with
varying centered ratios once its residue field is a curve over the
differential constants. -/
theorem infinity_star_horizontal_newton_false {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n s : ℕ) (hs : 0 < s) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u e : Fin 3 → Aˣ) (x y : Fin 3 → A) (p q : Aˣ)
    (hX : (∑ i, x i) = 0) (hY : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (I J E U : k)
    (pivot : Fin 3) (hVar : ∃ i, d (IsLocalRing.residue A (x i) / IsLocalRing.residue A (x pivot)) ≠ 0)
    (hCurve : let ρ := IsLocalRing.residue A
      let β (i : Fin 3) := ρ (u i : A)
      let X := ρ ∘ x
      let Y := ρ ∘ y
      3 * s ≤ 2 * m → d (ρ (p : A)) = 0 → (∑ i, (β i)⁻¹) = 0 →
      (((∀ i, d (d (X i)) = 0) ∧ (∀ i, d (d (Y i)) = 0)) ∨
        (2 * m = 3 * s ∧ (∑ i, d (X i) * d (Y i)) = 0 ∧
          (∀ i, d (d (X i)) = triangleNewtonForce β X i) ∧
          (∀ i, d (d (Y i)) = triangleNewtonForce β Y i))) →
      Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1) :
    let Z := f z
    let a : ℤ := -(2 * (n : ℤ))
    let b : ℤ := 2 * ((n : ℤ) + (s : ℤ))
    let X := Fin.cons (α := fun _ => F) (3 * f (p : A)) (fun i => Z ^ a * f (x i) - f (p : A))
    let Y := Fin.cons (α := fun _ => F) (3 * f (q : A)) (fun i => Z ^ b * f (y i) - f (q : A))
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 →
    W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, Dtime (Dtime (X i)) = ∑ j, (X j - X i) * W i j ^ 3) →
    (∀ i, Dtime (Dtime (Y i)) = ∑ j, (Y j - Y i) * W i j ^ 3) →
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * Dtime (Y i) - Dtime (X i) * Y i)) = algebraMap k F J →
    (∑ i, Dtime (X i) * Dtime (Y i)) = algebraMap k F E →
    (∑ i, l i) + (∑ i, Z ^ n * f (e i : A)) = algebraMap k F U → False := by
  intro Z a b X Y l hOuter h01 h12 h20 hForceX hForceY hI hJ hE hPotential
  obtain ⟨_, _, ex, ey, _, _, hFX, hFY⟩ := infinity_star_centered_force_equations f
    Dtime.toLinearMap Dtime.toLinearMap hz n s x y (p : A) (q : A) u e W hSym hOuter h01 h12 h20 hForceX hForceY
  obtain ⟨hMom, hAng, hKin⟩ := infinity_star_horizontal_centered_invariants f hf Dtime D hz hDz m n s hD
    x y (p : A) (q : A) hX hY I J E hI hJ hE
  have hU : (∑ i, l i) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, z ^ n * (e i : A), ?_⟩
    change f (algebraMap k A U - ∑ i, z ^ n * (e i : A)) = _
    simp only [map_sub, map_sum, map_mul, map_pow, f.commutes]
    exact (eq_sub_of_add_eq hPotential).symm
  refine infinity_star_horizontal_false (B := B) f hf Dtime D d hd hz hzR hDz m n s hs hD
    u x y ex ey hX hY hSq hU p q I (algebraMap k A J) (algebraMap k A E) hMom hAng hKin pivot hVar hCurve ?_ ?_
  · simpa only [zpow_natCast] using hFX
  · have hb : Z ^ b = Z ^ (2 * n) * Z ^ (2 * s) := by
      rw [← pow_add, ← zpow_natCast, show b = ((2 * n + 2 * s : ℕ) : ℤ) by dsimp only [b]; push_cast; ring]
    have hScale : Z ^ (2 * s) * (Z ^ (3 * s))⁻¹ = (Z ^ s)⁻¹ := by
      rw [show 3 * s = 2 * s + s by omega, pow_add, mul_inv_rev, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
    intro i
    have he : Z ^ b * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u y i)) =
        Z ^ (2 * n) * ((Z ^ s)⁻¹ * f (triangleLiftedForce u y i)) := by
      calc
        _ = Z ^ (2 * n) * ((Z ^ (2 * s) * (Z ^ (3 * s))⁻¹) * f (triangleLiftedForce u y i)) := by
          rw [hb]
          ring
        _ = _ := by rw [hScale]
    change Dtime (Dtime (Z ^ (2 * n) * (Z ^ (2 * s) * f (y i)))) = _
    rw [← mul_assoc (Z ^ (2 * n)), ← hb, ← he, ← zpow_natCast Z (3 * n)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hFY i

end SaariVerification
