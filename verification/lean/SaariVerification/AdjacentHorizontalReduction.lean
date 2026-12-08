import SaariVerification.AdjacentHigherResidueExclusion
import SaariVerification.HorizontalTimeExtension

/-!
Changing to a horizontal uniformizer preserves the force equations,
the signed-length relations, and variation of a coefficient residue.
-/
namespace SaariVerification

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 7500000 in
/-- A finite tangent adjacent collision with a varying signed length
    satisfies the higher order bound and forces zero inertia. -/
theorem adjacent_tangent_inertial_bounds {k A F : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz₀ : z ≠ 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a : A) (hDz : D z = z * a) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ b, (f (x b) - f (x a)) * w a b ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ b, (f (y b) - f (y a)) * w a b ^ 3)
    (u v : Aˣ) (r : Fin 6 → A)
    (h01 : w 0 1 = (f (r 0))⁻¹) (h02 : w 0 2 = (f (r 1))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4)) → w a b ∈ f.toRingHom.range)
    (hR₀ : r 0 = z ^ n * (u : A)) (hR₁ : r 1 = z ^ n * (v : A))
    (hSq : ∀ e, r e ^ 2 =
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2))
    (I U : k) (hI : (∑ e, (r e) ^ 2) = 4 * algebraMap k A I) (c : A)
    (hc : f c = (f (r 0))⁻¹ + (f (r 1))⁻¹) :
    let ρ := IsLocalRing.residue A
    let ext (e : Fin 4) := (![3, 2, 4, 5] : Fin 4 → Fin 6) e
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 → ρ (v : A) = -ρ (u : A) →
    (∀ e, IsUnit (r (ext e))) →
    f c + (∑ e, (f (r (ext e)))⁻¹) = algebraMap k F U →
    (∃ e, ρ (D (r e)) ≠ 0) → 6 * n ≤ 2 * m ∧ I = 0 := by
  intro ρ ext hh hl hOpp hUnits hU hVar
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := RatFunc F
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : F →ₐ[k] L := IsScalarTower.toAlgHom k F L
  let j : A →+* B := (algebraMap (Polynomial A) B).comp Polynomial.C
  let σ := IsLocalRing.residue B
  obtain ⟨g, Δ, E, s, hg, hLift, hScale, hE, hCompat, hSpanB, hZ⟩ :=
    exists_horizontal_time_extension f hf D Dtime ((map_ne_zero_iff f hf).mpr hz₀)
      m hD hSpan a hDz
  let Z := j z * (s : B)
  have hJ (a : A) : g (j a) = b (f a) := hLift a
  have hE' (x : F) : E (b x) = b (Dtime x) := hE x
  have hZ₀ : Z ≠ 0 := by
    apply mul_ne_zero _ s.ne_zero
    intro he
    have h := hJ z
    rw [he, map_zero] at h
    exact hz₀ ((map_eq_zero_iff (b.comp f) (b.injective.comp hf)).mp h.symm)
  have hStable {a : B} (ha : a ∈ IsLocalRing.maximalIdeal B) :
      Δ a ∈ IsLocalRing.maximalIdeal B := by
    rw [hSpanB, Ideal.mem_span_singleton] at ha ⊢
    obtain ⟨t, rfl⟩ := ha
    rw [Δ.leibniz, smul_eq_mul, smul_eq_mul, hZ, mul_zero, add_zero]
    exact dvd_mul_right _ _
  obtain ⟨d, hd⟩ := exists_residue_derivation Δ hStable
  let x' (a : Fin 4) := j (x a)
  let y' (a : Fin 4) := j (y a)
  let r' (e : Fin 6) := j (r e)
  let w' (a t : Fin 4) := b (w a t)
  let twist (s₀ : Aˣ) : Bˣ := Units.map j.toMonoidHom s₀ * (s ^ n)⁻¹
  have hTwist (s₀ : Aˣ) : Z ^ n * (twist s₀ : B) = j (z ^ n * (s₀ : A)) := by
    have hCancel : (s : B) ^ n * (↑((s ^ n)⁻¹) : B) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [Z, twist, mul_pow, Units.val_mul, Units.coe_map, map_mul, map_pow]
    rw [mul_assoc, mul_left_comm ((s : B) ^ n), hCancel, mul_one]
    rfl
  have h₀ : r' 0 = Z ^ n * (twist u : B) := by
    rw [hTwist]
    exact congrArg j hR₀
  have h₁ : r' 1 = Z ^ n * (twist v : B) := by
    rw [hTwist]
    exact congrArg j hR₁
  have hForce (p : Fin 4 → A)
      (hp : ∀ a, Dtime (Dtime (f (p a))) = ∑ t, (f (p t) - f (p a)) * w a t ^ 3) (a : Fin 4) :
      E (E (g (j (p a)))) = ∑ t, (g (j (p t)) - g (j (p a))) * w' a t ^ 3 := by
    simp only [hJ, hE', w']
    simpa only [map_sum, map_sub, map_mul, map_pow] using congrArg b (hp a)
  have hRec₀ : w' 0 1 = (g Z ^ n * g (twist u : B))⁻¹ := by
    rw [← map_pow, ← map_mul, ← h₀]
    simpa only [w', r', hJ, map_inv₀] using congrArg b h01
  have hRec₁ : w' 0 2 = (g Z ^ n * g (twist v : B))⁻¹ := by
    rw [← map_pow, ← map_mul, ← h₁]
    simpa only [w', r', hJ, map_inv₀] using congrArg b h02
  have hExterior (a t : Fin 4) (h : (a, t) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4))) : w' a t ∈ g.toRingHom.range := by
    obtain ⟨t', ht⟩ := hR a t h
    exact ⟨j t', (hJ t').trans (congrArg b ht)⟩
  have hs : ∀ e, r' e ^ 2 =
      (x' (fourPairs e).1 - x' (fourPairs e).2) * (y' (fourPairs e).1 - y' (fourPairs e).2) := by
    intro e
    simpa only [r', x', y', map_sub, map_pow, map_mul] using congrArg j (hSq e)
  have hc' : g (j c) =
      (g (Z ^ n * (twist u : B)))⁻¹ + (g (Z ^ n * (twist v : B)))⁻¹ := by
    rw [← h₀, ← h₁]
    simpa only [r', hJ, map_add, map_inv₀] using congrArg b hc
  have hLiftNZ (a : A) (ha : ρ a ≠ 0) : σ (j a) ≠ 0 :=
    fun h => ha ((local_polynomial_residue_C_eq_zero a).mp h)
  have hh' : σ (x' 1 - x' 0) ≠ 0 := by
    rw [show x' 1 - x' 0 = j (x 1 - x 0) from (map_sub j _ _).symm]
    exact hLiftNZ _ hh
  have hl' : σ (y' 2 - y' 0) ≠ 0 := by
    rw [show y' 2 - y' 0 = j (y 2 - y 0) from (map_sub j _ _).symm]
    exact hLiftNZ _ hl
  have hOpp' : σ (twist v : B) = -σ (twist u : B) := by
    have hSum : σ (j ((v : A) + (u : A))) = 0 :=
      (local_polynomial_residue_C_eq_zero _).mpr (by rw [map_add, hOpp, neg_add_cancel])
    apply eq_neg_of_add_eq_zero_left
    change σ (j (v : A) * (↑((s ^ n)⁻¹) : B)) +
      σ (j (u : A) * (↑((s ^ n)⁻¹) : B)) = 0
    rw [← map_add, ← add_mul, ← map_add j, map_mul, hSum, zero_mul]
  have hUnitB (e : Fin 4) : IsUnit (r' (ext e)) := (hUnits e).map j
  let invExt (e : Fin 4) : B := ↑((hUnitB e).unit⁻¹)
  have hInv (e : Fin 4) : r' (ext e) * invExt e = 1 := by
    rw [← (hUnitB e).unit_spec]
    exact Units.mul_inv (hUnitB e).unit
  have hInvMap (e : Fin 4) : g (invExt e) = (g (r' (ext e)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [map_mul, map_one, mul_comm] using congrArg g (hInv e)
  have hInvRes (e : Fin 4) : σ (invExt e) = (σ (r' (ext e)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [map_mul, map_one, mul_comm] using congrArg σ (hInv e)
  have hFull : j c + (∑ e, invExt e) = algebraMap k B U := by
    apply hg
    rw [g.commutes]
    simp only [map_add, map_sum, hJ, hInvMap, r']
    simpa only [map_add, map_inv₀, map_sum, AlgHom.commutes] using congrArg b hU
  let iB := algebraMap k (IsLocalRing.ResidueField B) I
  let uB := algebraMap k (IsLocalRing.ResidueField B) U
  have hInertia : (∑ e, (σ (r' e)) ^ 2) = 4 * iB := by
    simpa only [r', Function.comp_apply, map_sum, map_pow, map_mul, map_ofNat,
      IsScalarTower.algebraMap_apply k A B I, IsScalarTower.algebraMap_apply k B _ I] using
      congrArg (σ.comp j) hI
  have hSum : σ (j c) = uB - ∑ e, (σ (r' (ext e)))⁻¹ := by
    apply eq_sub_of_add_eq
    have hConst : σ (algebraMap k B U) = uB :=
      (IsScalarTower.algebraMap_apply k B (IsLocalRing.ResidueField B) U).symm
    simpa only [map_add, map_sum, hInvRes, hConst] using congrArg σ hFull
  obtain ⟨e, he⟩ := hVar
  have hVar' : d (σ (r' e)) ≠ 0 := by
    rw [hd]
    change σ (Δ (j (r e))) ≠ 0
    rw [hCompat, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr s.isUnit))
      (hLiftNZ _ he)
  obtain ⟨hOrder, ⟨q⟩⟩ := adjacent_horizontal_inertial_residue_data g hg E Δ d hd hZ₀ hZ hSpanB m n hn hScale
    x' y' w' (hForce x hX) (hForce y hY) (twist u) (twist v) r' hRec₀ hRec₁
    (congrArg b h10) (congrArg b h20) hExterior h₀ h₁ hs (j c) hc' iB uB
    (d.map_algebraMap I) (d.map_algebraMap U) hh' hl' hOpp' hInertia
    (fun e => (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hUnitB e)) hSum ⟨e, hVar'⟩
  refine ⟨hOrder, ?_⟩
  classical
  by_contra h₀
  letI : CharZero (IsLocalRing.ResidueField B) := Algebra.charZero_of_charZero k _
  exact adjacent_higher_residue_false q ((map_ne_zero_iff _ (algebraMap k (IsLocalRing.ResidueField B)).injective).mpr h₀)

/-- The order bound at a tangent adjacent collision in inertial coordinates. -/
theorem adjacent_tangent_inertial_order_ge {k A F : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz₀ : z ≠ 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a : A) (hDz : D z = z * a) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ b, (f (x b) - f (x a)) * w a b ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ b, (f (y b) - f (y a)) * w a b ^ 3)
    (u v : Aˣ) (r : Fin 6 → A)
    (h01 : w 0 1 = (f (r 0))⁻¹) (h02 : w 0 2 = (f (r 1))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4)) → w a b ∈ f.toRingHom.range)
    (hR₀ : r 0 = z ^ n * (u : A)) (hR₁ : r 1 = z ^ n * (v : A))
    (hSq : ∀ e, r e ^ 2 =
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2))
    (I U : k) (hI : (∑ e, (r e) ^ 2) = 4 * algebraMap k A I) (c : A)
    (hc : f c = (f (r 0))⁻¹ + (f (r 1))⁻¹) :
    let ρ := IsLocalRing.residue A
    let ext (e : Fin 4) := (![3, 2, 4, 5] : Fin 4 → Fin 6) e
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 → ρ (v : A) = -ρ (u : A) →
    (∀ e, IsUnit (r (ext e))) →
    f c + (∑ e, (f (r (ext e)))⁻¹) = algebraMap k F U →
    (∃ e, ρ (D (r e)) ≠ 0) → 6 * n ≤ 2 * m := by
  intro ρ ext hh hl hOpp hUnits hU hVar
  exact (adjacent_tangent_inertial_bounds f hf Dtime D hz₀ hSpan m n hn hD a hDz
    x y w hX hY u v r h01 h02 h10 h20 hR hR₀ hR₁ hSq I U hI c hc
    hh hl hOpp hUnits hU hVar).1

end

end SaariVerification
