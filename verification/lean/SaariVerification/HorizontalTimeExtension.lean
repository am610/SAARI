import SaariVerification.TangentLocalRotation

/-!
A tangent regular time derivation can be put over a horizontal
uniformizer by adjoining a unit in a local polynomial extension.
-/
namespace SaariVerification

open Polynomial

noncomputable section

set_option maxHeartbeats 1700000 in
/-- The physical-time field derivation extends across a change to a
    horizontal uniformizer, with a known logarithmic derivative of the
    adjoining unit and exact compatibility on the original coefficient ring. -/
theorem exists_horizontal_time_extension_with_generator {k A F : Type*} [CommRing k]
    [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k A A)
    (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0) (m : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (hzSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (c : A) (hDz : D z = z * c) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := RatFunc F
    let j := (algebraMap A[X] B).comp Polynomial.C
    let b := algebraMap F L
    ∃ (g : B →ₐ[k] L) (δ : Derivation k B B) (E : Derivation k L L) (u : Bˣ),
      let Z := j z * (u : B)
      Function.Injective g ∧
      (∀ a : A, g (j a) = b (f a)) ∧
      (∀ x : B, g (δ x) = g Z ^ m * E (g x)) ∧
      (∀ x : F, E (b x) = b (Dtime x)) ∧
      (∀ a : A, δ (j a) = (u : B) ^ m * j (D a)) ∧
      IsLocalRing.maximalIdeal B = Ideal.span {Z} ∧ δ Z = 0 ∧
      (u : B) = algebraMap A[X] B X ∧
      δ (u : B) = -((u : B) ^ m * (j c * (u : B))) := by
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := RatFunc F
  let j := (algebraMap A[X] B).comp Polynomial.C
  let b := algebraMap F L
  let ω := -(Dtime (f z) / f z)
  have hPower (a : A) : f (D a) = f z ^ (m : ℤ) * Dtime (f a) := by
    simpa only [zpow_natCast] using hD a
  have hc : f (-c) = f z ^ (m : ℤ) * ω := by
    have h := hD z
    rw [hDz, map_mul] at h
    rw [map_neg, zpow_natCast]
    dsimp only [ω]
    rw [mul_neg, ← mul_div_assoc, ← h, mul_comm (f z), mul_div_cancel_right₀ _ hz]
  obtain ⟨g, δ, E, u, hg, hC, hScale, hE, hU, hGen⟩ :=
    exists_exact_tangent_rotation_with_generator f hf D Dtime hz (m : ℤ) hPower ω (-c) hc
  have hMap (a : A) : g (j a) = b (f a) := hC a
  let Z := j z * (u : B)
  have hScale' (x : B) : g (δ x) = (b (f z)) ^ m * E (g x) := by
    simpa only [zpow_natCast] using hScale x
  have hCoeff (a : A) : δ (j a) = j (D a) := by
    apply hg
    calc
      _ = b (f z) ^ m * E (g (j a)) := hScale' _
      _ = b (f z) ^ m * b (Dtime (f a)) := by rw [hMap, hE (f a)]
      _ = b (f (D a)) := by rw [hD, map_mul, map_pow]
      _ = _ := (hMap (D a)).symm
  have hU' : δ (u : B) = -(j c) * (u : B) := by
    apply hg
    rw [hScale', hU]
    change b (f z) ^ m * (b ω * g (u : B)) = g (-(j c) * (u : B))
    have hc' : f (-c) = f z ^ m * ω := by simpa only [zpow_natCast] using hc
    calc
      _ = b (f z ^ m * ω) * g (u : B) := by rw [map_mul, map_pow, mul_assoc]
      _ = g (j (-c)) * g (u : B) := by rw [← hc', hMap]
      _ = _ := by simp only [map_mul, map_neg]
  let Δ : Derivation k B B := (u : B) ^ m • δ
  refine ⟨g, Δ, E, u, hg, hMap, ?_, hE, ?_, ?_, ?_, hGen, ?_⟩
  · intro x
    change g ((u : B) ^ m * δ x) = g Z ^ m * E (g x)
    rw [map_mul, map_pow, hScale']
    simp only [Z, map_mul, map_pow, mul_pow, hMap]
    ring
  · intro a
    change (u : B) ^ m * δ (j a) = _
    rw [hCoeff]
  · change IsLocalRing.maximalIdeal B = Ideal.span {Z}
    dsimp only [Z]
    rw [Ideal.span_singleton_mul_right_unit u.isUnit]
    exact local_polynomial_maximalIdeal_eq_span hzSpan
  · change (u : B) ^ m * δ Z = 0
    have hZ : δ Z = 0 := by
      dsimp only [Z]
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hU', hCoeff z, hDz, map_mul]
      ring
    rw [hZ, mul_zero]
  · change (u : B) ^ m * δ (u : B) = _
    rw [hU']
    ring

set_option maxHeartbeats 1700000 in
/-- The physical-time field derivation extends across a change to a
    horizontal uniformizer, with regular scaled derivation and exact
    compatibility on the original coefficient ring. -/
theorem exists_horizontal_time_extension {k A F : Type*} [CommRing k]
    [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k A A)
    (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0) (m : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (hzSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (c : A) (hDz : D z = z * c) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := RatFunc F
    let j := (algebraMap A[X] B).comp Polynomial.C
    let b := algebraMap F L
    ∃ (g : B →ₐ[k] L) (δ : Derivation k B B) (E : Derivation k L L) (u : Bˣ),
      let Z := j z * (u : B)
      Function.Injective g ∧
      (∀ a : A, g (j a) = b (f a)) ∧
      (∀ x : B, g (δ x) = g Z ^ m * E (g x)) ∧
      (∀ x : F, E (b x) = b (Dtime x)) ∧
      (∀ a : A, δ (j a) = (u : B) ^ m * j (D a)) ∧
      IsLocalRing.maximalIdeal B = Ideal.span {Z} ∧ δ Z = 0 := by
  obtain ⟨g, δ, E, u, hg, hBase, hD', hE, hd, hMax, hZ, -, -⟩ :=
    exists_horizontal_time_extension_with_generator f hf D Dtime hz m hD hzSpan c hDz
  exact ⟨g, δ, E, u, hg, hBase, hD', hE, hd, hMax, hZ⟩

end

end SaariVerification
