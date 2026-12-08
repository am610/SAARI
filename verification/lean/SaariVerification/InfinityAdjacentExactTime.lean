import SaariVerification.InfinityAdjacentGaugeExclusion
import SaariVerification.InfinityAdjacentInertialForce

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem residue_of_tangent_uniformizer {k A : Type u}
    [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A) (z : A) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (hTangent : z ∣ D z) :
    ∃ d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a) := by
  apply exists_residue_derivation D
  intro a ha
  rw [hSpan, Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨b, rfl⟩ := ha
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (hTangent.mul_left _)

set_option synthInstance.maxHeartbeats 290000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 22000000 in
/-- The ordered tangent chart admits an exact local rotation and
horizontal time extension that retain the original Newton equations. -/
theorem infinity_adjacent_false_after_exact_time {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k F F) (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c b : A) (ω : F) (s n m j : ℕ) (hs : 0 < s) (hn : 0 < n)
    (hTime : 2 * m = 3 * s + (j + 2 * (s + n)))
    (hD : ∀ a, f (D₀ a) = f z ^ m * D (f a)) (hDz : D₀ z = z * b) (hAngle : f c = f z ^ m * ω)
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → A) (u v : Aˣ) (r : Fin 4 → Aˣ)
    (U : k) (hU : U ≠ 0) (W : Fin 4 → Fin 4 → F) :
    let ρ₀ := IsLocalRing.residue A
    let q := 2 * (s + n)
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    IsUnit (x 1 - x 0) → IsUnit (y 2 - y 0) →
    (x 1 - x 0) * (y 1 - y 0) = z ^ q * (u : A) ^ 2 →
    (x 2 - x 0) * (y 2 - y 0) = z ^ q * (v : A) ^ 2 →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ₀ (x i) * ρ₀ (y i)) = 0 →
    (∀ i : Fin 4, let p := (![ (1, 2), (3, 0), (3, 1), (3, 2)] : Fin 4 → Fin 4 × Fin 4) i
      (r i : A) ^ 2 = (x p.1 - x p.2) * (y p.1 - y p.2)) →
    (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ s * (algebraMap k A U - z ^ n * (∑ i, (↑(r i)⁻¹ : A))) →
    w 0 1 = (↑u⁻¹ : A) → w 1 0 = w 0 1 → w 0 2 = (↑v⁻¹ : A) → w 2 0 = w 0 2 →
    (∀ i l, (i, l) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) →
      z ^ (s + n) ∣ w i l) →
    (∃ i, d₀ (ρ₀ (r i : A) / ρ₀ (r 0 : A)) ≠ 0) →
    (∀ i l, W i l = f z ^ (-(s : ℤ)) * f (w i l)) →
    (∀ i, P (P (X i)) = ∑ l, (X l - X i) * W i l ^ 3) →
    (∀ i, M (M (Y i)) = ∑ l, (Y l - Y i) * W i l ^ 3) → False := by
  intro ρ₀ q X Y P M hx₀ hy₀ hSq₀ hSq₁ hx hy hI hSqR hPot h01 h10 h02 h20 hWeak hVar hW hX hY
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := Localization.AtPrime (polynomialResidueIdeal B)
  let F₁ := RatFunc F
  let F₂ := RatFunc F₁
  let j₁ := (algebraMap A[X] B).comp Polynomial.C
  let j₂ := (algebraMap B[X] L).comp Polynomial.C
  let J := j₂.comp j₁
  letI : IsScalarTower k F F₁ := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k F₁ F₂ := IsScalarTower.of_algebraMap_eq' rfl
  let i₁ : F →ₐ[k] F₁ := IsScalarTower.toAlgHom k F F₁
  let i₂ : F₁ →ₐ[k] F₂ := IsScalarTower.toAlgHom k F₁ F₂
  let i := i₂.comp i₁
  have hzf : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hD' (a : A) : f (D₀ a) = f z ^ (m : ℤ) * D (f a) := by simpa only [zpow_natCast] using hD a
  have hAngle' : f c = f z ^ (m : ℤ) * ω := by simpa only [zpow_natCast] using hAngle
  obtain ⟨f₁, D₁, E₁, R₁, hf₁, hMap₁, hScale₁, hE₁, hR₁, hGen₁⟩ :=
    exists_exact_tangent_rotation_with_generator f hf D₀ D hzf (m : ℤ) hD' ω c hAngle'
  have hLift₁ (a : A) : f₁ (j₁ a) = i₁ (f a) := hMap₁ a
  have hE₁' (a : F) : E₁ (i₁ a) = i₁ (D a) := hE₁ a
  have hS₁ (a : B) : f₁ (D₁ a) = i₁ (f z) ^ m * E₁ (f₁ a) := by
    simpa only [zpow_natCast] using hScale₁ a
  have hD₁ (a : A) : D₁ (j₁ a) = j₁ (D₀ a) := by
    apply hf₁
    rw [hS₁, hLift₁, hLift₁, hE₁', hD, map_mul, map_pow]
  have hRot₁ : D₁ (R₁ : B) = j₁ c * (R₁ : B) := by
    apply hf₁
    rw [hS₁, hR₁, map_mul, hLift₁, hAngle, map_mul, map_pow, mul_assoc]
    rfl
  obtain ⟨dB, hzB⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := dB
  have hZB : f₁ (j₁ z) ≠ 0 := (map_ne_zero_iff f₁ hf₁).mpr hzB.ne_zero
  have hDB : D₁ (j₁ z) = j₁ z * j₁ b := by rw [hD₁, hDz, map_mul]
  obtain ⟨d₁, hd₁⟩ := residue_of_tangent_uniformizer D₁ (j₁ z) hzB.maximalIdeal_eq ⟨j₁ b, hDB⟩
  have hCompat₁ (a : B) : f₁ (D₁ a) = f₁ (j₁ z) ^ m * E₁ (f₁ a) := by rw [hLift₁, hS₁]
  obtain ⟨f₂, D₂, E₂, T, hf₂, hMap₂, hD₂, hE₂, hCompat₂, hSpan, hZ, hGen₂, hT⟩ :=
    exists_horizontal_time_extension_with_generator f₁ hf₁ D₁ E₁ hZB m hCompat₁ hzB.maximalIdeal_eq (j₁ b) hDB
  let Z := J z * (T : L)
  obtain ⟨d₂, hd₂⟩ := residue_of_tangent_uniformizer D₂ Z hSpan (hZ.symm ▸ dvd_zero Z)
  have hLift₂ (a : B) : f₂ (j₂ a) = i₂ (f₁ a) := hMap₂ a
  have hExtend₂ (a : F₁) : E₂ (i₂ a) = i₂ (E₁ a) := hE₂ a
  have hLift (a : A) : f₂ (J a) = i (f a) := by change f₂ (j₂ (j₁ a)) = _; rw [hLift₂, hLift₁]; rfl
  let R := f₁ (R₁ : B)
  have hR : R ≠ 0 := (R₁.isUnit.map f₁).ne_zero
  have hRInv : E₁ R⁻¹ = i₁ (-ω) * R⁻¹ := by
    rw [E₁.leibniz_inv, show E₁ R = i₁ ω * R from hR₁, map_neg, smul_eq_mul]
    field_simp [hR]
    ring
  have hXP := infinity_adjacent_inertial_circular_dynamics D E₁ i₁ hE₁' ω R hR₁ X W hX
  have hYP := infinity_adjacent_inertial_circular_dynamics D E₁ i₁ hE₁' (-ω) R⁻¹ hRInv Y W hY
  let r₂ := R₁.map j₂.toMonoidHom
  have hUR : f₂ (r₂ : L) = i₂ R := hLift₂ (R₁ : B)
  let X₂ (a : Fin 4) := (r₂ : L) * (T : L) ^ n * J (x a)
  let Y₂ (a : Fin 4) := (↑r₂⁻¹ : L) * (T : L) ^ n * J (y a)
  let W₂ (a b : Fin 4) := i (W a b)
  have hFZ : f₂ Z = i (f z) * f₂ (T : L) := by rw [show Z = J z * (T : L) from rfl, map_mul, hLift]
  have hCancel (r x : F₂) : f₂ Z ^ (-(n : ℤ)) * (r * f₂ (T : L) ^ n * x) =
      r * (i (f z) ^ (-(n : ℤ)) * x) := by
    have hT₀ := pow_ne_zero n (T.isUnit.map f₂).ne_zero
    rw [hFZ, zpow_neg, zpow_natCast, mul_pow, mul_inv, zpow_neg, zpow_natCast]
    calc
      _ = ((f₂ (T : L) ^ n)⁻¹ * f₂ (T : L) ^ n) * (r * ((i (f z) ^ n)⁻¹ * x)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hT₀, one_mul]
  have hXR (a : Fin 4) : f₂ Z ^ (-(n : ℤ)) * f₂ (X₂ a) = i₂ (R * i₁ (X a)) := by
    simp only [X₂, map_mul, map_pow, hLift, hUR]
    rw [hCancel]
    simp only [X, map_mul, map_zpow₀, i, AlgHom.comp_apply]
  have hYR (a : Fin 4) : f₂ Z ^ (-(n : ℤ)) * f₂ (Y₂ a) = i₂ (R⁻¹ * i₁ (Y a)) := by
    simp only [Y₂, map_mul, map_pow, map_units_inv, hLift, hUR]
    rw [hCancel]
    simp only [Y, map_mul, map_inv₀, map_zpow₀, i, AlgHom.comp_apply]
  have hWeighted (a l : Fin 4) : f₂ ((T : L) ^ s * J (w a l)) = f₂ Z ^ s * W₂ a l := by
    have hZ₀ : i (f z) ^ s ≠ 0 := pow_ne_zero s ((map_ne_zero_iff i i.injective).mpr hzf)
    rw [map_mul, map_pow, hLift, hFZ, mul_pow]
    simp only [W₂, hW, map_mul, map_zpow₀, zpow_neg, zpow_natCast, map_pow, map_inv₀]
    calc
      _ = (i (f z) ^ s * (i (f z) ^ s)⁻¹) * (f₂ (T : L) ^ s * i (f (w a l))) := by
        rw [mul_inv_cancel₀ hZ₀, one_mul]
      _ = _ := by ring
  refine infinity_adjacent_false_from_exact_gauges (B₀ := B₀) D₀ d₀ hd₀ hDim hz c b s n m j hs hn hTime
    x y w u v r U hU hx₀ hy₀ hSq₀ hSq₁ hx hy hI hSqR hPot h01 h10 h02 h20 hWeak hVar
    D₁ d₁ D₂ d₂ R₁ T f₂ E₂ W₂ hd₁ hD₁ hd₂ hRot₁ hGen₁ hGen₂ hCompat₂ hT hf₂ hZ hD₂ hWeighted ?_ ?_
  · intro a
    change E₂ (E₂ (f₂ Z ^ (-(n : ℤ)) * f₂ (X₂ a))) =
      ∑ l, (f₂ Z ^ (-(n : ℤ)) * f₂ (X₂ l) - f₂ Z ^ (-(n : ℤ)) * f₂ (X₂ a)) * W₂ a l ^ 3
    simp only [hXR, hExtend₂]
    simpa only [W₂, i, AlgHom.comp_apply, map_sum, map_mul, map_sub, map_pow] using congrArg i₂ (hXP a)
  · intro a
    change E₂ (E₂ (f₂ Z ^ (-(n : ℤ)) * f₂ (Y₂ a))) =
      ∑ l, (f₂ Z ^ (-(n : ℤ)) * f₂ (Y₂ l) - f₂ Z ^ (-(n : ℤ)) * f₂ (Y₂ a)) * W₂ a l ^ 3
    simp only [hYR, hExtend₂]
    simpa only [W₂, i, AlgHom.comp_apply, map_sum, map_mul, map_sub, map_pow] using congrArg i₂ (hYP a)

end SaariVerification
