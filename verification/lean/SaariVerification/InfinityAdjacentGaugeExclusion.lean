import SaariVerification.InfinityAdjacentLocalGauges
import SaariVerification.InfinityAdjacentHorizontalChart
import SaariVerification.InfinityAdjacentHorizontalScaling
import SaariVerification.InfinityAdjacentDividedLengths
import SaariVerification.InfinityAdjacentScaleTransport
import SaariVerification.FiniteGaugeAffineModel

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 275000 in
set_option maxRecDepth 4700 in
set_option maxHeartbeats 19000000 in
/-- The exact rotation and time gauges preserve the weighted potential,
geometric constraints and projective variation. The resulting inertial
horizontal chart is excluded by the four-pole Newton equations. -/
theorem infinity_adjacent_false_from_exact_gauges {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c b : A) (s n m j : ℕ) (hs : 0 < s) (hn : 0 < n)
    (hTime : 2 * m = 3 * s + (j + 2 * (s + n)))
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → A) (u v : Aˣ) (r : Fin 4 → Aˣ)
    (U : k) (hU : U ≠ 0) :
    let ρ₀ := IsLocalRing.residue A
    let q := 2 * (s + n)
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
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let J := j₂.comp j₁
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    ∀ (D₁ : Derivation k B B) (d₁ : Derivation k (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField B))
      (D₂ : Derivation k L L) (d₂ : Derivation k (IsLocalRing.ResidueField L) (IsLocalRing.ResidueField L))
      (R₁ : Bˣ) (T : Lˣ) (f : L →ₐ[k] F) (E : Derivation k F F) (W : Fin 4 → Fin 4 → F),
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) → D₁ (R₁ : B) = j₁ c * (R₁ : B) →
    (R₁ : B) = algebraMap A[X] B X → (T : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (T : L) ^ m * j₂ (D₁ a)) →
    D₂ (T : L) = -((T : L) ^ m * (J b * (T : L))) →
    let R := R₁.map j₂.toMonoidHom
    let Z := J z * (T : L)
    let X (i : Fin 4) := (R : L) * (T : L) ^ n * J (x i)
    let Y (i : Fin 4) := (↑R⁻¹ : L) * (T : L) ^ n * J (y i)
    let W' (i l : Fin 4) := (T : L) ^ s * J (w i l)
    Function.Injective f → D₂ Z = 0 → (∀ a, f (D₂ a) = f Z ^ m * E (f a)) →
    (∀ i l, f (W' i l) = f Z ^ s * W i l) →
    (∀ i, E (E (f Z ^ (-(n : ℤ)) * f (X i))) =
      ∑ l, (f Z ^ (-(n : ℤ)) * f (X l) - f Z ^ (-(n : ℤ)) * f (X i)) * W i l ^ 3) →
    (∀ i, E (E (f Z ^ (-(n : ℤ)) * f (Y i))) =
      ∑ l, (f Z ^ (-(n : ℤ)) * f (Y l) - f Z ^ (-(n : ℤ)) * f (Y i)) * W i l ^ 3) → False := by
  intro ρ₀ q hx₀ hy₀ hSq₀ hSq₁ hx hy hI hSqR hPot h01 h10 h02 h20 hWeak hVar
    B L j₁ j₂ J ρ₁ ρ₂ D₁ d₁ D₂ d₂ R₁ T f E W hd₁ hD₁ hd₂ hRot hR₁ hT hD₂ hLog
    R Z X Y W' hf hZ hD hW hX hY
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  obtain ⟨hL, hz₂⟩ := local_polynomial_discreteValuationRing hz₁
  letI : IsDiscreteValuationRing L := hL
  have hUniform : Irreducible Z := (irreducible_mul_isUnit T.isUnit).mpr hz₂
  have hNZ : f Z ≠ 0 := (map_ne_zero_iff f hf).mpr hUniform.ne_zero
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  let ι := i₂.comp i₁
  let t := ρ₂ (T : L)
  have ht₀ : t ≠ 0 := (T.map ρ₂.toMonoidHom).ne_zero
  let δ := j + q
  have hNX := infinity_adjacent_horizontal_scaled_newton f hf E D₂ hNZ hZ m s n δ hTime hD X W' W hW hX
  have hNY := infinity_adjacent_horizontal_scaled_newton f hf E D₂ hNZ hZ m s n δ hTime hD Y W' W hW hY
  have hAffine (p : Fin 4 → L)
      (hp : ∀ i, D₂ (D₂ (p i)) = Z ^ δ * ∑ l, (p l - p i) * W' i l ^ 3) (i l : Fin 4) :
      d₂ (d₂ (ρ₂ (p i - p l))) = 0 := by
    have hz₂ρ : ρ₂ Z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hUniform.not_isUnit
    rw [hd₂, hd₂, map_sub D₂, map_sub D₂, hp, hp, map_sub, map_mul, map_mul, map_pow, hz₂ρ,
      zero_pow (by dsimp [δ, q]; omega : δ ≠ 0), zero_mul, zero_mul, sub_self]
  have hXL : X 1 - X 0 = (R : L) * (T : L) ^ n * J (x 1 - x 0) := by
    simp only [X, ← mul_sub, ← map_sub]
  have hYL : Y 2 - Y 0 = (↑R⁻¹ : L) * (T : L) ^ n * J (y 2 - y 0) := by
    simp only [Y, ← mul_sub, ← map_sub]
  have hHX : IsUnit (X 1 - X 0) := by
    rw [hXL]
    exact (R.isUnit.mul (T.isUnit.pow n)).mul (hx₀.map J)
  have hHY : IsUnit (Y 2 - Y 0) := by
    rw [hYL]
    exact (R⁻¹.isUnit.mul (T.isUnit.pow n)).mul (hy₀.map J)
  let u' := T⁻¹ ^ s * u.map J.toMonoidHom
  let v' := T⁻¹ ^ s * v.map J.toMonoidHom
  let r' (i : Fin 4) := T ^ n * (r i).map J.toMonoidHom
  have hUU (a : Aˣ) : (↑(T⁻¹ ^ s * a.map J.toMonoidHom) : L) = (↑T⁻¹ : L) ^ s * J (a : A) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe]
    rfl
  have hRR (i : Fin 4) : (r' i : L) = (T : L) ^ n * J (r i : A) := by
    simp only [r', Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe]
    rfl
  have hSquare (i l : Fin 4) : (X i - X l) * (Y i - Y l) =
      (T : L) ^ (2 * n) * J ((x i - x l) * (y i - y l)) :=
    infinity_adjacent_scaled_square_transport J R T n (x i) (y i) (x l) (y l)
  have hSmall₀ : (X 1 - X 0) * (Y 1 - Y 0) = Z ^ q * (u' : L) ^ 2 := by
    rw [hSquare, hSq₀, show (u' : L) = _ from hUU u]
    exact (infinity_adjacent_vanishing_square_transport J z T u s n).symm
  have hSmall₁ : (Y 2 - Y 0) * (X 2 - X 0) = Z ^ q * (v' : L) ^ 2 := by
    rw [mul_comm (Y 2 - Y 0), hSquare, hSq₁, show (v' : L) = _ from hUU v]
    exact (infinity_adjacent_vanishing_square_transport J z T v s n).symm
  obtain ⟨a, ha, haDiv⟩ := infinity_adjacent_divided_small_component Z _ _ q u' hHX hSmall₀
  obtain ⟨a', ha', ha'Div⟩ := infinity_adjacent_divided_small_component Z _ _ q v' hHY hSmall₁
  have hSqr (i : Fin 4) : let p := (![ (1, 2), (3, 0), (3, 1), (3, 2)] : Fin 4 → Fin 4 × Fin 4) i
      (r' i : L) ^ 2 = (X p.1 - X p.2) * (Y p.1 - Y p.2) := by
    intro p
    rw [hSquare, hRR, mul_pow, ← pow_mul, Nat.mul_comm n 2, ← map_pow, hSqR i]
  obtain ⟨i, hi⟩ := hVar
  let t₀ := ρ₀ (r i : A) / ρ₀ (r 0 : A)
  have hD' : Algebra.trdeg (derivationConstantSubfield d₂) (IsLocalRing.ResidueField L) ≤ 1 := by
    apply infinity_adjacent_local_gauged_residue_trdeg_le_one D₀ d₀ hd₀ t₀ hi hDim c b
      D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ R₁ T m n hn hR₁ hT hRot hD₂ hLog (x 1 - x 0) (y 2 - y 0)
      (ρ₂ (X 1 - X 0)) (ρ₂ (Y 2 - Y 0))
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hHX) ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hHY)
      ?_ ?_ (hAffine X hNX 1 0) (hAffine Y hNY 2 0)
    · rw [hXL, map_mul, map_mul, map_pow]
      rfl
    · rw [hYL, map_mul, map_mul, map_pow, map_units_inv]
      rfl
  have hVar' : ∃ i, d₂ (ρ₂ (r' i : L) / ρ₂ (r' 0 : L)) ≠ 0 := by
    refine ⟨i, ?_⟩
    have hResR (i : Fin 4) : ρ₂ (r' i : L) = t ^ n * ι (ρ₀ (r i : A)) := by
      rw [hRR, map_mul, map_pow]
      rfl
    have hEq : ρ₂ (r' i : L) / ρ₂ (r' 0 : L) = ι t₀ := by
      rw [hResR i, hResR 0, mul_div_mul_left _ _ (pow_ne_zero _ ht₀)]
      exact (map_div₀ ι _ _).symm
    have hFirst := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun a => (hD₁ a).trans (one_mul _).symm) t₀
    change d₁ (i₁ t₀) = ρ₁ 1 * i₁ (d₀ t₀) at hFirst
    simp only [map_one, one_mul] at hFirst
    have hSecond := local_polynomial_residue_derivation_compatible D₁ d₁ hd₁ D₂ d₂ ((T : L) ^ m)
      hd₂ hD₂ (i₁ t₀)
    change d₂ (i₂ (i₁ t₀)) = ρ₂ ((T : L) ^ m) * i₂ (d₁ (i₁ t₀)) at hSecond
    rw [hEq]
    change d₂ (i₂ (i₁ t₀)) ≠ 0
    rw [hSecond, hFirst]
    exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (T.isUnit.pow m))
      ((map_ne_zero_iff i₂ i₂.injective).mpr ((map_ne_zero_iff i₁ i₁.injective).mpr hi))
  have hCenter (p : Fin 4 → A) (C : L) (hp : ∑ i, p i = 0) : (∑ i, C * J (p i)) = 0 := by
    rw [← Finset.mul_sum, ← map_sum, hp, map_zero, mul_zero]
  have hI' : ∑ i, ρ₂ (X i) * ρ₂ (Y i) = 0 := by
    have hTerm (i : Fin 4) : X i * Y i = (T : L) ^ (2 * n) * J (x i * y i) := by
      simpa only [map_zero, mul_zero, sub_zero] using
        infinity_adjacent_scaled_square_transport J R T n (x i) (y i) 0 0
    have hRes (i : Fin 4) : ρ₂ (X i) * ρ₂ (Y i) = t ^ (2 * n) * ι (ρ₀ (x i) * ρ₀ (y i)) := by
      rw [← map_mul, hTerm, map_mul, map_pow]
      congr 1
    simp_rw [hRes]
    rw [← Finset.mul_sum, ← map_sum, hI, map_zero, mul_zero]
  have hUInv (a : Aˣ) : (↑(T⁻¹ ^ s * a.map J.toMonoidHom)⁻¹ : L) = (T : L) ^ s * J (↑a⁻¹ : A) := by
    rw [infinity_adjacent_transport_unit_inverse, inv_inv]
  have hPot' := infinity_adjacent_potential_scale_transport J z (algebraMap k A U) T s n u v r hPot
  obtain ⟨M, hFinite, hFrac⟩ := local_polynomial_two_residue_has_affine_model (k := k) (A := A) (B₀ := B₀)
  letI : Algebra.FiniteType k M := hFinite
  letI : IsFractionRing M (IsLocalRing.ResidueField L) := hFrac
  exact infinity_adjacent_false_on_horizontal_chart (B := M) D₂ d₂ hd₂ hD' hUniform hZ s n j hs hn
    X Y W' a a' u' v' r' U hU hNX hNY haDiv ha'Div
    (by change (T : L) ^ s * J (w 0 1) = (↑(T⁻¹ ^ s * u.map J.toMonoidHom)⁻¹ : L); rw [hUInv, h01])
    (by dsimp only [W']; rw [h10])
    (by change (T : L) ^ s * J (w 0 2) = (↑(T⁻¹ ^ s * v.map J.toMonoidHom)⁻¹ : L); rw [hUInv, h02])
    (by dsimp only [W']; rw [h20])
    (fun i l h => infinity_adjacent_reciprocal_weight_transport J z (w i l) T s n (hWeak i l h))
    ha ha' hPot' (hCenter x _ hx) (hCenter y _ hy) hI' (hSqr 0) (hSqr 1) (hSqr 2) (hSqr 3) hVar'

end SaariVerification
