import SaariVerification.FiniteTrueTriangleTimeDimension
import SaariVerification.FiniteTrueTriangleHorizontalCases
import SaariVerification.FiniteGaugeAffineModel

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 12500000 in
/-- Exact local rotation and the horizontal time extension exclude a
finite triangle with one true edge on a primitive tangent chart. -/
theorem finite_true_triangle_false_after_exact_rotation {k A B₀ H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field H] [Algebra k H]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (hTangent : D₀ z = z * c) (m : ℕ) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let ρ₁ := IsLocalRing.residue B
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let R := algebraMap A[X] B Polynomial.X
    ∀ (D₁ : Derivation k B B) (Dtime : Derivation k H H) (f : B →ₐ[k] H),
    Function.Injective f → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, f (D₁ a) = f (j₁ z) ^ m * Dtime (f a)) →
    ∀ (X₀ : Fin 4 → A) (X Y : Fin 4 → B) (r : Fin 3 → B) (e₀ : Fin 3 → Aˣ)
      (W : Fin 4 → Fin 4 → H),
    let e (i : Fin 3) := (e₀ i).map j₁.toMonoidHom
    (∀ i, X i = R * j₁ (X₀ i)) → (∑ i, X i) = 0 → (∑ i, Y i) = 0 →
    (∀ i, r i ≠ 0) → (∀ i, ρ₁ (r i) = 0) →
    (∀ i, (e i : B) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ)) →
    (∀ i l, W i l = W l i) → (∀ i : Fin 3, W 0 i.succ = (f (e i : B))⁻¹) →
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ l, (f (X l) - f (X i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ l, (f (Y l) - f (Y i)) * W i l ^ 3) →
    ∀ (I U : k), I ≠ 0 → (∑ i, X i * Y i) = algebraMap k B I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : B))⁻¹) = algebraMap k H U →
    let x : Fin 3 → B := ![X 2 - X 1, X 3 - X 1, X 3 - X 2]
    let y : Fin 3 → B := ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 2]
    (∀ i, r i ^ 2 = x i * y i) → ρ₁ (X 2) = ρ₁ (X 1) → ρ₁ (X 3) ≠ ρ₁ (X 1) →
    ρ₁ (Y 2) = ρ₁ (Y 1) → ρ₁ (Y 3) = ρ₁ (Y 1) →
    (∃ i, d₀ (IsLocalRing.residue A (e₀ i : A)) ≠ 0) →
    False := by
  intro B ρ₁ j₁ R D₁ Dtime f hf hD₁ hD X₀ X Y r e₀ W e hRotated hX hY
    hNonzero hZero hExterior hSym hExt h12 h13 h23 hForceX hForceY I U hI hInertia hPotential x y
    hLengths hTrue hLarge hY₂ hY₃ hVar
  obtain ⟨g, D₂, E, u, d₂, hg, hgMap, hDeriv, hScale, _, hZ, hd₂, hVar', hm, hDim'⟩ :=
    finite_true_triangle_horizontal_curve_after_exact_rotation D₀ d₀ hd₀ hDim hz c hTangent m
      D₁ Dtime f hf hD₁ hD X₀ X Y r e₀ W hRotated hX hY hNonzero hZero hExterior hSym hExt
      h12 h13 h23 hForceX hForceY I U hI hInertia hPotential hLengths hTrue hLarge hY₂ hY₃ hVar
  let L := Localization.AtPrime (polynomialResidueIdeal B)
  let j₂ := (algebraMap B[X] L).comp Polynomial.C
  let ρ₂ := IsLocalRing.residue L
  let b := algebraMap H (RatFunc H)
  let Z := j₂ (j₁ z) * (u : L)
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  obtain ⟨hL, hz₂⟩ := local_polynomial_discreteValuationRing hz₁
  letI : IsDiscreteValuationRing L := hL
  have hUniformizer : Irreducible Z := (irreducible_mul_isUnit u.isUnit).mpr hz₂
  obtain ⟨M, hFinite, hFrac⟩ := local_polynomial_two_residue_has_affine_model (k := k) (A := A) (B₀ := B₀)
  letI : Algebra.FiniteType k M := hFinite
  letI : IsFractionRing M (IsLocalRing.ResidueField L) := hFrac
  let X' := j₂ ∘ X
  let Y' := j₂ ∘ Y
  let r' := j₂ ∘ r
  let e' (i : Fin 3) := (e i).map j₂.toMonoidHom
  let W' (i l : Fin 4) := b (W i l)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  have hMap (a : B) : g (j₂ a) = b (f a) := hgMap a
  have hE (a : H) : E (b a) = b (Dtime a) := hDeriv a
  have hConst (a : k) : b (algebraMap k H a) = algebraMap k (RatFunc H) a := rfl
  have hEntry (i l : Fin 4) (a : B) (he : W i l = (f a)⁻¹) : W' i l = (g (j₂ a))⁻¹ := by
    rw [hMap]
    simpa only [W', map_inv₀] using congrArg b he
  have hForce' (p : Fin 4 → B)
      (he : ∀ i, Dtime (Dtime (f (p i))) = ∑ l, (f (p l) - f (p i)) * W i l ^ 3) (i : Fin 4) :
      E (E (g (j₂ (p i)))) = ∑ l, (g (j₂ (p l)) - g (j₂ (p i))) * W' i l ^ 3 := by
    simp only [hMap, hE]
    simpa only [W', map_sum, map_mul, map_pow, map_sub] using congrArg b (he i)
  have hLiftResidue (a : B) : ρ₂ (j₂ a) = i₂ (ρ₁ a) := rfl
  refine finite_true_triangle_false_on_horizontal_chart (B := M) g hg E D₂ d₂ hd₂ hDim'
    hUniformizer hZ m hm hScale X' Y' ?_ ?_ r' ?_ ?_ e' ?_ W' ?_ ?_
    (hEntry _ _ _ h12) (hEntry _ _ _ h13) (hEntry _ _ _ h23)
    (hForce' X hForceX) (hForce' Y hForceY) I U hI ?_ ?_ ?_ ?_ ?_ ?_ ?_ hVar'
  · change ∑ i, j₂ (X i) = 0
    rw [← map_sum j₂, hX, map_zero]
  · change ∑ i, j₂ (Y i) = 0
    rw [← map_sum j₂, hY, map_zero]
  · intro i
    exact (map_ne_zero_iff j₂ ((IsLocalization.injective L
      (polynomialResidueIdeal B).primeCompl_le_nonZeroDivisors).comp Polynomial.C_injective)).mpr (hNonzero i)
  · intro i
    change ρ₂ (j₂ (r i)) = 0
    rw [hLiftResidue, hZero i, map_zero]
  · intro i
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ (hExterior i)
  · exact fun i l => congrArg b (hSym i l)
  · exact fun i => hEntry _ _ _ (hExt i)
  · simpa only [X', Y', Function.comp_apply, map_sum, map_mul] using congrArg j₂ hInertia
  · have hOutside (i : Fin 3) : g (e' i : L) = b (f (e i : B)) := hgMap (e i : B)
    change (∑ i, (g (j₂ (r i)))⁻¹) + (∑ i, (g (e' i : L))⁻¹) = _
    simp_rw [hMap, hOutside]
    simpa only [map_add, map_sum, map_inv₀, hConst] using congrArg b hPotential
  · intro i
    have hMapped (a b c d : Fin 4) (h : r i ^ 2 = (X a - X b) * (Y c - Y d)) :
        j₂ (r i) ^ 2 = (j₂ (X a) - j₂ (X b)) * (j₂ (Y c) - j₂ (Y d)) := by
      simpa only [map_pow, map_mul, map_sub] using congrArg j₂ h
    fin_cases i
    · exact hMapped 2 1 2 1 (hLengths 0)
    · exact hMapped 3 1 3 1 (hLengths 1)
    · exact hMapped 3 2 3 2 (hLengths 2)
  · exact congrArg i₂ hTrue
  · exact fun he => hLarge (i₂.injective he)
  · exact congrArg i₂ hY₂
  · exact congrArg i₂ hY₃

end SaariVerification
