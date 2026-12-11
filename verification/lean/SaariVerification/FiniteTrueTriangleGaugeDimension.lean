import SaariVerification.FiniteTrueTriangleAbsoluteForces
import SaariVerification.HorizontalAffineGaugeDimension

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 8500000 in
/-- The centered Newton equations of a true-edge triangle supply the
outer constant and varying affine inner separation needed to keep
curve dimension after the actual rotation and time gauges. -/
theorem finite_true_triangle_residue_curve_after_local_gauges {k A H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field H] [Algebra k H]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t : IsLocalRing.ResidueField A) (ht : d₀ t ≠ 0)
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (m : ℕ) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let j := j₂.comp j₁
    let R := j₂ (algebraMap A[X] B Polynomial.X)
    ∀ (D₁ : Derivation k B B)
      (d₁ : Derivation k (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField B))
      (D₂ : Derivation k L L)
      (d₂ : Derivation k (IsLocalRing.ResidueField L) (IsLocalRing.ResidueField L))
      (Dtime : Derivation k H H) (f : L →ₐ[k] H) (u : Lˣ),
    let Z := j z * (u : L)
    Function.Injective f →
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) →
    (u : L) = algebraMap B[X] L Polynomial.X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ (j₁ c) * (u : L))) →
    D₂ Z = 0 → (∀ a, f (D₂ a) = f Z ^ m * Dtime (f a)) →
    ∀ (X₀ : Fin 4 → A) (X Y : Fin 4 → L) (r : Fin 3 → L) (e : Fin 3 → Lˣ)
      (W : Fin 4 → Fin 4 → H),
    (∀ i, X i = R * j (X₀ i)) → (∑ i, X i) = 0 → (∑ i, Y i) = 0 →
    (∀ i, r i ≠ 0) → (∀ i, ρ₂ (r i) = 0) →
    (∀ i, (e i : L) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ)) →
    (∀ i l, W i l = W l i) → (∀ i : Fin 3, W 0 i.succ = (f (e i : L))⁻¹) →
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ l, (f (X l) - f (X i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ l, (f (Y l) - f (Y i)) * W i l ^ 3) →
    ∀ (I U : k), I ≠ 0 → (∑ i, X i * Y i) = algebraMap k L I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : L))⁻¹) = algebraMap k H U →
    let x : Fin 3 → L := ![X 2 - X 1, X 3 - X 1, X 3 - X 2]
    let y : Fin 3 → L := ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 2]
    (∀ i, r i ^ 2 = x i * y i) → ρ₂ (X 2) = ρ₂ (X 1) → ρ₂ (X 3) ≠ ρ₂ (X 1) →
    ρ₂ (Y 2) = ρ₂ (Y 1) → ρ₂ (Y 3) = ρ₂ (Y 1) →
    (∃ i, d₂ (ρ₂ (e i : L)) ≠ 0) →
    0 < m ∧ Algebra.trdeg (derivationConstantSubfield d₂) (IsLocalRing.ResidueField L) ≤ 1 := by
  intro B L ρ₁ ρ₂ j₁ j₂ j R D₁ d₁ D₂ d₂ Dtime f u Z hf hd₁ hD₁ hd₂ hu hD₂ hLog hZ hD
    X₀ X Y r e W hRotated hX hY hNonzero hZero hExterior hSym hExt h12 h13 h23 hForceX hForceY
    I U hI hInertia hPotential x y hLengths hTrue hLarge hY₂ hY₃ hVar
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  obtain ⟨hL, hz₂⟩ := local_polynomial_discreteValuationRing hz₁
  letI : IsDiscreteValuationRing L := hL
  have hSpan : IsLocalRing.maximalIdeal L = Ideal.span {Z} := by
    change IsLocalRing.maximalIdeal L = Ideal.span {j z * (u : L)}
    rw [Ideal.span_singleton_mul_right_unit u.isUnit]
    exact hz₂.maximalIdeal_eq
  have hUniform : Irreducible Z :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (mul_ne_zero hz₂.ne_zero u.ne_zero) hSpan
  obtain ⟨n, _, _, hOrder, hMove, hAffine, hOuter, hOuterD⟩ :=
    finite_true_triangle_horizontal_data_of_four_body f hf Dtime D₂ d₂ hd₂ hUniform hZ m hD
      X Y hX hY r hNonzero hZero e hExterior W hSym hExt h12 h13 h23 hForceX hForceY I U hI
      hInertia hPotential hLengths hTrue hLarge hY₂ hY₃ hVar
  have hm : 0 < m := by omega
  let ρ₀ := IsLocalRing.residue A
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  let ι := i₂.comp i₁
  have hResidue (a : A) : ρ₂ (j a) = ι (ρ₀ a) := rfl
  have hOuterEq : ρ₂ (X 0) = ρ₂ R * ι (ρ₀ (X₀ 0)) := by
    rw [hRotated, map_mul, hResidue]
  have hInnerEq : ρ₂ (x 1) = ρ₂ R * ι (ρ₀ (X₀ 3 - X₀ 1)) := by
    change ρ₂ (X 3 - X 1) = _
    rw [hRotated 3, hRotated 1, ← mul_sub, ← map_sub j, map_mul, hResidue]
  have hOuter₀ : ρ₀ (X₀ 0) ≠ 0 := by
    intro he
    exact hOuter (by rw [hOuterEq, he, map_zero, mul_zero])
  refine ⟨hm, horizontal_affine_two_gauge_residue_trdeg_le_one D₀ d₀ hd₀ t ht hDim D₁ d₁ D₂ d₂
    hd₁ hD₁ hd₂ u (j₁ c) m hu hD₂ hLog ⟨ρ₀ c, rfl⟩
    (ρ₀ (X₀ 0)) (ρ₀ (X₀ 3 - X₀ 1)) hOuter₀ ?_ hm ?_ ?_⟩
  · rw [hOuterEq] at hOuterD
    exact hOuterD
  · rw [hInnerEq] at hMove
    exact hMove
  · rw [hInnerEq] at hAffine
    exact hAffine

end SaariVerification
