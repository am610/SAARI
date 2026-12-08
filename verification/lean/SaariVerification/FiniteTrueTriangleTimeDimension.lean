import SaariVerification.FiniteTrueTriangleGaugeDimension
import SaariVerification.HorizontalTimeExtension

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem residue_derivation_of_tangent_generator {k A : Type u}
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

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 9500000 in
/-- The horizontal time extension of an exactly rotated Newtonian
true triangle has residue transcendence degree at most one over
its differential constants. The conclusion retains the exact time
extension and the variation of its exterior lengths. -/
theorem finite_true_triangle_horizontal_curve_after_exact_rotation {k A H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field H] [Algebra k H]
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
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let ρ₂ := IsLocalRing.residue L
    let b := algebraMap H (RatFunc H)
    ∃ (g : L →ₐ[k] RatFunc H) (D₂ : Derivation k L L) (E : Derivation k (RatFunc H) (RatFunc H))
      (u : Lˣ) (d₂ : Derivation k (IsLocalRing.ResidueField L) (IsLocalRing.ResidueField L)),
      let Z := j₂ (j₁ z) * (u : L)
      Function.Injective g ∧ (∀ a, g (j₂ a) = b (f a)) ∧ (∀ a, E (b a) = b (Dtime a)) ∧
      (∀ a, g (D₂ a) = g Z ^ m * E (g a)) ∧ IsLocalRing.maximalIdeal L = Ideal.span {Z} ∧
      D₂ Z = 0 ∧ (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) ∧ (∃ i, d₂ (ρ₂ (j₂ (e i : B))) ≠ 0) ∧
      0 < m ∧ Algebra.trdeg (derivationConstantSubfield d₂) (IsLocalRing.ResidueField L) ≤ 1 := by
  intro B ρ₁ j₁ R D₁ Dtime f hf hD₁ hD X₀ X Y r e₀ W e hRotated hX hY
    hNonzero hZero hExterior hSym hExt h12 h13 h23 hForceX hForceY I U hI hInertia hPotential x y
    hLengths hTrue hLarge hY₂ hY₃ hVar L j₂ ρ₂ b
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  have hzF : f (j₁ z) ≠ 0 := (map_ne_zero_iff f hf).mpr hz₁.ne_zero
  have hzD : D₁ (j₁ z) = j₁ z * j₁ c := by rw [hD₁, hTangent, map_mul]
  obtain ⟨d₁, hd₁⟩ := residue_derivation_of_tangent_generator D₁ (j₁ z)
    hz₁.maximalIdeal_eq ⟨j₁ c, hzD⟩
  obtain ⟨g, D₂, E, u, hg, hgMap, hScale, hE, hD₂, hMax, hZ, hUnit, hLog⟩ :=
    exists_horizontal_time_extension_with_generator f hf D₁ Dtime hzF m hD
      hz₁.maximalIdeal_eq (j₁ c) hzD
  let Z := j₂ (j₁ z) * (u : L)
  obtain ⟨d₂, hd₂⟩ := residue_derivation_of_tangent_generator D₂ Z hMax (hZ.symm ▸ dvd_zero Z)
  let X' := j₂ ∘ X
  let Y' := j₂ ∘ Y
  let r' := j₂ ∘ r
  let e' (i : Fin 3) := (e i).map j₂.toMonoidHom
  let W' (i l : Fin 4) := b (W i l)
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  obtain ⟨l, hl⟩ := hVar
  let t := IsLocalRing.residue A (e₀ l : A)
  have hVar' : ∃ i, d₂ (ρ₂ (e' i : L)) ≠ 0 := by
    refine ⟨l, ?_⟩
    have hFirst := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun a => (hD₁ a).trans (one_mul _).symm) t
    change d₁ (i₁ t) = ρ₁ 1 * i₁ (d₀ t) at hFirst
    simp only [map_one, one_mul] at hFirst
    have hSecond := local_polynomial_residue_derivation_compatible D₁ d₁ hd₁ D₂ d₂ ((u : L) ^ m)
      hd₂ hD₂ (i₁ t)
    change d₂ (i₂ (i₁ t)) = ρ₂ ((u : L) ^ m) * i₂ (d₁ (i₁ t)) at hSecond
    change d₂ (i₂ (i₁ t)) ≠ 0
    rw [hSecond, hFirst]
    exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u.isUnit.pow m))
      ((map_ne_zero_iff i₂ i₂.injective).mpr ((map_ne_zero_iff i₁ i₁.injective).mpr hl))
  have hMap (a : B) : g (j₂ a) = b (f a) := hgMap a
  have hDeriv (a : H) : E (b a) = b (Dtime a) := hE a
  have hScalar (a : k) : b (algebraMap k H a) = algebraMap k (RatFunc H) a := rfl
  have hEntry (i l : Fin 4) (a : B) (he : W i l = (f a)⁻¹) : W' i l = (g (j₂ a))⁻¹ := by
    rw [hMap]
    simpa only [W', map_inv₀] using congrArg b he
  have hForce' (p : Fin 4 → B)
      (he : ∀ i, Dtime (Dtime (f (p i))) = ∑ l, (f (p l) - f (p i)) * W i l ^ 3) (i : Fin 4) :
      E (E (g (j₂ (p i)))) = ∑ l, (g (j₂ (p l)) - g (j₂ (p i))) * W' i l ^ 3 := by
    simp only [hMap, hDeriv]
    simpa only [W', map_sum, map_mul, map_pow, map_sub] using congrArg b (he i)
  have hLiftResidue (a : B) : ρ₂ (j₂ a) = i₂ (ρ₁ a) := rfl
  refine ⟨g, D₂, E, u, d₂, hg, hMap, hDeriv, hScale, hMax, hZ, hd₂, hVar', ?_⟩
  refine finite_true_triangle_residue_curve_after_local_gauges D₀ d₀ hd₀ t hl hDim hz c m
    D₁ d₁ D₂ d₂ E g u hg hd₁ hD₁ hd₂ hUnit hD₂ hLog hZ hScale X₀ X' Y' r' e' W'
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hForce' X hForceX) (hForce' Y hForceY)
    I U hI ?_ ?_ ?_ ?_ ?_ ?_ ?_ hVar'
  · intro i
    change j₂ (X i) = j₂ R * j₂ (j₁ (X₀ i))
    rw [hRotated, map_mul]
  · change ∑ i, j₂ (X i) = 0
    rw [← map_sum j₂, hX, map_zero]
  · change ∑ i, j₂ (Y i) = 0
    rw [← map_sum j₂, hY, map_zero]
  · intro i
    exact (map_ne_zero_iff j₂ ((IsLocalization.injective L
      (polynomialResidueIdeal B).primeCompl_le_nonZeroDivisors).comp Polynomial.C_injective)).mpr
      (hNonzero i)
  · intro i
    change ρ₂ (j₂ (r i)) = 0
    rw [hLiftResidue, hZero i, map_zero]
  · intro i
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ (hExterior i)
  · exact fun i l => congrArg b (hSym i l)
  · exact fun i => hEntry _ _ _ (hExt i)
  · exact hEntry _ _ _ h12
  · exact hEntry _ _ _ h13
  · exact hEntry _ _ _ h23
  · simpa only [X', Y', Function.comp_apply, map_sum, map_mul] using congrArg j₂ hInertia
  · have hExteriorVal (i : Fin 3) : g (e' i : L) = b (f (e i : B)) := hMap (e i : B)
    change (∑ i, (g (j₂ (r i)))⁻¹) + (∑ i, (g (e' i : L))⁻¹) = _
    simp_rw [hMap, hExteriorVal]
    simpa only [map_add, map_sum, map_inv₀, hScalar] using congrArg b hPotential
  · intro i
    fin_cases i
    · have he : r 0 ^ 2 = (X 2 - X 1) * (Y 2 - Y 1) := hLengths 0
      change j₂ (r 0) ^ 2 = (j₂ (X 2) - j₂ (X 1)) * (j₂ (Y 2) - j₂ (Y 1))
      simpa only [map_pow, map_mul, map_sub] using congrArg j₂ he
    · have he : r 1 ^ 2 = (X 3 - X 1) * (Y 3 - Y 1) := hLengths 1
      change j₂ (r 1) ^ 2 = (j₂ (X 3) - j₂ (X 1)) * (j₂ (Y 3) - j₂ (Y 1))
      simpa only [map_pow, map_mul, map_sub] using congrArg j₂ he
    · have he : r 2 ^ 2 = (X 3 - X 2) * (Y 3 - Y 2) := hLengths 2
      change j₂ (r 2) ^ 2 = (j₂ (X 3) - j₂ (X 2)) * (j₂ (Y 3) - j₂ (Y 2))
      simpa only [map_pow, map_mul, map_sub] using congrArg j₂ he
  · exact congrArg i₂ hTrue
  · exact fun he => hLarge (i₂.injective he)
  · exact congrArg i₂ hY₂
  · exact congrArg i₂ hY₃

end SaariVerification
