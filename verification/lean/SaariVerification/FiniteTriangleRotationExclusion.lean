import SaariVerification.FiniteTriangleTwoGaugeExclusion
import SaariVerification.FiniteTriangleTimePole
import SaariVerification.HorizontalTimeExtension

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem residue_derivation_of_span {k A : Type*} [CommRing k] [CommRing A]
    [IsLocalRing A] [Algebra k A] (D : Derivation k A A) (z : A)
    (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z}) (hTangent : z ∣ D z) :
    ∃ d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a) := by
  apply exists_residue_derivation D
  intro a ha
  rw [hSpan, Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨b, rfl⟩ := ha
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (hTangent.mul_left _)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 9700000 in
/-- After the exact rotation, the local Newtonian equations of an
isolated nontrue triangle are inconsistent for any integer exponent
of the regular tangent scaling. -/
theorem finite_nontrue_triangle_false_after_exact_rotation {k A B₀ H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)] [Field H] [Algebra k H]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (hTangent : D₀ z = z * c) (m : ℤ) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let R := algebraMap A[X] B Polynomial.X
    let ρ₁ := IsLocalRing.residue B
    ∀ (D₁ : Derivation k B B) (Dtime : Derivation k H H) (f : B →ₐ[k] H),
    Function.Injective f → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, f (D₁ a) = f (j₁ z) ^ m * Dtime (f a)) →
    ∀ (X₀ Y₀ : Fin 4 → A) (r₀ : Fin 3 → A) (e₀ : Fin 3 → Aˣ) (P Q : Fin 4 → B)
      (W : Fin 4 → Fin 4 → H),
    let e (i : Fin 3) := (e₀ i).map j₁.toMonoidHom
    (∀ i, P i = R * j₁ (X₀ i)) → (∀ i, R * Q i = j₁ (Y₀ i)) →
    (∑ i, P i) = 0 → (∑ i, Q i) = 0 →
    (∀ i, j₁ (r₀ i) ≠ 0) → (∀ i, ρ₁ (j₁ (r₀ i)) = 0) →
    (∀ i l : Fin 3, i ≠ l → IsUnit (P i.succ - P l.succ)) →
    (∀ i, j₁ (r₀ i) ^ 2 = triangleEdgeProduct (P ∘ Fin.succ) (Q ∘ Fin.succ) i) →
    (∀ i : Fin 3, (e i : B) ^ 2 = (P 0 - P i.succ) * (Q 0 - Q i.succ)) →
    (∃ i, d₀ (IsLocalRing.residue A (e₀ i : A)) ≠ 0) →
    (∀ i l, W i l = W l i) → (∀ i : Fin 3, W 0 i.succ = (f (e i : B))⁻¹) →
    W (Fin.succ 0) (Fin.succ 1) = (f (j₁ (r₀ 0)))⁻¹ →
    W (Fin.succ 1) (Fin.succ 2) = (f (j₁ (r₀ 1)))⁻¹ →
    W (Fin.succ 2) (Fin.succ 0) = (f (j₁ (r₀ 2)))⁻¹ →
    (∀ i, Dtime (Dtime (f (P i))) = ∑ l, (f (P l) - f (P i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Q i))) = ∑ l, (f (Q l) - f (Q i)) * W i l ^ 3) →
    ∀ (I J U : k), I ≠ 0 →
    (∑ i, f (P i) * f (Q i)) = algebraMap k H I →
    (∑ i, (f (P i) * Dtime (f (Q i)) - Dtime (f (P i)) * f (Q i))) = algebraMap k H J →
    (∑ i, Dtime (f (P i)) * Dtime (f (Q i))) = algebraMap k H U →
    (∑ i, (f (j₁ (r₀ i)))⁻¹) + (∑ i, (f (e i : B))⁻¹) = algebraMap k H U → False := by
  intro B j₁ R ρ₁ D₁ Dtime f hf hD₁ hD X₀ Y₀ r₀ e₀ P Q W e hP hQ hSumP hSumQ
    hNonzero hZero hLarge hLength hExterior hVar hSym hExt h01 h12 h20 hForceP hForceQ
    I J U hI hInertia hAngular hKinetic hPotential
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  have hzF : f (j₁ z) ≠ 0 := (map_ne_zero_iff f hf).mpr hz₁.ne_zero
  by_cases hm : 0 ≤ m
  · let n := m.toNat
    have hn : (n : ℤ) = m := Int.toNat_of_nonneg hm
    have hDn (a : B) : f (D₁ a) = f (j₁ z) ^ n * Dtime (f a) := by
      simpa only [← hn, zpow_natCast] using hD a
    have hD₁z : D₁ (j₁ z) = j₁ z * j₁ c := by rw [hD₁, hTangent, map_mul]
    obtain ⟨d₁, hd₁⟩ := residue_derivation_of_span D₁ (j₁ z) hz₁.maximalIdeal_eq ⟨j₁ c, hD₁z⟩
    obtain ⟨g, D₂, E, u, hg, hgMap, hScale, hE, hD₂, hMax, hZ, hUnit, hLog⟩ :=
      exists_horizontal_time_extension_with_generator f hf D₁ Dtime hzF n hDn
        hz₁.maximalIdeal_eq (j₁ c) hD₁z
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let Z := j₂ (j₁ z) * (u : L)
    let b := algebraMap H (RatFunc H)
    let ρ₂ := IsLocalRing.residue L
    obtain ⟨d₂, hd₂⟩ := residue_derivation_of_span D₂ Z hMax (hZ.symm ▸ dvd_zero Z)
    let P' := j₂ ∘ P
    let Q' := j₂ ∘ Q
    let e' (i : Fin 3) := (e i).map j₂.toMonoidHom
    let W' (i l : Fin 4) := b (W i l)
    let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
    let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
    obtain ⟨j, hj⟩ := hVar
    let t := IsLocalRing.residue A (e₀ j : A)
    have hVar' : ∃ i, d₂ (ρ₂ (e' i : L)) ≠ 0 := by
      refine ⟨j, ?_⟩
      have hFirst := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
        (fun x => (hD₁ x).trans (one_mul _).symm) t
      change d₁ (i₁ t) = ρ₁ 1 * i₁ (d₀ t) at hFirst
      simp only [map_one, one_mul] at hFirst
      have hSecond := local_polynomial_residue_derivation_compatible D₁ d₁ hd₁ D₂ d₂ ((u : L) ^ n)
        hd₂ hD₂ (i₁ t)
      change d₂ (i₂ (i₁ t)) = ρ₂ ((u : L) ^ n) * i₂ (d₁ (i₁ t)) at hSecond
      change d₂ (i₂ (i₁ t)) ≠ 0
      rw [hSecond, hFirst]
      exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u.isUnit.pow n))
        ((map_ne_zero_iff i₂ i₂.injective).mpr ((map_ne_zero_iff i₁ i₁.injective).mpr hj))
    have hMap (a : B) : g (j₂ a) = b (f a) := hgMap a
    have hDeriv (a : H) : E (b a) = b (Dtime a) := hE a
    have hSigned (i : Fin 3) : g (j₂ (j₁ (r₀ i))) = b (f (j₁ (r₀ i))) := hMap (j₁ (r₀ i))
    have hExteriorVal (i : Fin 3) : g (e' i : L) = b (f (e i : B)) := hMap (e i : B)
    have hScalar (a : k) : b (algebraMap k H a) = algebraMap k (RatFunc H) a := rfl
    have hEntry (i l : Fin 4) (a : B) (he : W i l = (f a)⁻¹) : W' i l = (g (j₂ a))⁻¹ := by
      rw [hMap]
      simpa only [W', map_inv₀] using congrArg b he
    have hForce' (p : Fin 4 → B)
        (he : ∀ i, Dtime (Dtime (f (p i))) = ∑ l, (f (p l) - f (p i)) * W i l ^ 3) (i : Fin 4) :
        E (E (g (j₂ (p i)))) = ∑ l, (g (j₂ (p l)) - g (j₂ (p i))) * W' i l ^ 3 := by
      simp only [hMap, hDeriv]
      simpa only [W', map_sum, map_mul, map_pow, map_sub] using congrArg b (he i)
    refine finite_nontrue_triangle_false_after_local_gauges (B₀ := B₀) D₀ d₀ hd₀ t hj hDim hz c n
      D₁ d₁ D₂ d₂ E g u hg hd₁ hD₁ hd₂ hUnit hD₂ hLog hZ hScale X₀ Y₀ r₀ P' Q' e' W'
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hVar' ?_ ?_ ?_ ?_ ?_ ?_ ?_ I J U hI ?_ ?_ ?_ ?_
    · intro i
      change j₂ (P i) = j₂ R * j₂ (j₁ (X₀ i))
      rw [hP, map_mul]
    · intro i
      change j₂ R * j₂ (Q i) = j₂ (j₁ (Y₀ i))
      rw [← map_mul, hQ]
    · change ∑ i, j₂ (P i) = 0
      rw [← map_sum j₂, hSumP, map_zero]
    · change ∑ i, j₂ (Q i) = 0
      rw [← map_sum j₂, hSumQ, map_zero]
    · intro i
      have hInj : Function.Injective j₂ := (IsLocalization.injective L
        (polynomialResidueIdeal B).primeCompl_le_nonZeroDivisors).comp Polynomial.C_injective
      exact (map_ne_zero_iff j₂ hInj).mpr (hNonzero i)
    · intro i
      exact (local_polynomial_residue_C_eq_zero _).mpr (hZero i)
    · intro i l hil
      change IsUnit (j₂ (P i.succ) - j₂ (P l.succ))
      rw [← map_sub]
      exact (hLarge i l hil).map j₂
    · intro i
      simpa only [map_pow, map_triangle_edge_product, P', Q', Function.comp_def] using congrArg j₂ (hLength i)
    · intro i
      simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, P', Q', Function.comp_apply]
        using congrArg j₂ (hExterior i)
    · intro i l
      exact congrArg b (hSym i l)
    · exact fun i => hEntry _ _ _ (hExt i)
    · exact hEntry _ _ _ h01
    · exact hEntry _ _ _ h12
    · exact hEntry _ _ _ h20
    · exact hForce' P hForceP
    · exact hForce' Q hForceQ
    · change (∑ i, g (j₂ (P i)) * g (j₂ (Q i))) = _
      simp only [hMap]
      simpa only [map_sum, map_mul, hScalar] using congrArg b hInertia
    · change (∑ i, (g (j₂ (P i)) * E (g (j₂ (Q i))) - E (g (j₂ (P i))) * g (j₂ (Q i)))) = _
      simp only [hMap, hDeriv]
      simpa only [map_sum, map_mul, map_sub, hScalar] using congrArg b hAngular
    · change (∑ i, E (g (j₂ (P i))) * E (g (j₂ (Q i)))) = _
      simp only [hMap, hDeriv]
      simpa only [map_sum, map_mul, hScalar] using congrArg b hKinetic
    · change (∑ i, (g (j₂ (j₁ (r₀ i))))⁻¹) + (∑ i, (g (e' i : L))⁻¹) = _
      simp_rw [hSigned, hExteriorVal]
      simpa only [map_add, map_sum, map_inv₀, hScalar] using congrArg b hPotential
  · let n := (-m).toNat
    have hn : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hReg (a : B) : Dtime (f a) ∈ f.toRingHom.range := by
      refine ⟨(j₁ z) ^ n * D₁ a, ?_⟩
      change f ((j₁ z) ^ n * D₁ a) = Dtime (f a)
      rw [map_mul, map_pow, hD, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hzF,
        show (n : ℤ) + m = 0 by omega, zpow_zero, one_mul]
    exact finite_nontrue_triangle_physical_time_not_regular f hf Dtime hz₁ P Q hSumP hSumQ
      (j₁ ∘ r₀) hNonzero hZero hLarge hLength e W hSym hExt h01 h12 h20 hForceP hForceQ U hPotential hReg

end SaariVerification
