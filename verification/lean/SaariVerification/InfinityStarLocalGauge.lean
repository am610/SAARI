import SaariVerification.InfinityStarGauge

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 5300000 in
/-- Apply the star curve bound to the residue fields of the local
rotation and horizontal time extensions. -/
theorem infinity_star_local_gauged_residue_trdeg_le_one {k A : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t₀ : IsLocalRing.ResidueField A) (ht₀ : d₀ t₀ ≠ 0)
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let K := IsLocalRing.ResidueField B
    let F := IsLocalRing.ResidueField L
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
    let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
    let ι := i₂.comp i₁
    ∀ (D₁ : Derivation k B B) (d₁ : Derivation k K K)
      (D₂ : Derivation k L L) (d₂ : Derivation k F F),
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) →
    ∀ (u : Lˣ) (c : B) (m n s : ℕ), 0 < m → 0 < s →
    (u : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ c * (u : L))) →
    (∃ c₀ : IsLocalRing.ResidueField A, ρ₁ c = i₁ c₀) →
    let r := i₂ (ρ₁ (algebraMap A[X] B X))
    let v := ρ₂ (u : L)
    ∀ (w₀ : IsLocalRing.ResidueField A) (x₀ y₀ : Fin 3 → IsLocalRing.ResidueField A)
      (β x y : Fin 3 → F),
    w₀ ≠ 0 → (∀ j, β j ≠ 0) → d₂ (r * ι w₀) = 0 →
    (∀ i, x i = v ^ (2 * (n : ℤ)) * (r * ι (x₀ i))) →
    (∀ i, y i = v ^ (-(2 * ((n : ℤ) + (s : ℤ)))) * (r⁻¹ * ι (y₀ i))) →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 →
    (∀ i, β i ^ 2 = triangleEdgeProduct x y i) → (∑ i, (β i)⁻¹) = 0 →
    ∀ pivot : Fin 3, (∃ i, d₂ (x i / x pivot) ≠ 0) →
    (((∀ i, d₂ (d₂ (x i)) = 0) ∧ (∀ i, d₂ (d₂ (y i)) = 0)) ∨
      (2 * m = 3 * s ∧ (∑ i, d₂ (x i) * d₂ (y i)) = 0 ∧
        (∀ i, d₂ (d₂ (x i)) = triangleNewtonForce β x i) ∧
        (∀ i, d₂ (d₂ (y i)) = triangleNewtonForce β y i))) →
    Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  intro B L K F ρ₁ ρ₂ j₁ j₂ i₁ i₂ ι D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ u c m n s hm hs hUnit hD₂ hLog
  rintro ⟨c₀, hc₀⟩ r v w₀ x₀ y₀ β x y hw₀ hβ hRotation hX hY hx hy hSq hPot pivot hVar hDynamics
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let δ : Derivation k F F := (v ^ m)⁻¹ • d₂
  obtain ⟨hAct, hCoeff, hLog'⟩ :=
    local_polynomial_horizontal_residue_derivation D₁ d₁ hd₁ D₂ d₂ u c m hd₂ hD₂ hLog
  have hBase (a : IsLocalRing.ResidueField A) : d₁ (i₁ a) = i₁ (d₀ a) := by
    have he := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun x => (hD₁ x).trans (one_mul _).symm) a
    simpa only [map_one, one_mul] using he
  have hRestrict (a : IsLocalRing.ResidueField A) : δ (ι a) = ι (d₀ a) := by
    change δ (i₂ (i₁ a)) = i₂ (i₁ (d₀ a))
    have he : δ (i₂ (i₁ a)) = i₂ (d₁ (i₁ a)) := hCoeff (i₁ a)
    rw [he, hBase]
  have hRate : δ v = ι (-c₀) * v := by
    have he : δ v = (-i₂ (ρ₁ c)) * v := hLog'
    rw [he, hc₀]
    change (-i₂ (i₁ c₀)) * v = i₂ (i₁ (-c₀)) * v
    rw [map_neg, map_neg]
  have hv : v ≠ 0 := (u.map ρ₂.toMonoidHom).ne_zero
  refine infinity_star_gauged_residue_trdeg_le_one ι d₀ d₂ δ hRestrict t₀ ht₀ hDim r v hv m n s hm hs
    hAct w₀ (-c₀) hw₀ hRotation hRate x₀ y₀ β x y hβ hX hY hx hy hSq hPot pivot hVar hDynamics ?_
  intro C E hE hR hV
  apply top_unique
  intro a _
  apply local_polynomial_two_residue_mem_of_generators (A := A) E.toSubfield hE hR _ a
  change ρ₂ (algebraMap B[X] L X) ∈ E
  rw [← hUnit]
  exact hV

end SaariVerification
