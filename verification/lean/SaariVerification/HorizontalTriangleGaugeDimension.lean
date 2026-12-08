import SaariVerification.FiniteTriangleCriticalGaugeField
import SaariVerification.LocalPolynomialResidueField

namespace SaariVerification

open IntermediateField Polynomial

universe u

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 5400000 in
/-- For both horizontal orders, the leading centered force and the
constant outer coordinate bound the dimension of the residue after the
actual rotation and time extensions. -/
theorem horizontal_triangle_two_gauge_residue_trdeg_le_one {k A : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t : IsLocalRing.ResidueField A) (ht : d₀ t ≠ 0)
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
    ∀ (u : Lˣ) (c : B) (m n : ℕ),
    (u : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ c * (u : L))) →
    (∃ c₀ : IsLocalRing.ResidueField A, ρ₁ c = i₁ c₀) →
    let r := i₂ (ρ₁ (algebraMap A[X] B X))
    let s := ρ₂ (u : L)
    ∀ (w₀ β₀ : IsLocalRing.ResidueField A) (x₀ y₀ : Fin 3 → IsLocalRing.ResidueField A)
      (β x y : Fin 3 → F),
    0 < n → 3 * n ≤ 2 * m → w₀ ≠ 0 → d₂ (r * ι w₀) = 0 →
    (∀ i, x i = r * ι (x₀ i)) → (∀ i, s ^ (2 * n) * y i = r⁻¹ * ι (y₀ i)) →
    s ^ n * β 0 = ι β₀ →
    (∀ i, β i ≠ 0) → (∑ i, x i) = 0 → (∑ i, y i) = 0 →
    (∀ i, β i ^ 2 = triangleEdgeProduct x y i) → (∑ i, (β i)⁻¹) = 0 →
    (3 * n = 2 * m → (∑ i, d₂ (x i) * d₂ (y i)) = 0) →
    (∀ i, d₂ (d₂ (x i)) = if 3 * n = 2 * m then triangleNewtonForce β x i else 0) →
    (∀ i, d₂ (d₂ (y i)) = if 3 * n = 2 * m then triangleNewtonForce β y i else 0) →
    (3 * n < 2 * m → ∃ i, d₂ (x i) ≠ 0) →
    Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  intro B L K F ρ₁ ρ₂ j₁ j₂ i₁ i₂ ι D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ u c m n hUnit hD₂ hLog
  rintro ⟨c₀, hc₀⟩ r s w₀ β₀ x₀ y₀ β x y hn hOrder hw₀ hRotation hX hY hScale
    hβ hx hy hSq hU hT hForceX hForceY hVar
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let δ : Derivation k F F := (s ^ m)⁻¹ • d₂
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
  have hRate : δ s = ι (-c₀) * s := by
    have he : δ s = (-i₂ (ρ₁ c)) * s := hLog'
    rw [he, hc₀]
    change (-i₂ (i₁ c₀)) * s = i₂ (i₁ (-c₀)) * s
    rw [map_neg, map_neg]
  have hs : s ≠ 0 := (u.map ρ₂.toMonoidHom).ne_zero
  have hGen (E : IntermediateField (derivationConstantSubfield d₂) F)
      (hE : ∀ a, ι a ∈ E) (hR : r ∈ E) (hS : s ∈ E) : E = ⊤ := by
    apply top_unique
    intro x _
    apply local_polynomial_two_residue_mem_of_generators (A := A) E.toSubfield hE hR _ x
    change ρ₂ (algebraMap B[X] L X) ∈ E
    rw [← hUnit]
    exact hS
  by_cases hCrit : 3 * n = 2 * m
  · exact critical_triangle_gauged_residue_trdeg_le_one_of_leading_force ι d₀ d₂ δ hRestrict
      t ht hDim r s hs m n hn (by omega) hAct w₀ (-c₀) β₀ hw₀ hRotation hRate x₀ y₀ β x y
      hβ hX hY hScale hx hy hSq hU (hT hCrit)
      (fun i => by simpa only [if_pos hCrit] using hForceX i)
      (fun i => by simpa only [if_pos hCrit] using hForceY i) hGen
  · refine triangle_gauged_residue_trdeg_le_one_of_time_algebraic ι d₀ d₂ δ hRestrict t ht hDim
      r s hs m hAct w₀ hw₀ hRotation ?_ hGen
    intro C G hR hConst hStable
    obtain ⟨i, hMoving⟩ := hVar (by omega)
    have hMem : x i ∈ G := by
      rw [hX]
      exact G.mul_mem hR (subset_adjoin C _ ⟨x₀ i, rfl⟩)
    exact affine_triangle_time_unit_isAlgebraic d₂ G.toSubfield hConst s (x i) (δ (x i)) m
      (by omega) (hStable _ hMem) (hAct _) hMoving (by simpa only [if_neg hCrit] using hForceX i)

end SaariVerification
