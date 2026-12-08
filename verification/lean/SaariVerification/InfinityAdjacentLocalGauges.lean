import SaariVerification.InfinityAdjacentGaugeDimension

namespace SaariVerification

open Polynomial IntermediateField

universe u

set_option maxHeartbeats 4400000 in
/-- Affine scaled coordinates in both columns determine the time and
rotation units over the curve, including their logarithmic derivatives. -/
theorem infinity_adjacent_affine_gauge_dimension {k K F : Type u}
    [Field k] [IsAlgClosed k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (i : K →ₐ[k] F) (d₀ : Derivation k K K) (d e : Derivation k F F)
    (t : K) (ht : d₀ t ≠ 0) (hDim : Algebra.trdeg k K ≤ 1)
    (r T : F) (hr : r ≠ 0) (hT : T ≠ 0) (c b : K) (m n : ℕ) (hn : 0 < n)
    (hD : ∀ a, d a = T ^ m * e a) (hE : ∀ a, e (i a) = i (d₀ a))
    (hR : e r = i c * r) (hTime : e T = i b * T)
    (h₀ l₀ : K) (h l : F) (hh : h ≠ 0) (hl : l ≠ 0)
    (hH : h = r * T ^ n * i h₀) (hL : l = r⁻¹ * T ^ n * i l₀)
    (hAffineH : d (d h) = 0) (hAffineL : d (d l) = 0)
    (hGen : let C := derivationConstantSubfield d
      ∀ E : IntermediateField C F, (∀ a, i a ∈ E) → r ∈ E → T ∈ E → E = ⊤) :
    Algebra.trdeg (derivationConstantSubfield d) F ≤ 1 := by
  have hI : e r⁻¹ = i (-c) * r⁻¹ := by
    rw [e.leibniz_inv, hR, map_neg, smul_eq_mul]
    field_simp [hr]
    ring
  have hP : e (T ^ n) = (n : F) * i b * T ^ n := by
    rw [e.leibniz_pow, hTime, nsmul_eq_mul, smul_eq_mul]
    have hPow : T ^ n = T ^ (n - 1) * T := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    linear_combination (n : F) * i b * (-hPow)
  have hVelocity (q : F) (v a : K) (hq : e q = i v * q) :
      d (q * T ^ n * i a) = q * T ^ (m + n) * i (d₀ a + (v + (n : K) * b) * a) := by
    rw [hD, e.leibniz, e.leibniz, hq, hP, hE, pow_add]
    simp only [map_add, map_mul, map_natCast, smul_eq_mul]
    ring
  apply infinity_adjacent_gauged_residue_trdeg_le_one i d₀ d t ht hDim r T hr hT m n hn h l hh hl
    h₀ (d₀ h₀ + (c + (n : K) * b) * h₀) l₀ (d₀ l₀ + (-c + (n : K) * b) * l₀) hH hL
  · rw [hH, hVelocity r c h₀ hR]
  · rw [hL, hVelocity r⁻¹ (-c) l₀ hI]
  · exact hAffineH
  · exact hAffineL
  · exact hGen

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 8300000 in
/-- The affine dimension bound applies to the exact local rotation and
horizontal time extensions of the scaled four-pole position. -/
theorem infinity_adjacent_local_gauged_residue_trdeg_le_one {k A : Type u}
    [Field k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t : IsLocalRing.ResidueField A) (ht : d₀ t ≠ 0)
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1) (c b : A) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let K := IsLocalRing.ResidueField B
    let F := IsLocalRing.ResidueField L
    let ρ₀ := IsLocalRing.residue A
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
    ∀ (r₁ : Bˣ) (u : Lˣ) (m n : ℕ), 0 < n →
    (r₁ : B) = algebraMap A[X] B X → (u : L) = algebraMap B[X] L X →
    D₁ (r₁ : B) = j₁ c * (r₁ : B) →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ (j₁ b) * (u : L))) →
    let r := i₂ (ρ₁ (r₁ : B))
    let s := ρ₂ (u : L)
    ∀ (h₀ l₀ : A) (h l : F), h ≠ 0 → l ≠ 0 →
    h = r * s ^ n * ι (ρ₀ h₀) → l = r⁻¹ * s ^ n * ι (ρ₀ l₀) →
    d₂ (d₂ h) = 0 → d₂ (d₂ l) = 0 → Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  intro B L K F ρ₀ ρ₁ ρ₂ j₁ j₂ i₁ i₂ ι D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ r₁ u m n hn hr₁ hu hRot hD₂ hLog
    r s h₀ l₀ h l hh hl hH hL hAH hAL
  let e : Derivation k F F := (s ^ m)⁻¹ • d₂
  obtain ⟨hAct, hCoeff, hLog'⟩ := local_polynomial_horizontal_residue_derivation D₁ d₁ hd₁ D₂ d₂
    u (j₁ b) m hd₂ hD₂ hLog
  have hBase (a : IsLocalRing.ResidueField A) : d₁ (i₁ a) = i₁ (d₀ a) := by
    have he := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun x => (hD₁ x).trans (one_mul _).symm) a
    simpa only [map_one, one_mul] using he
  have hRestrict (a : IsLocalRing.ResidueField A) : e (ι a) = ι (d₀ a) := by
    change e (i₂ (i₁ a)) = i₂ (i₁ (d₀ a))
    rw [show e (i₂ (i₁ a)) = i₂ (d₁ (i₁ a)) from hCoeff (i₁ a), hBase]
  have hR : e r = ι (ρ₀ c) * r := by
    change e (i₂ (ρ₁ (r₁ : B))) = i₂ (ρ₁ (j₁ c)) * i₂ (ρ₁ (r₁ : B))
    rw [show e (i₂ (ρ₁ (r₁ : B))) = i₂ (d₁ (ρ₁ (r₁ : B))) from hCoeff _, hd₁, hRot, map_mul, map_mul]
  have hS : e s = ι (-ρ₀ b) * s := by
    have he : e s = (-i₂ (ρ₁ (j₁ b))) * s := hLog'
    rw [he, map_neg]
    rfl
  have hr₀ : r ≠ 0 := (map_ne_zero_iff i₂ i₂.injective).mpr (r₁.map ρ₁.toMonoidHom).ne_zero
  have hs : s ≠ 0 := (u.map ρ₂.toMonoidHom).ne_zero
  refine infinity_adjacent_affine_gauge_dimension ι d₀ d₂ e t ht hDim r s hr₀ hs (ρ₀ c) (-ρ₀ b) m n hn
    hAct hRestrict hR hS (ρ₀ h₀) (ρ₀ l₀) h l hh hl hH hL hAH hAL ?_
  intro C M hM hRMem hSMem
  apply top_unique
  intro v _
  apply local_polynomial_two_residue_mem_of_generators (A := A) M.toSubfield hM ?_ ?_ v
  · rw [← hr₁]
    exact hRMem
  · change ρ₂ (algebraMap B[X] L X) ∈ M
    rw [← hu]
    exact hSMem

end SaariVerification
