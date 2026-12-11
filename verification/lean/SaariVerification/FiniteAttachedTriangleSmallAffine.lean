import SaariVerification.FiniteAttachedTriangleTripleSquare
import SaariVerification.FiniteAttachedTriangleDelayed
import SaariVerification.FiniteAttachedTriangleUnequalCorrection

namespace SaariVerification

open Polynomial

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 10500000 in
/-- Three signed reciprocals with affine divided coordinates and
the three distinct large roots of an attached triangle cannot cancel. -/
theorem attached_triangle_three_affine_reciprocals_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q A B : F) (hMove : D p ≠ 0) (hP : D (D p) = 0)
    (hSum : D (p + q) = 0) (hSumNe : p + q ≠ 0)
    (hA : D (D A) = 0) (hB : D (D B) = 0)
    (u : Fin 3 → F) (hu : ∀ i, u i ≠ 0)
    (hSq₀ : u 0 ^ 2 = p * A) (hSq₁ : u 1 ^ 2 = q * B)
    (hSq₂ : u 2 ^ 2 = (q - p) * (B - A)) (hPot : (u 0)⁻¹ + (u 1)⁻¹ + (u 2)⁻¹ = 0) :
    False := by
  let δ : Derivation k F F := (D p)⁻¹ • D
  obtain ⟨hp, hIter⟩ := affine_residue_derivation_normalization D p hMove hP
  change δ p = 1 at hp
  have hAffine (x : F) (hx : D (D x) = 0) : δ (δ x) = 0 := by
    have he := hIter 2 x
    change δ (δ x) = (D p)⁻¹ ^ 2 * D (D x) at he
    rw [he, hx, mul_zero]
  let K := derivationConstantSubfield δ
  let sum : K := ⟨p + q, by
    change (D p)⁻¹ * D (p + q) = 0
    rw [hSum, mul_zero]⟩
  have hs : sum ≠ 0 := fun he => hSumNe (congrArg (fun x : K => (x : F)) he)
  let L := attachedTriangleLargeFactors sum
  let e : K[X] →ₐ[K] F := aeval p
  have hInj := aeval_injective_over_derivation_constants δ p hp
  obtain ⟨A₀, hA₀Deg, hEvalA⟩ := affine_polynomial_of_derivation_twice_zero δ p A hp (hAffine _ hA)
  obtain ⟨A₁, hA₁Deg, hEvalB⟩ := affine_polynomial_of_derivation_twice_zero δ p B hp (hAffine _ hB)
  let a : Fin 3 → K[X] := ![A₀, A₁, A₁ - A₀]
  let P (i : Fin 3) := L i * a i
  have hL₀ : e (L 0) = p := aeval_X p
  have hL₁ : e (L 1) = q := by
    change e (C sum - X) = q
    rw [map_sub, aeval_C, aeval_X]
    change p + q - p = q
    ring
  have hL₂ : e (L 2) = q - p := by
    change e (C sum - 2 * X) = q - p
    rw [map_sub, map_mul, map_ofNat, aeval_C, aeval_X]
    change p + q - 2 * p = q - p
    ring
  have hPoly (i : Fin 3) : e (P i) = u i ^ 2 := by
    fin_cases i
    · change e (L 0 * A₀) = u 0 ^ 2
      rw [map_mul, hL₀, hEvalA, hSq₀]
    · change e (L 1 * A₁) = u 1 ^ 2
      rw [map_mul, hL₁, hEvalB, hSq₁]
    · change e (L 2 * (A₁ - A₀)) = u 2 ^ 2
      rw [map_mul, hL₂, map_sub, hEvalA, hEvalB, hSq₂]
  have ha (i : Fin 3) : a i ≠ 0 := by
    intro he
    have h := hPoly i
    change e (L i * a i) = u i ^ 2 at h
    rw [he, mul_zero, map_zero] at h
    exact (pow_ne_zero _ (hu i)) h.symm
  have haDeg (i : Fin 3) : (a i).natDegree ≤ 1 := by
    fin_cases i
    · exact hA₀Deg
    · exact hA₁Deg
    · exact (natDegree_sub_le _ _).trans (max_le hA₁Deg hA₀Deg)
  let j := algebraMap K[X] (RatFunc K)
  let E : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom hInj
  let S := E.toRingHom.fieldRange
  have hE (Q : K[X]) : E (j Q) = e Q := IsFractionRing.lift_algebraMap (K := RatFunc K) hInj Q
  have hInvSq (i : Fin 3) : (u i)⁻¹ ^ 2 ∈ S := by
    rw [inv_pow, ← hPoly i, ← hE]
    exact S.inv_mem (RingHom.mem_fieldRange_self _ _)
  obtain ⟨hRatio₀, hRatio₁⟩ := three_signed_square_classes S (u 0)⁻¹ (u 1)⁻¹ (u 2)⁻¹
    (inv_ne_zero (hu 2)) (hInvSq 0) (hInvSq 1) (hInvSq 2) hPot
  have hBase (i : Fin 3) : (u i)⁻¹ / (u 2)⁻¹ ∈ S := by
    fin_cases i
    · exact hRatio₀
    · exact hRatio₁
    · change (u 2)⁻¹ / (u 2)⁻¹ ∈ S
      rw [div_self (inv_ne_zero (hu 2))]
      exact S.one_mem
  have hRatio (i l : Fin 3) : u i / u l ∈ S := by
    have he : ((u l)⁻¹ / (u 2)⁻¹) / ((u i)⁻¹ / (u 2)⁻¹) = u i / u l := by
      rw [inv_div_inv, inv_div_inv]
      field_simp [hu i, hu l, hu 2]
      ring
    exact he ▸ S.div_mem (hBase l) (hBase i)
  have hSquare (i l : Fin 3) : IsSquare (j (P i) / j (P l)) :=
    rational_square_ratio_of_root_ratio E.toRingHom (j (P i)) (j (P l)) (u i) (u l)
      ((hE _).trans (hPoly i)) ((hE _).trans (hPoly l)) (hRatio i l)
  have hPne (i : Fin 3) : P i ≠ 0 := mul_ne_zero (attached_triangle_large_factor_ne_zero sum i) (ha i)
  have hParity (i l : Fin 3) (x : K) : (P i).rootMultiplicity x % 2 = (P l).rootMultiplicity x % 2 :=
    root_multiplicity_parity_of_rational_square_ratio (P i) (P l) (hPne i) (hPne l) x (hSquare i l)
  choose scale hScale hFactors using attached_triangle_three_affine_square_shape sum hs a ha haDeg hParity
  apply attached_triangle_affine_distinct_poles_false δ p hp sum hs u hu 0 scale
  · intro i
    rw [← hPoly i]
    change e (L i * a i) = _
    rw [hFactors i, map_mul, map_mul, aeval_C]
    change e (L i) * (algebraMap K F (scale i) * e (L i)) = _
    ring
  · simpa only [map_zero, add_zero] using hPot

end SaariVerification
