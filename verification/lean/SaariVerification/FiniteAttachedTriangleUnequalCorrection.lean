import SaariVerification.FiniteAttachedTriangleUnequalSquareClasses

/-!
The two weaker terms of the leading potential correction retain
their distinct rational square classes after multiplication by the
cube of the common maximal signed length.
-/

namespace SaariVerification

open Polynomial

/-- A ratio lying in the image field descends the square ratio of
the two radicands. -/
theorem rational_square_ratio_of_root_ratio {K F : Type*} [Field K] [Field F]
    (E : K →+* F) (a b : K) (x y : F) (hx : E a = x ^ 2) (hy : E b = y ^ 2)
    (hRatio : x / y ∈ E.fieldRange) : IsSquare (a / b) := by
  obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp hRatio
  refine ⟨r, E.injective ?_⟩
  rw [map_div₀, map_mul, hx, hy, hr, ← div_pow, pow_two]

set_option maxHeartbeats 9500000 in
/-- Two weaker squares with a common affine factor give a potential
correction that remains nonpolynomial after adding a constant multiple
of the cube of the maximal root. -/
theorem attached_triangle_affine_potential_correction_not_polynomial {K F : Type*}
    [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
    (p : F) (he : Function.Injective (aeval p : K[X] →ₐ[K] F))
    (s : K) (hs : s ≠ 0) (i j h : Fin 3) (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h)
    (A : K[X]) (hA : A ≠ 0) (hDegree : A.natDegree ≤ 1)
    (σ c : K) (hσ : σ ≠ 0) (β γ η : F) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hη : η ≠ 0) :
    let L := attachedTriangleLargeFactors s
    (aeval p (C σ * L h) = β ^ 2) →
    (aeval p (L i * A) = γ ^ 2) →
    (aeval p (L j * A) = η ^ 2) →
    ∀ Q : K[X], β ^ 3 / γ + β ^ 3 / η + algebraMap K F c * β ^ 3 ≠ aeval p Q := by
  intro L hβSq hγSq hηSq Q hEq
  let e : K[X] →ₐ[K] F := aeval p
  let j₀ := algebraMap K[X] (RatFunc K)
  let E : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom he
  let S := E.toRingHom.fieldRange
  have hMap (P : K[X]) : E (j₀ P) = e P := IsFractionRing.lift_algebraMap (K := RatFunc K) he P
  have hMem (P : K[X]) : e P ∈ S := by
    rw [← hMap]
    exact RingHom.mem_fieldRange_self _ _
  have hβMem : β ^ 2 ∈ S := hβSq ▸ hMem _
  have hγMem : γ ^ 2 ∈ S := hγSq ▸ hMem _
  have hηMem : η ^ 2 ∈ S := hηSq ▸ hMem _
  have hCoeff : algebraMap K F c ∈ S := by
    have hC := hMem (C c)
    rwa [show e (C c) = algebraMap K F c from aeval_C p c] at hC
  have hWeak (l : Fin 3) (hl : l ≠ h) (r : F) (hr : r ≠ 0)
      (hSq : e (L l * A) = r ^ 2) : β ^ 3 / r ∉ S := by
    intro hR
    have hCompute : β ^ 2 / (β ^ 3 / r) = r / β := by
      field_simp [hβ, hr]
      ring
    have hRatio : r / β ∈ S := hCompute ▸ S.div_mem hβMem hR
    have hSquare := rational_square_ratio_of_root_ratio E.toRingHom
      (j₀ (L l * A)) (j₀ (C σ * L h)) r β
      ((hMap _).trans hSq) ((hMap _).trans hβSq) hRatio
    exact attached_triangle_weak_square_ratio_not_square s hs l h hl A hA hDegree σ hσ hSquare
  have hNotRatio : (β ^ 3 / γ) / (β ^ 3 / η) ∉ S := by
    intro hR
    have hCompute : (β ^ 3 / γ) / (β ^ 3 / η) = η / γ := by
      field_simp [hβ, hγ, hη]
      ring
    have hRatio : η / γ ∈ S := hCompute ▸ hR
    have hSquare := rational_square_ratio_of_root_ratio E.toRingHom
      (j₀ (L j * A)) (j₀ (L i * A)) η γ
      ((hMap _).trans hηSq) ((hMap _).trans hγSq) hRatio
    have hA₀ : j₀ A ≠ 0 := (map_ne_zero_iff j₀ (IsFractionRing.injective K[X] (RatFunc K))).mpr hA
    rw [map_mul j₀, map_mul j₀, mul_div_mul_right _ _ hA₀] at hSquare
    exact attached_triangle_distinct_large_factor_ratio_not_square s hs j i hij.symm hSquare
  have hSix : (β ^ 3) ^ 2 = (β ^ 2) ^ 3 := by ring
  have hβSix : (β ^ 3) ^ 2 ∈ S := hSix.symm ▸ S.pow_mem hβMem 3
  exact independent_square_root_sum_not_rational_plus_root S
    (β ^ 3 / γ) (β ^ 3 / η) (algebraMap K F c * β ^ 3) (e Q)
    (hWeak i hih γ hγ hγSq) (hWeak j hjh η hη hηSq) hNotRatio
    (by rw [div_pow]; exact S.div_mem hβSix hγMem)
    (by rw [div_pow]; exact S.div_mem hβSix hηMem)
    (by rw [mul_pow]; exact S.mul_mem (S.pow_mem hCoeff 2) hβSix)
    (hMem Q) hEq

end SaariVerification
