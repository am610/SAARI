import SaariVerification.InfinityAdjacentForceResidue

namespace SaariVerification

open Polynomial

set_option maxHeartbeats 7300000 in
/-- With the varying large coordinate as the affine parameter, the
high-order force equation makes the other large coordinate and the
paired divided small coordinate constant. -/
theorem infinity_adjacent_moving_residue_constants {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (h l a β : F) (hh : D h = 1) (hβ : β ≠ 0)
    (hℓ : D (D l) = 0) (ha : D (D a) = 0) (hl : l ≠ 0)
    (hSquare : β ^ 2 = h * a)
    (U ε : derivationConstantSubfield D) (hU : U ≠ 0)
    (hForce : (-2 * (U : F)) * D (D (D (β ^ 3))) * β ^ 5 = (ε : F) *
      (4 * D (h * l) * β ^ 2 - 3 * (h * l) * D (β ^ 2))) :
    ε ≠ 0 ∧ D l = 0 ∧ D a = 0 ∧ a ≠ 0 := by
  let S := derivationConstantSubfield D
  let f : S[X] →ₐ[S] F := aeval h
  have ha₀ : a ≠ 0 := right_ne_zero_of_mul (hSquare ▸ pow_ne_zero _ hβ)
  have hAffine (v : F) (hv : D (D v) = 0) : ∃ p : S[X], p.natDegree ≤ 1 ∧ f p = v := by
    let slope : S := ⟨D v, hv⟩
    let intercept : S := ⟨v - D v * h, by
      change D (v - D v * h) = 0
      rw [map_sub D, D.leibniz, hv, hh, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, add_zero, sub_self]⟩
    refine ⟨C slope * X + C intercept, natDegree_add_le_of_degree_le ?_ ?_, ?_⟩
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le slope 1
    · rw [natDegree_C]
      decide
    · change aeval h (C slope * X + C intercept) = _
      rw [map_add, map_mul, aeval_C, aeval_X, aeval_C]
      change D v * h + (v - D v * h) = v
      ring
  obtain ⟨p, hP, hp⟩ := hAffine a ha
  obtain ⟨q, hQ, hq⟩ := hAffine l hℓ
  have hp₀ : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact ha₀ hp.symm
  have hq₀ : q ≠ 0 := by
    intro he
    rw [he, map_zero] at hq
    exact hl hq.symm
  let B := X * p
  let T := X * q
  have hBN : B.natDegree = 1 + p.natDegree := by
    dsimp only [B]
    rw [natDegree_mul X_ne_zero hp₀, natDegree_X]
  have hTN : T.natDegree = 1 + q.natDegree := by
    dsimp only [T]
    rw [natDegree_mul X_ne_zero hq₀, natDegree_X]
  have hBβ : f B = β ^ 2 := by
    rw [hSquare]
    change aeval h (X * p) = _
    rw [map_mul, aeval_X]
    exact congrArg (h * ·) hp
  have hTℓ : f T = h * l := by
    change aeval h (X * q) = _
    rw [map_mul, aeval_X]
    exact congrArg (h * ·) hq
  obtain ⟨hBd, hε, hTd⟩ := infinity_adjacent_force_residue_degrees D h β hh B T U ε hU hBβ
    (by omega) (by omega) (by omega) (by exact hTℓ.symm ▸ hForce)
  have hpD : p.natDegree = 0 := by omega
  have hqD : q.natDegree = 0 := by omega
  refine ⟨hε, ?_, ?_, ha₀⟩
  · rw [← hq, eq_C_of_natDegree_eq_zero hqD]
    change D (aeval h (C (q.coeff 0))) = 0
    rw [aeval_C]
    exact (q.coeff 0).property
  · rw [← hp, eq_C_of_natDegree_eq_zero hpD]
    change D (aeval h (C (p.coeff 0))) = 0
    rw [aeval_C]
    exact (p.coeff 0).property

end SaariVerification
