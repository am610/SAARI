import SaariVerification.FiniteTriangleConicRatios

namespace SaariVerification.TriangleCoefficient

open LocalizedRatio

/-- The canonical field scalars with the unused tail set to zero. -/
def fieldScalarsThroughSeven (K : Type*) [Field K] : TriangleJetScalars K :=
  let S := TriangleJetScalars.ofField K
  { S with
    plus := fun n => if n < 8 then S.plus n else 0
    minus := fun n => if n < 8 then S.minus n else 0 }

theorem fieldScalarsThroughSeven_agrees (K : Type*) [Field K] :
    TriangleJetScalars.AgreeThrough 7 (fieldScalarsThroughSeven K) (TriangleJetScalars.ofField K) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro n _ h
    simp only [fieldScalarsThroughSeven, if_pos (by omega : n < 8)]
  · intro n _ h
    simp only [fieldScalarsThroughSeven, if_pos (by omega : n < 8)]

theorem scalars_conicRatios_eq {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (x y z : Fin 3 → LocalizedRatio R) (q : LocalizedRatio R) :
    scalars (fun i => evaluate f (conicRatios x y z q i)) = fieldScalarsThroughSeven K := by
  let V := conicRatios x y z q
  have hp (e : Fin 8) : evaluate f (V (.plus e)) = (TriangleJetScalars.ofField K).plus e := by
    change evaluate f
      (if (e : ℕ) = 0 ∨ (e : ℕ) = 2 then 0 else ⟨4, ((e : ℕ) : R) * (((e : ℕ) : R) - 2)⟩) =
      4 / (((e : ℕ) : K) * (((e : ℕ) : K) - 2))
    split_ifs with he
    · rcases he with he | he
      · rw [he, Nat.cast_zero, zero_mul, div_zero]
        simpa only [Nat.cast_zero] using evaluate_natCast f 0
      · rw [he, Nat.cast_ofNat, sub_self, mul_zero, div_zero]
        simpa only [Nat.cast_zero] using evaluate_natCast f 0
    · simp only [evaluate, map_mul, map_sub, map_natCast, map_ofNat]
  have hm (e : Fin 8) : evaluate f (V (.minus e)) = (TriangleJetScalars.ofField K).minus e := by
    change evaluate f (if (e : ℕ) = 0 then 0 else ⟨4, (((e : ℕ) : R) + 2) * ((e : ℕ) : R)⟩) =
      4 / ((((e : ℕ) : K) + 2) * ((e : ℕ) : K))
    split_ifs with he
    · rw [he, Nat.cast_zero, mul_zero, div_zero]
      simpa only [Nat.cast_zero] using evaluate_natCast f 0
    · simp only [evaluate, map_mul, map_add, map_natCast, map_ofNat]
  have hPlus : (scalars (fun i => evaluate f (V i))).plus = (fieldScalarsThroughSeven K).plus := by
    funext n
    by_cases h : n < 8
    · simpa only [scalars, fieldScalarsThroughSeven, dif_pos h, if_pos h] using hp ⟨n, h⟩
    · simp only [scalars, fieldScalarsThroughSeven, dif_neg h, if_neg h]
  have hMinus : (scalars (fun i => evaluate f (V i))).minus = (fieldScalarsThroughSeven K).minus := by
    funext n
    by_cases h : n < 8
    · simpa only [scalars, fieldScalarsThroughSeven, dif_pos h, if_pos h] using hm ⟨n, h⟩
    · simp only [scalars, fieldScalarsThroughSeven, dif_neg h, if_neg h]
  have h (a b : ℕ) : evaluate f (⟨(a : R), (b : R)⟩ : LocalizedRatio R) = (a : K) / (b : K) := by
    simp only [evaluate, map_natCast]
  change TriangleJetScalars.mk (evaluate f (V .half)) (evaluate f (V .third))
    (evaluate f (V .quarter)) (evaluate f (V .threeEighths))
    (scalars (fun i => evaluate f (V i))).plus (scalars (fun i => evaluate f (V i))).minus = _
  rw [hPlus, hMinus]
  have h₂ : evaluate f (V .half) = (1 : K) / 2 := by simpa only [Nat.cast_one, Nat.cast_ofNat] using h 1 2
  have h₃ : evaluate f (V .third) = (1 : K) / 3 := by simpa only [Nat.cast_one, Nat.cast_ofNat] using h 1 3
  have h₄ : evaluate f (V .quarter) = (1 : K) / 4 := by simpa only [Nat.cast_one, Nat.cast_ofNat] using h 1 4
  have h₈ : evaluate f (V .threeEighths) = (3 : K) / 8 := by simpa only [Nat.cast_ofNat] using h 3 8
  rw [h₂, h₃, h₄, h₈]
  rfl

end SaariVerification.TriangleCoefficient
