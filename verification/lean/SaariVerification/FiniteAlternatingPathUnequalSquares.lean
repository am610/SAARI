import SaariVerification.FiniteAlternatingPathOrders

/-!
When two path lengths have equal signed leading squares, their affine
divided components determine the shape of the common square.
-/

namespace SaariVerification

/-- At an adjacent maximal pair, the common square is proportional
to the varying affine end separation. -/
theorem alternating_path_adjacent_affine_square {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p h a b : F) (hMove : D p ≠ 0) (ha : a ≠ 0)
    (hp : D (D p) = 0) (hh : D h = 0) (haff : D (D a) = 0) (hb : D (D b) = 0)
    (hCommon : p * a = h * b) :
    ∃ scale : F, scale ≠ 0 ∧ D scale = 0 ∧ p * a = scale * p := by
  have hDiff := congrArg (fun x => D (D x)) hCommon
  dsimp only at hDiff
  simp only [D.leibniz, smul_eq_mul, map_add, hp, hh, haff, hb, D.map_zero, mul_zero, zero_mul,
    zero_add, add_zero] at hDiff
  have hTwice : (2 : F) * D p * D a = 0 := by linear_combination hDiff
  have hDa : D a = 0 := (mul_eq_zero.mp hTwice).resolve_left (mul_ne_zero (by norm_num) hMove)
  exact ⟨a, ha, hDa, mul_comm p a⟩

/-- At two maximal ends, the common square is proportional to the
product of the two distinct affine end separations. -/
theorem alternating_path_ends_affine_square {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q a c : F) (hMove : D p ≠ 0) (ha : a ≠ 0)
    (hp : D (D p) = 0) (hShift : D (q - p) = 0) (hGap : q - p ≠ 0)
    (haff : D (D a) = 0) (hcff : D (D c) = 0) (hCommon : p * a = q * c) :
    ∃ scale : F, scale ≠ 0 ∧ D scale = 0 ∧ p * a = scale * (p * q) := by
  have hDq : D q = D p := by
    rw [map_sub] at hShift
    exact sub_eq_zero.mp hShift
  have hq : D (D q) = 0 := hDq.symm ▸ hp
  have hSecond := congrArg (fun x => D (D x)) hCommon
  dsimp only at hSecond
  simp only [D.leibniz, smul_eq_mul, map_add, hp, hq, haff, hcff, mul_zero, zero_add, add_zero]
    at hSecond
  rw [hDq] at hSecond
  have hDiff : (2 : F) * D p * (D a - D c) = 0 := by linear_combination hSecond
  have hDac : D a = D c := sub_eq_zero.mp
    ((mul_eq_zero.mp hDiff).resolve_left (mul_ne_zero (by norm_num) hMove))
  have hFirst := congrArg D hCommon
  simp only [D.leibniz, smul_eq_mul, hDq, ← hDac] at hFirst
  have hLinear : D p * (a - c) = (q - p) * D a := by linear_combination hFirst
  have hProduct : q * (a - c) = (q - p) * a := by linear_combination hCommon
  have haq : D p * a = q * D a := by
    apply mul_left_cancel₀ hGap
    linear_combination q * hLinear - D p * hProduct
  let scale := D a / D p
  have hscale : D scale = 0 := by
    simp only [scale, D.leibniz_div, smul_eq_mul, hp, haff, mul_zero, sub_zero, zero_mul]
  have he : a = q * scale := by
    apply mul_left_cancel₀ hMove
    calc
      D p * a = q * D a := haq
      _ = q * (scale * D p) := by
        rw [show scale * D p = D a from div_mul_cancel₀ _ hMove]
      _ = D p * (q * scale) := by ring
  have hscalene : scale ≠ 0 := by
    intro hz
    exact ha (by rw [he, hz, mul_zero])
  exact ⟨scale, hscalene, hscale, by rw [he]; ring⟩

end SaariVerification
