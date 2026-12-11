import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

/-- Two independent centered pairings determine every entry of a
centered three-body column, by a two-by-two linear solve. -/
theorem triangle_centered_pairing_solve {K : Type*} [Field K]
    (x y f : Fin 3 → K) (hx : ∑ i, x i = 0) (b c : K)
    (hb : (∑ i, x i * y i) = b) (hc : (∑ i, x i * f i) = c) :
    let u := y 0 - y 2
    let v := y 1 - y 2
    let w := f 0 - f 2
    let z := f 1 - f 2
    let d := u * z - v * w
    d ≠ 0 →
      x 0 = (b * z - v * c) / d ∧ x 1 = (u * c - b * w) / d ∧ x 2 = -x 0 - x 1 := by
  intro u v w z d hd
  rw [Fin.sum_univ_three] at hx hb hc
  have hx₂ : x 2 = -x 0 - x 1 := by linear_combination hx
  rw [hx₂] at hb hc
  have hab : u * x 0 + v * x 1 = b := by
    dsimp only [u, v]
    linear_combination hb
  have hac : w * x 0 + z * x 1 = c := by
    dsimp only [w, z]
    linear_combination hc
  refine ⟨(eq_div_iff hd).mpr ?_, (eq_div_iff hd).mpr ?_, hx₂⟩
  · dsimp only [d]; linear_combination z * hab - v * hac
  · dsimp only [d]; linear_combination u * hac - w * hab

end SaariVerification
