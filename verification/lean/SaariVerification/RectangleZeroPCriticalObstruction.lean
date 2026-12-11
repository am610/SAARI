import SaariVerification.RectangleZeroPRatioDegree
import SaariVerification.RectangleZeroPRatioEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Six times the coefficients of a cubic, from its values at 0, 1, 2, 3.
The formulas use ring operations alone. -/
def scaledCubicCoefficients (y₀ y₁ y₂ y₃ : R) : Fin 4 → R :=
  let c₃ := y₃ - 3 * y₂ + 3 * y₁ - y₀
  let c₂ := 3 * (y₂ - 2 * y₁ + y₀) - 3 * c₃
  let c₁ := 6 * (y₁ - y₀) - c₂ - c₃
  ![6 * y₀, c₁, c₂, c₃]

private theorem cubic_eval_eq (p : R[X]) (hp : p.natDegree ≤ 3) (z : R) :
    p.eval z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 + p.coeff 3 * z ^ 3 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [Finset.sum_range_succ]

private theorem scaledCubicCoefficients_eval (p : R[X]) (hp : p.natDegree ≤ 3) (i : Fin 4) :
    scaledCubicCoefficients (p.eval 0) (p.eval 1) (p.eval 2) (p.eval 3) i = 6 * p.coeff i := by
  simp_rw [cubic_eval_eq p hp]
  fin_cases i <;> simp [scaledCubicCoefficients] <;> ring

/-- For a quadratic and cubic, eliminate the squared velocity with
two steps of pseudo-division followed by the linear remainder test. -/
def quadraticCubicObstruction (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : R) : R :=
  let W := a₂ * b₂ - a₁ * b₃
  let L := a₂ ^ 2 * b₁ - a₂ * b₃ * a₀ - W * a₁
  let M := a₂ ^ 2 * b₀ - W * a₀
  a₂ * M ^ 2 - a₁ * M * L + a₀ * L ^ 2

private theorem quadraticCubicObstruction_zero (a₀ a₁ a₂ b₀ b₁ b₂ b₃ z : R)
    (hP : a₀ + a₁ * z + a₂ * z ^ 2 = 0) (hQ : b₀ + b₁ * z + b₂ * z ^ 2 + b₃ * z ^ 3 = 0) :
    quadraticCubicObstruction a₀ a₁ a₂ b₀ b₁ b₂ b₃ = 0 := by
  let W := a₂ * b₂ - a₁ * b₃
  let L := a₂ ^ 2 * b₁ - a₂ * b₃ * a₀ - W * a₁
  let M := a₂ ^ 2 * b₀ - W * a₀
  have hLin : L * z + M = 0 := by
    dsimp only [L, M, W]
    linear_combination a₂ ^ 2 * hQ - (a₂ * b₃ * z + (a₂ * b₂ - a₁ * b₃)) * hP
  change a₂ * M ^ 2 - a₁ * M * L + a₀ * L ^ 2 = 0
  linear_combination L ^ 2 * hP + (a₂ * (M - L * z) - a₁ * L) * hLin

def zeroPCriticalObstructionAt (u r : R) : R :=
  let v (n : ℕ) (x : R) := zeroPRatioEvenRemainderAt u r x n
  let a := scaledCubicCoefficients (v 6 0) (v 6 1) (v 6 2) (v 6 3)
  let b := scaledCubicCoefficients (v 8 0) (v 8 1) (v 8 2) (v 8 3)
  quadraticCubicObstruction (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (b 3)

noncomputable def zeroPRatioEvaluation (u r : R) : RectangleVelocityRatioRing →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) u) r

private theorem zeroPRatioEvenRemainderAt_eq_eval (u r x : R) (n : ℕ) :
    zeroPRatioEvenRemainderAt u r x n = ((zeroPRatioEvenRemainder n).map (zeroPRatioEvaluation u r)).eval x := by
  rw [eval_map]
  exact (zeroPRatioEvenRemainder_evaluate u r x n).symm

theorem zeroPRatioEvenRemainderAt_map (f : R →+* S) (u r x : R) (n : ℕ) :
    f (zeroPRatioEvenRemainderAt u r x n) = zeroPRatioEvenRemainderAt (f u) (f r) (f x) n := by
  simp only [zeroPRatioEvenRemainderAt_eq_eval, eval_map, hom_eval₂]
  congr 1
  apply RingHom.ext
  intro p
  change f (p.eval₂ (eval₂RingHom (Int.castRingHom R) u) r) = _
  rw [hom_eval₂]
  congr 1
  apply RingHom.ext
  intro q
  change f (q.eval₂ (Int.castRingHom R) u) = _
  rw [hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem zeroPCriticalObstructionAt_map (f : R →+* S) (u r : R) :
    f (zeroPCriticalObstructionAt u r) = zeroPCriticalObstructionAt (f u) (f r) := by
  have h (v₀ v₁ v₂ v₃ : R) (i : Fin 4) : f (scaledCubicCoefficients v₀ v₁ v₂ v₃ i) =
      scaledCubicCoefficients (f v₀) (f v₁) (f v₂) (f v₃) i := by
    fin_cases i <;> simp [scaledCubicCoefficients, map_ofNat]
  simp only [zeroPCriticalObstructionAt, quadraticCubicObstruction, map_add, map_sub, map_mul, map_pow,
    zeroPRatioEvenRemainderAt_map, h, map_zero, map_one, map_ofNat]

/-- The critical obstruction vanishes at any common state of the two
evaluated recurrence tests. -/
theorem zeroPCriticalObstructionAt_zero (u r x : R)
    (h₆ : zeroPRatioEvenRemainderAt u r x 6 = 0) (h₈ : zeroPRatioEvenRemainderAt u r x 8 = 0) :
    zeroPCriticalObstructionAt u r = 0 := by
  let f := zeroPRatioEvaluation u r
  let P := (zeroPRatioEvenRemainder 6).map f
  let Q := (zeroPRatioEvenRemainder 8).map f
  have hP : P.natDegree ≤ 2 := natDegree_map_le.trans (zeroPRatioEvenRemainder_degree_le 6 (by decide))
  have hQ : Q.natDegree ≤ 3 := natDegree_map_le.trans (zeroPRatioEvenRemainder_degree_le 8 (by decide))
  have hp : P.eval x = 0 := (zeroPRatioEvenRemainderAt_eq_eval u r x 6).symm.trans h₆
  have hq : Q.eval x = 0 := (zeroPRatioEvenRemainderAt_eq_eval u r x 8).symm.trans h₈
  have hP₃ : P.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by decide))
  rw [cubic_eval_eq P (hP.trans (by decide)), hP₃, zero_mul, add_zero] at hp
  rw [cubic_eval_eq Q hQ] at hq
  simp only [zeroPCriticalObstructionAt, zeroPRatioEvenRemainderAt_eq_eval]
  change quadraticCubicObstruction
    (scaledCubicCoefficients (P.eval 0) (P.eval 1) (P.eval 2) (P.eval 3) 0)
    (scaledCubicCoefficients (P.eval 0) (P.eval 1) (P.eval 2) (P.eval 3) 1)
    (scaledCubicCoefficients (P.eval 0) (P.eval 1) (P.eval 2) (P.eval 3) 2)
    (scaledCubicCoefficients (Q.eval 0) (Q.eval 1) (Q.eval 2) (Q.eval 3) 0)
    (scaledCubicCoefficients (Q.eval 0) (Q.eval 1) (Q.eval 2) (Q.eval 3) 1)
    (scaledCubicCoefficients (Q.eval 0) (Q.eval 1) (Q.eval 2) (Q.eval 3) 2)
    (scaledCubicCoefficients (Q.eval 0) (Q.eval 1) (Q.eval 2) (Q.eval 3) 3) = 0
  simp only [scaledCubicCoefficients_eval P (hP.trans (by decide)), scaledCubicCoefficients_eval Q hQ]
  apply quadraticCubicObstruction_zero _ _ _ _ _ _ _ x
  · change 6 * P.coeff 0 + 6 * P.coeff 1 * x + 6 * P.coeff 2 * x ^ 2 = 0
    linear_combination 6 * hp
  · change 6 * Q.coeff 0 + 6 * Q.coeff 1 * x + 6 * Q.coeff 2 * x ^ 2 + 6 * Q.coeff 3 * x ^ 3 = 0
    linear_combination 6 * hq

end SaariVerification.NewtonianTrajectory.RectangleCertificate
