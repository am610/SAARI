import SaariVerification.PolynomialSylvesterDeterminant
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

namespace SaariVerification.RectangleCertificates

open Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

private def quadratic (A B C₀ : R) : R[X] := C A * X ^ 2 + C B * X + C C₀

private def quadraticPseudoStep (A B C₀ : R) (p : R[X]) (k : ℕ) : R[X] :=
  C A * p - monomial k (p.coeff (k + 2)) * quadratic A B C₀

/-- Fixed pseudodivision by a quadratic, starting at degree `steps + 1`.
Every step is a coefficient-ring operation, even at specializations
where the leading coefficient is zero. -/
def quadraticPseudoRemainder (A B C₀ : R) : ℕ → R[X] → R[X]
  | 0, p => p
  | k + 1, p => quadraticPseudoRemainder A B C₀ k (quadraticPseudoStep A B C₀ p k)

theorem quadraticPseudoRemainder_map {S : Type*} [CommRing S] (f : R →+* S)
    (A B C₀ : R) (steps : ℕ) (p : R[X]) :
    (quadraticPseudoRemainder A B C₀ steps p).map f =
      quadraticPseudoRemainder (f A) (f B) (f C₀) steps (p.map f) := by
  induction steps generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [quadraticPseudoRemainder, ih, quadraticPseudoRemainder]
    simp only [quadraticPseudoStep, quadratic, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_monomial, coeff_map]

private theorem quadraticPseudoStep_degree (A B C₀ : R) (p : R[X]) (k : ℕ)
    (hp : p.natDegree ≤ k + 2) : (quadraticPseudoStep A B C₀ p k).natDegree ≤ k + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j = k + 2
  · subst j
    rw [quadraticPseudoStep, coeff_sub, coeff_C_mul, show k + 2 = 2 + k by omega,
      coeff_monomial_mul]
    simp only [quadratic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    ring
  · have hj' : k + 2 < j := by omega
    have hq : (quadratic A B C₀).coeff (j - k) = 0 := by
      have h₀ : j - k ≠ 0 := by omega
      have h₁ : j - k ≠ 1 := by omega
      have h₂ : j - k ≠ 2 := by omega
      simp only [quadratic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        h₀, h₁, h₂, if_false, add_zero]
    have hMon : (monomial k (p.coeff (k + 2)) * quadratic A B C₀).coeff j = 0 := by
      simpa only [Nat.sub_add_cancel (show k ≤ j by omega), hq, mul_zero] using
        coeff_monomial_mul (quadratic A B C₀) k (j - k) (p.coeff (k + 2))
    rw [quadraticPseudoStep, coeff_sub, coeff_C_mul, hMon,
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj'), mul_zero, sub_self]

theorem quadraticPseudoRemainder_degree (A B C₀ : R) (p : R[X]) (steps : ℕ)
    (hp : p.natDegree ≤ steps + 1) : (quadraticPseudoRemainder A B C₀ steps p).natDegree ≤ 1 := by
  induction steps generalizing p with
  | zero => exact hp
  | succ k ih =>
    rw [quadraticPseudoRemainder]
    exact ih _ (quadraticPseudoStep_degree A B C₀ p k hp)

private theorem quadraticPseudoRemainder_eval₂_at_root {S : Type*} [CommRing S] (f : R →+* S)
    (A B C₀ : R) (p : R[X]) (steps : ℕ) (t : S)
    (ht : f A * t ^ 2 + f B * t + f C₀ = 0) :
    (quadraticPseudoRemainder A B C₀ steps p).eval₂ f t = (f A) ^ steps * p.eval₂ f t := by
  induction steps generalizing p with
  | zero => simp [quadraticPseudoRemainder]
  | succ k ih =>
    rw [quadraticPseudoRemainder, ih, pow_succ (f A) k]
    simp only [quadraticPseudoStep, quadratic, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
      eval₂_C, eval₂_X, ht, mul_zero, sub_zero, mul_assoc]

/-- The quadratic obstruction used at a root of the critical parameter
factor after the resultant in the remaining squared velocity. -/
def quadraticRemainderObstruction (A B C₀ : R) (p : R[X]) (steps : ℕ) : R :=
  let r := quadraticPseudoRemainder A B C₀ steps p
  let L := r.coeff 1
  let M := r.coeff 0
  C₀ * L ^ 2 - B * L * M + A * M ^ 2

theorem quadraticRemainderObstruction_map {S : Type*} [CommRing S] (f : R →+* S)
    (A B C₀ : R) (p : R[X]) (steps : ℕ) :
    f (quadraticRemainderObstruction A B C₀ p steps) =
      quadraticRemainderObstruction (f A) (f B) (f C₀) (p.map f) steps := by
  simp only [quadraticRemainderObstruction, map_add, map_sub, map_mul, map_pow,
    ← quadraticPseudoRemainder_map, coeff_map]

/-- When the ratio quadratic and the first resultant share a root,
the specialized final obstruction must vanish. -/
theorem quadraticRemainderObstruction_eq_zero {S : Type*} [CommRing S] (f : R →+* S)
    (A B C₀ : R) (p : R[X]) (steps : ℕ) (hp : p.natDegree ≤ steps + 1) (t : S)
    (ht : f A * t ^ 2 + f B * t + f C₀ = 0) (hP : p.eval₂ f t = 0) :
    f (quadraticRemainderObstruction A B C₀ p steps) = 0 := by
  let r := quadraticPseudoRemainder A B C₀ steps p
  have hR : r.eval₂ f t = 0 := by
    dsimp only [r]
    rw [quadraticPseudoRemainder_eval₂_at_root f A B C₀ p steps t ht, hP, mul_zero]
  have hDeg : r.natDegree < 2 := Nat.lt_succ_of_le (quadraticPseudoRemainder_degree A B C₀ p steps hp)
  have hLin : f (r.coeff 1) * t + f (r.coeff 0) = 0 := by
    rw [eval₂_eq_sum_range' f hDeg, Finset.sum_range_succ, Finset.sum_range_succ] at hR
    simpa [add_comm] using hR
  change f (C₀ * r.coeff 1 ^ 2 - B * r.coeff 1 * r.coeff 0 + A * r.coeff 0 ^ 2) = 0
  simp only [map_add, map_sub, map_mul, map_pow]
  linear_combination (f (r.coeff 1)) ^ 2 * ht +
    (f A * (f (r.coeff 0) - f (r.coeff 1) * t) - f B * f (r.coeff 1)) * hLin

/-- The critical obstruction vanishes when the fourth-order ratio
quadratic and both even-order equations have a common state. -/
theorem quadraticRemainderObstruction_eq_zero_of_common_state {F : Type*} [Field F]
    (f : R →+* F) (A B C₀ : R) (P Q : (R[X])[X]) (steps : ℕ)
    (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 3)
    (hBound : (polynomialSylvesterMatrix P Q 2 3).det.natDegree ≤ steps + 1)
    (t z : F) (hRatio : f A * t ^ 2 + f B * t + f C₀ = 0)
    (hEvenP : P.eval₂ (eval₂RingHom f t) z = 0) (hEvenQ : Q.eval₂ (eval₂RingHom f t) z = 0) :
    f (quadraticRemainderObstruction A B C₀ (polynomialSylvesterMatrix P Q 2 3).det steps) = 0 := by
  apply quadraticRemainderObstruction_eq_zero f A B C₀ _ steps hBound t hRatio
  exact polynomialSylvester_map_det_eq_zero_of_common_root (eval₂RingHom f t) P Q 2 3
    (by decide) hP hQ z hEvenP hEvenQ

/-- The critical branch keeps the ratio quadratic without division by
the Cramer numerator or determinant. -/
theorem ratio_quadratic_zero_of_critical_cramer {K : Type*} [Field K]
    (a b c d e f X W : K) (hX : X ≠ 0)
    (h₂ : a * X + b * W + e = 0) (h₄ : c * X + d * W + f = 0)
    (hCritical : -e * d + b * f = 0) : a * d - b * c = 0 := by
  apply (mul_eq_zero.mp (show (a * d - b * c) * X = 0 from ?_)).resolve_right hX
  linear_combination d * h₂ - b * h₄ + hCritical

end

end SaariVerification.RectangleCertificates
