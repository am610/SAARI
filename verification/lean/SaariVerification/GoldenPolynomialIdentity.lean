import SaariVerification.PackedPolynomialIdentity

namespace SaariVerification

open Polynomial

/-- Products in the basis `1, φ` with `φ² = φ + 1`. -/
private def goldenPairMul {R : Type*} [Ring R] (a b : R × R) : R × R :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)

private def goldenPairAdd {R : Type*} [Add R] (a b : R × R) : R × R :=
  (a.1 + b.1, a.2 + b.2)

private def goldenPairPow {R : Type*} [Ring R] (a : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => goldenPairMul (goldenPairPow a n) a

/-- Polynomial expressions in the slope with exact integral golden
coefficients. Products immediately apply the quadratic relation. -/
inductive GoldenPolynomialIdentityExpr where
  | coeffs (constant linear : List ℤ)
  | add (a b : GoldenPolynomialIdentityExpr)
  | mul (a b : GoldenPolynomialIdentityExpr)
  | pow (a : GoldenPolynomialIdentityExpr) (n : ℕ)

namespace GoldenPolynomialIdentityExpr

noncomputable def polynomialPair : GoldenPolynomialIdentityExpr → ℤ[X] × ℤ[X]
  | .coeffs a b => (polynomialOfCoefficients a, polynomialOfCoefficients b)
  | .add a b => goldenPairAdd a.polynomialPair b.polynomialPair
  | .mul a b => goldenPairMul a.polynomialPair b.polynomialPair
  | .pow a n => goldenPairPow a.polynomialPair n

def packedPair (base : ℤ) : GoldenPolynomialIdentityExpr → ℤ × ℤ
  | .coeffs a b => (hornerCoefficients base a, hornerCoefficients base b)
  | .add a b => goldenPairAdd (packedPair base a) (packedPair base b)
  | .mul a b => goldenPairMul (packedPair base a) (packedPair base b)
  | .pow a n => goldenPairPow (packedPair base a) n

def coefficientBound : GoldenPolynomialIdentityExpr → ℕ
  | .coeffs a b => (a.map Int.natAbs).sum + (b.map Int.natAbs).sum
  | .add a b => a.coefficientBound + b.coefficientBound
  | .mul a b => 2 * (a.coefficientBound * b.coefficientBound)
  | .pow a n => (2 * a.coefficientBound) ^ n

private noncomputable def pairNorm (a : ℤ[X] × ℤ[X]) : ℕ := coefficientAbsSum a.1 + coefficientAbsSum a.2

private theorem pairNorm_add_le (a b : ℤ[X] × ℤ[X]) :
    pairNorm (goldenPairAdd a b) ≤ pairNorm a + pairNorm b := by
  refine (Nat.add_le_add (coefficientAbsSum_add_le a.1 b.1)
    (coefficientAbsSum_add_le a.2 b.2)).trans ?_
  unfold pairNorm
  omega

private theorem pairNorm_mul_le (a b : ℤ[X] × ℤ[X]) :
    pairNorm (goldenPairMul a b) ≤ 2 * (pairNorm a * pairNorm b) := by
  have h00 := coefficientAbsSum_mul_le a.1 b.1
  have h01 := coefficientAbsSum_mul_le a.1 b.2
  have h10 := coefficientAbsSum_mul_le a.2 b.1
  have h11 := coefficientAbsSum_mul_le a.2 b.2
  unfold pairNorm goldenPairMul
  have hl := (coefficientAbsSum_add_le (a.1 * b.1) (a.2 * b.2)).trans (Nat.add_le_add h00 h11)
  have hr := (coefficientAbsSum_add_le (a.1 * b.2 + a.2 * b.1) (a.2 * b.2)).trans
    (Nat.add_le_add ((coefficientAbsSum_add_le _ _).trans (Nat.add_le_add h01 h10)) h11)
  refine (Nat.add_le_add hl hr).trans ?_
  simp only [add_mul, mul_add, two_mul]
  omega

private theorem pairNorm_pow_le (a : ℤ[X] × ℤ[X]) (n : ℕ) :
    pairNorm (goldenPairPow a n) ≤ (2 * pairNorm a) ^ n := by
  induction n with
  | zero =>
    change coefficientAbsSum (1 : ℤ[X]) + coefficientAbsSum 0 ≤ 1
    rw [← map_one (C : ℤ →+* ℤ[X]), coefficientAbsSum_C, coefficientAbsSum_zero]
    decide
  | succ n ih =>
    rw [goldenPairPow, pow_succ]
    refine (pairNorm_mul_le _ _).trans ?_
    calc
      2 * (pairNorm (goldenPairPow a n) * pairNorm a) ≤ 2 * ((2 * pairNorm a) ^ n * pairNorm a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = _ := by ring

private theorem pairNorm_polynomialPair_le (a : GoldenPolynomialIdentityExpr) :
    pairNorm a.polynomialPair ≤ a.coefficientBound := by
  induction a with
  | coeffs x y =>
    exact Nat.add_le_add (coefficientAbsSum_polynomialOfCoefficients_le x)
      (coefficientAbsSum_polynomialOfCoefficients_le y)
  | add a b ha hb => exact (pairNorm_add_le _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb => exact (pairNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))
  | pow a n ha => exact (pairNorm_pow_le _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _)

private theorem eval_pair_pow (base : ℤ) (a : ℤ[X] × ℤ[X]) (n : ℕ) :
    ((goldenPairPow a n).1.eval base, (goldenPairPow a n).2.eval base) =
      goldenPairPow (a.1.eval base, a.2.eval base) n := by
  induction n with
  | zero => simp [goldenPairPow]
  | succ n ih =>
    have h₀ := congrArg Prod.fst ih
    have h₁ := congrArg Prod.snd ih
    dsimp only at h₀ h₁
    simp only [goldenPairPow, goldenPairMul, eval_add, eval_mul, h₀, h₁]

private theorem eval_polynomialPair (a : GoldenPolynomialIdentityExpr) (base : ℤ) :
    (a.polynomialPair.1.eval base, a.polynomialPair.2.eval base) = a.packedPair base := by
  induction a with
  | coeffs x y => simp [packedPair, polynomialPair, eval_polynomialOfCoefficients]
  | add a b ha hb =>
    have ha₀ := congrArg Prod.fst ha
    have ha₁ := congrArg Prod.snd ha
    have hb₀ := congrArg Prod.fst hb
    have hb₁ := congrArg Prod.snd hb
    dsimp only at ha₀ ha₁ hb₀ hb₁
    simp only [packedPair, polynomialPair, goldenPairAdd, eval_add, ha₀, ha₁, hb₀, hb₁]
  | mul a b ha hb =>
    have ha₀ := congrArg Prod.fst ha
    have ha₁ := congrArg Prod.snd ha
    have hb₀ := congrArg Prod.fst hb
    have hb₁ := congrArg Prod.snd hb
    dsimp only at ha₀ ha₁ hb₀ hb₁
    simp only [packedPair, polynomialPair, goldenPairMul, eval_add, eval_mul, ha₀, ha₁, hb₀, hb₁]
  | pow a n ha =>
    simp only [packedPair, polynomialPair, eval_pair_pow, ha]

/-- Two checked integer values certify the constant and linear
polynomials in the golden coefficient basis. -/
theorem polynomialPair_eq_of_packed (a b : GoldenPolynomialIdentityExpr) (base : ℤ) (hBase : base ≠ 0)
    (hBound : a.coefficientBound + b.coefficientBound < base.natAbs)
    (hValue : a.packedPair base = b.packedPair base) : a.polynomialPair = b.polynomialPair := by
  have hEval := (eval_polynomialPair a base).trans (hValue.trans (eval_polynomialPair b base).symm)
  have hNorm := (Nat.add_le_add (pairNorm_polynomialPair_le a) (pairNorm_polynomialPair_le b)).trans_lt hBound
  apply Prod.ext
  · apply intPolynomial_eq_of_absSum_eval hBase
    · unfold pairNorm at hNorm
      omega
    · exact congrArg Prod.fst hEval
  · apply intPolynomial_eq_of_absSum_eval hBase
    · unfold pairNorm at hNorm
      omega
    · exact congrArg Prod.snd hEval

private noncomputable def realizePair {R : Type*} [CommRing R]
    (f : ℤ →+* R) (φ : R) (p : ℤ[X] × ℤ[X]) : R[X] :=
  p.1.map f + C φ * p.2.map f

private theorem realizePair_mul {R : Type*} [CommRing R] (f : ℤ →+* R) (φ : R)
    (hφ : φ ^ 2 = φ + 1) (p q : ℤ[X] × ℤ[X]) :
    realizePair f φ (goldenPairMul p q) = realizePair f φ p * realizePair f φ q := by
  have hC : (C φ : R[X]) ^ 2 = C φ + 1 := by rw [← map_pow, hφ, map_add, map_one]
  simp only [realizePair, goldenPairMul, Polynomial.map_add, Polynomial.map_mul]
  linear_combination -(p.2.map f) * q.2.map f * hC

private theorem realizePair_pow {R : Type*} [CommRing R] (f : ℤ →+* R) (φ : R)
    (hφ : φ ^ 2 = φ + 1) (p : ℤ[X] × ℤ[X]) (n : ℕ) :
    realizePair f φ (goldenPairPow p n) = realizePair f φ p ^ n := by
  induction n with
  | zero => simp [goldenPairPow, realizePair]
  | succ n ih => rw [goldenPairPow, realizePair_mul f φ hφ, ih, pow_succ]

/-- Interpret the verified expression over any ring containing a
root of the golden quadratic. -/
noncomputable def interpret {R : Type*} [CommRing R] (f : ℤ →+* R) (φ : R) :
    GoldenPolynomialIdentityExpr → R[X]
  | .coeffs a b => (polynomialOfCoefficients a).map f + C φ * (polynomialOfCoefficients b).map f
  | .add a b => interpret f φ a + interpret f φ b
  | .mul a b => interpret f φ a * interpret f φ b
  | .pow a n => interpret f φ a ^ n

/-- Compute an interpretation at a given slope using coefficient lists. -/
def evaluateAt {R : Type*} [CommRing R] (f : ℤ →+* R) (φ q : R) :
    GoldenPolynomialIdentityExpr → R
  | .coeffs a b => evaluateCoefficients f q a + φ * evaluateCoefficients f q b
  | .add a b => evaluateAt f φ q a + evaluateAt f φ q b
  | .mul a b => evaluateAt f φ q a * evaluateAt f φ q b
  | .pow a n => evaluateAt f φ q a ^ n

theorem eval_interpret {R : Type*} [CommRing R] (f : ℤ →+* R) (φ q : R) (p : GoldenPolynomialIdentityExpr) :
    (p.interpret f φ).eval q = p.evaluateAt f φ q := by
  induction p with
  | coeffs a b =>
    simp only [interpret, evaluateAt, eval_add, eval_mul, eval_C, eval_map, eval₂_polynomialOfCoefficients]
  | add a b ha hb => simp only [interpret, evaluateAt, eval_add, ha, hb]
  | mul a b ha hb => simp only [interpret, evaluateAt, eval_mul, ha, hb]
  | pow a n ih => simp only [interpret, evaluateAt, eval_pow, ih]

theorem map_evaluateAt {R S : Type*} [CommRing R] [CommRing S] (f : ℤ →+* R) (g : R →+* S)
    (φ q : R) (p : GoldenPolynomialIdentityExpr) :
    g (p.evaluateAt f φ q) = p.evaluateAt (g.comp f) (g φ) (g q) := by
  have he (cs : List ℤ) : g (evaluateCoefficients f q cs) = evaluateCoefficients (g.comp f) (g q) cs := by
    induction cs with
    | nil => exact map_zero g
    | cons c cs ih => simp only [evaluateCoefficients, map_add, map_mul, ih, RingHom.comp_apply]
  induction p with
  | coeffs a b => simp only [evaluateAt, map_add, map_mul, he]
  | add a b ha hb => simp only [evaluateAt, map_add, ha, hb]
  | mul a b ha hb => simp only [evaluateAt, map_mul, ha, hb]
  | pow a n ih => simp only [evaluateAt, map_pow, ih]

private theorem realizePair_polynomialPair {R : Type*} [CommRing R] (f : ℤ →+* R) (φ : R)
    (hφ : φ ^ 2 = φ + 1) (p : GoldenPolynomialIdentityExpr) :
    realizePair f φ p.polynomialPair = interpret f φ p := by
  induction p with
  | coeffs a b => rfl
  | add a b ha hb =>
    rw [polynomialPair, interpret, ← ha, ← hb]
    simp only [realizePair, goldenPairAdd, Polynomial.map_add]
    ring
  | mul a b ha hb => rw [polynomialPair, realizePair_mul f φ hφ, ha, hb, interpret]
  | pow a n ha => rw [polynomialPair, realizePair_pow f φ hφ, ha, interpret]

theorem interpret_eq_of_polynomialPair_eq {R : Type*} [CommRing R] (f : ℤ →+* R) (φ : R)
    (hφ : φ ^ 2 = φ + 1) {a b : GoldenPolynomialIdentityExpr} (he : a.polynomialPair = b.polynomialPair) :
    interpret f φ a = interpret f φ b := by
  rw [← realizePair_polynomialPair f φ hφ, ← realizePair_polynomialPair f φ hφ, he]

end GoldenPolynomialIdentityExpr

end SaariVerification
