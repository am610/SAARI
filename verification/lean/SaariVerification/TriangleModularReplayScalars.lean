import SaariVerification.TriangleJetReplayTable
import Mathlib.FieldTheory.Finite.Basic

namespace SaariVerification

/-- Positive-prime Fermat inversion uses ordinary modular arithmetic
that the kernel can reduce directly. -/
private def replayPow {K : Type*} [Monoid K] : ℕ → K → ℕ → K
  | 0, x, n => x ^ n
  | fuel + 1, x, n =>
      let v := replayPow fuel (x * x) (n / 2)
      if n % 2 = 0 then v else v * x

private theorem replayPow_eq {K : Type*} [Monoid K] (fuel : ℕ) (x : K) (n : ℕ) :
    replayPow fuel x n = x ^ n := by
  induction fuel generalizing x n with
  | zero => rfl
  | succ fuel ih =>
    rw [replayPow, ih, ← pow_two, ← pow_mul]
    split_ifs with h
    · rw [show 2 * (n / 2) = n by omega]
    · rw [← pow_succ, show 2 * (n / 2) + 1 = n by omega]

def zmodFermatInverse (p : ℕ) (x : ZMod p) : ZMod p := replayPow 10 x (p - 2)

theorem zmodFermatInverse_eq (p : ℕ) [Fact p.Prime] (hp : 2 < p) (x : ZMod p) :
    zmodFermatInverse p x = x⁻¹ := by
  rw [zmodFermatInverse, replayPow_eq]
  by_cases hx : x = 0
  · simp [hx, zero_pow (by omega : p - 2 ≠ 0)]
  · symm
    apply inv_eq_of_mul_eq_one_left
    change x ^ (p - 2) * x = 1
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx

def TriangleJetScalars.ofModularReplay (p : ℕ) : TriangleJetScalars (ZMod p) where
  half := zmodFermatInverse p 2
  third := zmodFermatInverse p 3
  quarter := zmodFermatInverse p 4
  threeEighths := 3 * zmodFermatInverse p 8
  plus d := 4 * zmodFermatInverse p ((d : ZMod p) * ((d : ZMod p) - 2))
  minus d := 4 * zmodFermatInverse p (((d : ZMod p) + 2) * (d : ZMod p))

theorem TriangleJetScalars.ofModularReplay_eq (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ofModularReplay p = ofField (ZMod p) := by
  simp only [ofModularReplay, ofField, zmodFermatInverse_eq p hp, div_eq_mul_inv, one_mul]

end SaariVerification
