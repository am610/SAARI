import Mathlib

/-!
# Equal-Mass (`no_dim_two`): differential-field oscillator cores (`0 sorry`)

Pure derivation algebra extracted from `saari_equal_mass.tex` Section 4 (tangential divisors),
in the same style as `Saari.EqualMassDimTwo.TanAlgebra.lean`: an arbitrary field `L` with a derivation
`D : Derivation K L L` (the type used by `DimTwoSurfaceModel` with `K = ℂ`), and
`linear_combination` cores. Fractional powers in the TeX (`B^{-3/2}`, `B^{5/2}`) are replaced by
abstract elements `E` (resp. a square root `u` with `u² = B`) together with the cleared
hypotheses actually used; the analytic set-up (flow box, orders, Puiseux branches) is supplied
by the caller.

* `derivation_mul`, `derivation_two_mul`, `derivation_three_mul`: Leibniz rule and its iterates
  (binomial expansion of `D³(fg)`).
* `oscillator_product_third` (4.2): if `D²f = A·f` and `D²g = A·g` then
  `(fg)''' = 4A(fg)' + 2A'(fg)` — the product identity behind `D³S_j = A_jDS_j + O(z^{δ+n})`
  (Section `sec:d2-tangent-binaries`) and the comparisons at Section `sec:d2-tangent-binaries`.
* `oscillator_log_deriv`, `oscillator_sum_log_deriv` (4.5, `sec:d2-tangent-adjacent`, 664): for an oscillator
  `f` with `f ≠ 0`, `D(Df/f) = A - (Df/f)²`; hence `S' = -(H² + G²)` when the two multipliers
  are opposite.
* `oscillator_wronskian_eq_zero` (4.12, `sec:d2-tangent-finite-triangle`): `ω = hk' - h'k` is constant for two
  solutions of the same oscillator `h'' = ΛE·h`, `k'' = ΛE·k`.
* `critical_oscillator_balance` (4.5, `sec:d2-tangent-adjacent`): differentiating
  `B' - SB = F·B^{-3/2}` and substituting `B'' - SB' + (H²+G²)B = 0`, `S' = -(H²+G²)`,
  `F' = 2SF` gives `B'/B = 4S/3`, and substitution back gives the cleared form of
  `F = SB^{5/2}/3` (the orders `2` versus `7/3` at a simple root of `hk` are the caller's
  valuation input, cf. `Saari.EqualMassDimTwo.TanPoly` for the multiplicity language).
* `conic_identity` (4.12, `sec:d2-tangent-finite-triangle`): with `u = √B`, `v = B'`, `ω = hk' - h'k` and
  `C` defined (cleared) by `C·u = h'k'·u + 2Λ`, one has `v² = 4Cu² - 8Λu + ω²`.
-/

namespace Saari.EqualMass
namespace DimTwoTan

section Oscillator

variable {K L : Type*} [CommRing K] [Field L] [Algebra K L] (D : Derivation K L L)

/-- **Leibniz rule in a field** (4.2). -/
theorem derivation_mul (x y : L) : D (x * y) = x * D y + y * D x := by
  simp [smul_eq_mul]

/-- **Second derivative of a product** (Leibniz iterate). -/
theorem derivation_two_mul (f g : L) :
    D (D (f * g)) = f * D (D g) + 2 * D f * D g + D (D f) * g := by
  have hm : ∀ x y : L, D (x * y) = x * D y + y * D x := fun x y => derivation_mul D x y
  rw [hm f g, map_add, hm g (D f), hm f (D g)]
  ring

/-- **Third derivative of a product** (binomial expansion; 4.2). -/
theorem derivation_three_mul (f g : L) :
    D (D (D (f * g))) =
      f * D (D (D g)) + 3 * D f * D (D g) + 3 * D (D f) * D g + D (D (D f)) * g := by
  have hm : ∀ x y : L, D (x * y) = x * D y + y * D x := fun x y => derivation_mul D x y
  have h2 : D (2 : L) = 0 := by
    have h : (2 : L) = 1 + 1 := by norm_num
    rw [h, map_add, D.map_one_eq_zero, add_zero]
  calc D (D (D (f * g)))
      = D (f * D (D g) + 2 * D f * D g + D (D f) * g) := by
        rw [derivation_two_mul D f g]
    _ = f * D (D (D g)) + 3 * D f * D (D g) + 3 * D (D f) * D g + D (D (D f)) * g := by
        simp only [map_add, hm, h2]
        ring

/-- **Oscillator product identity** (4.2): if `D²f = A·f` and `D²g = A·g`
(common multiplier), then `(fg)''' = 4A(fg)' + 2A'(fg)`. -/
theorem oscillator_product_third {f g A : L}
    (hf : D (D f) = A * f) (hg : D (D g) = A * g) :
    D (D (D (f * g))) = 4 * A * D (f * g) + 2 * D A * (f * g) := by
  have hf3 : D (D (D f)) = A * D f + f * D A := by
    have h := congrArg D hf
    rw [derivation_mul D A f] at h
    exact h
  have hg3 : D (D (D g)) = A * D g + g * D A := by
    have h := congrArg D hg
    rw [derivation_mul D A g] at h
    exact h
  rw [derivation_three_mul D f g, hf3, hg3, hf, hg, derivation_mul D f g]
  ring

/-- **Logarithmic-derivative identity for one oscillator** (4.5, `sec:d2-tangent-adjacent`: with `H = h'/h`,
`H'` is expressed through the multiplier). If `D²f = A·f` and `f ≠ 0`, then
`D(Df/f) = A - (Df/f)²`. -/
theorem oscillator_log_deriv {f A : L} (hf : D (D f) = A * f) (hf0 : f ≠ 0) :
    D (D f / f) = A - (D f / f) ^ 2 := by
  have hHf : (D f / f) * f = D f := div_mul_cancel₀ (D f) hf0
  have hdiff : D (D f / f) * f + (D f / f) * D f = A * f := by
    have h := congrArg D hHf
    rw [derivation_mul D (D f / f) f, hf] at h
    linear_combination h
  have key : f * D (D f / f) = f * (A - (D f / f) ^ 2) := by
    linear_combination hdiff + (D f / f) * hHf
  exact mul_left_cancel₀ hf0 key

/-- **Sum of logarithmic derivatives with opposite multipliers** (4.5, `sec:d2-tangent-adjacent`:
`S' = -(H² + G²)` for `S = H + G`). -/
theorem oscillator_sum_log_deriv {h k Ah Ak : L}
    (hh : D (D h) = Ah * h) (hk : D (D k) = Ak * k) (hh0 : h ≠ 0) (hk0 : k ≠ 0) :
    D (D h / h + D k / k) = (Ah + Ak) - ((D h / h) ^ 2 + (D k / k) ^ 2) := by
  rw [map_add, oscillator_log_deriv D hh hh0, oscillator_log_deriv D hk hk0]
  ring

/-- **Wronskian of two solutions of one oscillator is constant** (4.12, `sec:d2-tangent-finite-triangle`:
`ω = hk' - h'k` is a constant). Here the common force is written `Λ·E` with abstract `E`
(in the TeX, `E = B^{-3/2}`). -/
theorem oscillator_wronskian_eq_zero {h k Λ E : L}
    (hh : D (D h) = Λ * E * h) (hk : D (D k) = Λ * E * k) :
    D (h * D k - D h * k) = 0 := by
  rw [map_sub, derivation_mul D h (D k), derivation_mul D (D h) k, hh, hk]
  ring

/-- **Critical oscillator balance** (4.5, `sec:d2-tangent-adjacent`). Inputs are the two identities
obtained by adding/subtracting the critical equations after multiplication by `h, k`
(Section `sec:d2-tangent-adjacent`), in cleared form with abstract `E` for `B^{-3/2}`:
`B'' = SB' - (H²+G²)B`, `B' - SB = F·E`, together with `S' = -(H²+G²)` (Section `sec:d2-tangent-adjacent`),
`F' = 2SF` (Section `sec:d2-tangent-adjacent`, from `F = (hk)²/W₀`) and the cleared logarithmic derivative of `E`,
`2(E'·B) = -3B'·E`. Conclusion: `B'/B = 4S/3` (cleared: `3B' = 4SB`) and the cleared
substitution `3(F·E) = SB` (the TeX `F = SB^{5/2}/3`, Section `sec:d2-tangent-adjacent`). The hypothesis `F·E ≠ 0`
is the generic nonvanishing at the chosen point. -/
theorem critical_oscillator_balance {B S F E H G : L}
    (hS : D S = -(H ^ 2 + G ^ 2))
    (hfirst : D (D B) = S * D B - (H ^ 2 + G ^ 2) * B)
    (hsecond : D B - S * B = F * E)
    (hF : D F = 2 * S * F)
    (hE : 2 * (D E * B) = -3 * D B * E)
    (hFE : F * E ≠ 0) :
    3 * D B = 4 * S * B ∧ 3 * (F * E) = S * B := by
  have hdiff : D (D B) - (D S * B + S * D B) = D F * E + F * D E := by
    have h := congrArg D hsecond
    rw [map_sub, derivation_mul D S B, derivation_mul D F E] at h
    linear_combination h
  have key : (F * E) * (4 * S * B - 3 * D B) = 0 := by
    linear_combination -2 * B * hdiff + 2 * B * hfirst - 2 * B ^ 2 * hS
      - 2 * B * E * hF - F * hE
  have hbal : 4 * S * B - 3 * D B = 0 := by
    rcases mul_eq_zero.mp key with h1 | h2
    · exact absurd h1 hFE
    · exact h2
  have hB' : 3 * D B = 4 * S * B := by linear_combination -hbal
  exact ⟨hB', by linear_combination -3 * hsecond - hbal⟩

/-- **Conic identity** (4.12, `sec:d2-tangent-finite-triangle`). With `u` a square root of `B = hk`
(`u^2 = hk`), `v = B' = h'k + hk'`, `ω = hk' - h'k`, and `C` given in cleared form by
`C·u = h'k'·u + 2Λ` (the TeX `C = h'k' + 2ΛB^{-1/2}`), one has
`v² = 4Cu² - 8Λu + ω²`. -/
theorem conic_identity {h k h1 k1 Λ C u v ω : L}
    (hv : v = h1 * k + h * k1) (hω : ω = h * k1 - h1 * k) (hu : u ^ 2 = h * k)
    (hC : C * u = h1 * k1 * u + 2 * Λ) :
    v ^ 2 = 4 * C * u ^ 2 - 8 * Λ * u + ω ^ 2 := by
  have e1 : v ^ 2 - ω ^ 2 = 4 * (h * k) * (h1 * k1) := by
    rw [hv, hω]; ring
  have e2 : 4 * C * u ^ 2 - 8 * Λ * u + ω ^ 2 = ω ^ 2 + 4 * (h * k) * (h1 * k1) := by
    linear_combination 4 * u * hC + 4 * (h1 * k1) * hu
  linear_combination e1 - e2

end Oscillator

end DimTwoTan
end Saari.EqualMass
