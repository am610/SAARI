import Saari.EqualMassDimTwo.TangentSeriesInfinite

/-!
# Equal-Mass (`no_dim_two`, D2.6): four maximal poles with adjacent zeros, the divided
series core (TeX Section 4.8) (`0 sorry`)

`AdjCore P s n j`: the divided power-series system of Section 4.8 in inertial coordinates.
Bodies `0,1,2,3`; the zero edges are `{0,1}` and `{0,2}` (common zero order `s`), the other four
edges have poles of order `n`. With `r = 2s + 2n` and positions rescaled by `z^n`, relative to
body `0`:

* `u1, z^r vt1` : plus/minus components of body `1` (`u1` large, leading value `h`);
* `z^r ut2, v2` : plus/minus components of body `2` (`v2` large, leading value `k`);
* `u3, v3` : components of body `3` (leading values `x, y`);
* `σ0, σ1` : the reciprocal lengths of the zero edges multiplied by `z^s`;
* `xx i` : the reciprocal lengths of the polar edges divided by `z^n`, indexed as `adjSq`:
  `0 ↦ {1,2}`, `1 ↦ {0,3}`, `2 ↦ {1,3}`, `3 ↦ {2,3}`;
* `j = δ - r ≥ 0` where `δ = 2m - 3s` is the relative order of the internal force.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "z" => (PowerSeries.X : PowerSeries F)

/-- **Divided series core of TeX Section 4.8.** -/
structure AdjCore (P : FlowCoeff C F) (s n j : ℕ) where
  u1 : PowerSeries F
  vt1 : PowerSeries F
  ut2 : PowerSeries F
  v2 : PowerSeries F
  u3 : PowerSeries F
  v3 : PowerSeries F
  σ0 : PowerSeries F
  σ1 : PowerSeries F
  xx : Fin 4 → PowerSeries F
  U : C
  hs : 0 < s
  hn : 0 < n
  hσ0 : σ0 ^ 2 * (u1 * vt1) = 1
  hσ1 : σ1 ^ 2 * (ut2 * v2) = 1
  hx0 : xx 0 ^ 2 * ((z ^ (2 * s + 2 * n) * ut2 - u1) * (v2 - z ^ (2 * s + 2 * n) * vt1)) = 1
  hx1 : xx 1 ^ 2 * (u3 * v3) = 1
  hx2 : xx 2 ^ 2 * ((u3 - u1) * (v3 - z ^ (2 * s + 2 * n) * vt1)) = 1
  hx3 : xx 3 ^ 2 * ((u3 - z ^ (2 * s + 2 * n) * ut2) * (v3 - v2)) = 1
  hpot : σ0 + σ1 + z ^ (s + n) * (xx 0 + xx 1 + xx 2 + xx 3) =
    z ^ s * PowerSeries.C (algebraMap C F U)
  hin : z ^ (2 * s + 2 * n) * (u1 * vt1) + z ^ (2 * s + 2 * n) * (ut2 * v2) + u3 * v3 +
    (z ^ (2 * s + 2 * n) * ut2 - u1) * (v2 - z ^ (2 * s + 2 * n) * vt1) +
    (u3 - u1) * (v3 - z ^ (2 * s + 2 * n) * vt1) +
    (u3 - z ^ (2 * s + 2 * n) * ut2) * (v3 - v2) = 4 * z ^ (2 * n)
  hNu1 : ∃ E : PowerSeries F, psD P.d (psD P.d u1) = z ^ (j + (2 * s + 2 * n)) *
    (-2 * σ0 ^ 3 * u1 - σ1 ^ 3 * (z ^ (2 * s + 2 * n) * ut2) + z ^ (3 * s + 3 * n) * E)
  hNv1 : ∃ E : PowerSeries F, psD P.d (psD P.d vt1) = z ^ j *
    (-2 * σ0 ^ 3 * (z ^ (2 * s + 2 * n) * vt1) - σ1 ^ 3 * v2 + z ^ (3 * s + 3 * n) * E)
  hNu2 : ∃ E : PowerSeries F, psD P.d (psD P.d ut2) = z ^ j *
    (-2 * σ1 ^ 3 * (z ^ (2 * s + 2 * n) * ut2) - σ0 ^ 3 * u1 + z ^ (3 * s + 3 * n) * E)
  hNv2 : ∃ E : PowerSeries F, psD P.d (psD P.d v2) = z ^ (j + (2 * s + 2 * n)) *
    (-2 * σ1 ^ 3 * v2 - σ0 ^ 3 * (z ^ (2 * s + 2 * n) * vt1) + z ^ (3 * s + 3 * n) * E)
  hNu3 : ∃ E : PowerSeries F, psD P.d (psD P.d u3) = z ^ (j + (2 * s + 2 * n)) *
    (-(σ0 ^ 3 * u1) - σ1 ^ 3 * (z ^ (2 * s + 2 * n) * ut2) + z ^ (3 * s + 3 * n) * E)
  hNv3 : ∃ E : PowerSeries F, psD P.d (psD P.d v3) = z ^ (j + (2 * s + 2 * n)) *
    (-(σ0 ^ 3 * (z ^ (2 * s + 2 * n) * vt1)) - σ1 ^ 3 * v2 + z ^ (3 * s + 3 * n) * E)

end DimTwoTangent
end Saari.EqualMass
