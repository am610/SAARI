import Saari.EqualMassDimTwo.TangentSeriesRelabel
import Saari.EqualMassDimTwo.TangentAdjacent

/-!
# Equal-Mass (`no_dim_two`): series-level derivation of Section 4.5 (`0 sorry`)

`saari_equal_mass.tex` Section 4.5 (`sec:d2-tangent-adjacent`).  From the inertial Newton system in a tangential
flow box (`X = z^{-m} D`) with exactly two adjacent vanishing lengths `{0,1}`, `{0,2}` (opposite
circular types: `{0,1}` large in the plus component, `{0,2}` large in the minus component) this file
derives the leading data `AdjacentLeading P` of `Saari.EqualMassDimTwo.TangentAdjacent`:

* the order count `δ = 2m - 3n ≥ 2n` (Section `sec:d2-tangent-adjacent`), `TangentInertialModel.exists_adjacentCore`;
* affine `h, k, x, y`, inertia `3xy - hy - kx - hk = 4`, the four exterior squares;
* `j = δ - 2n = 0`: the critical equations `(B/h)'' = k β⁻³`, `(B/k)'' = -h β⁻³` (`μ = 1`);
* `0 < j < n`: `4 T' β⁻³ - 3 T β⁻⁵ B' = 0` and polynomiality of `U - U_ext` for constant `β`
  (coefficientwise induction through order `n`, Section `sec:d2-tangent-adjacent`);
* `j ≥ n`: `(β³ (U - U_ext))''' = λ (4 T' β⁻³ - 3 T β⁻⁵ B')` with `λ = -1/2` (`j = n`), `0` (`j > n`).

The only remaining input is `hvar`: the limiting relative positions are not all constant.
`TangentInertialModel.adjacent_hlead` is the hypothesis `hlead` of `adjacent_excluded` for every
labelling (via `TangentInertialModel.relabel` and `swap`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

/-! ## Power series with polynomial coefficients through a given order -/

section Trunc

variable {F : Type*} [Field F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- Power series whose coefficients through order `N` lie in the subring `R`. -/
def truncRing (R : Subring F) (N : ℕ) : Subring (PowerSeries F) where
  carrier := {f | ∀ k, k ≤ N → PowerSeries.coeff k f ∈ R}
  mul_mem' := by
    intro f g hf hg k hk
    rw [PowerSeries.coeff_mul]
    refine Subring.sum_mem _ fun x hx => ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact R.mul_mem (hf _ (by omega)) (hg _ (by omega))
  one_mem' := by
    intro k _
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := by
    intro f g hf hg k hk
    rw [map_add]; exact R.add_mem (hf k hk) (hg k hk)
  zero_mem' := by
    intro k _
    rw [map_zero]; exact R.zero_mem
  neg_mem' := by
    intro f hf k hk
    rw [map_neg]; exact R.neg_mem (hf k hk)

theorem mem_truncRing {R : Subring F} {N : ℕ} {f : PowerSeries F} :
    f ∈ truncRing R N ↔ ∀ k, k ≤ N → PowerSeries.coeff k f ∈ R := Iff.rfl

theorem X_pow_mul_mem_truncRing (R : Subring F) {N a : ℕ} (h : N < a) (f : PowerSeries F) :
    z ^ a * f ∈ truncRing R N := by
  intro k hk
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  exact R.zero_mem

theorem truncRing_succ {R : Subring F} {N : ℕ} {f : PowerSeries F} (h : f ∈ truncRing R N)
    (h1 : PowerSeries.coeff (N + 1) f ∈ R) : f ∈ truncRing R (N + 1) := by
  intro k hk
  rcases Nat.lt_or_ge k (N + 1) with h2 | h2
  · exact h k (by omega)
  · have e : k = N + 1 := by omega
    rw [e]; exact h1

theorem truncRing_mono (R : Subring F) {N N' : ℕ} (h : N' ≤ N) :
    truncRing R N ≤ truncRing R N' := fun _ hf k hk => hf k (by omega)

theorem mem_truncRing_zero {R : Subring F} {f : PowerSeries F} (h : ev f ∈ R) :
    f ∈ truncRing R 0 := by
  intro k hk
  have e : k = 0 := by omega
  rw [e, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h

/-- **Square roots stay polynomial order by order**: if `s² S = 1`, the coefficients of `S`
through order `k + 1` and those of `s` through order `k` lie in `R`, and `(2 s(0) S(0))⁻¹ ∈ R`,
then the coefficient of order `k + 1` of `s` lies in `R`. -/
theorem truncRing_sqrt {R : Subring F} {k : ℕ} {s S : PowerSeries F} (hs : s ∈ truncRing R k)
    (hS : S ∈ truncRing R (k + 1)) (h : s ^ 2 * S = 1) (hne : 2 * ev s * ev S ≠ 0)
    (hinv : (2 * ev s * ev S)⁻¹ ∈ R) : s ∈ truncRing R (k + 1) := by
  obtain ⟨c, hc⟩ : ∃ c, c = PowerSeries.coeff (k + 1) s := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s - z ^ (k + 1) * PowerSeries.C c := ⟨_, rfl⟩
  have htm : t ∈ truncRing R (k + 1) := by
    intro i hi
    rw [ht, map_sub, PowerSeries.coeff_X_pow_mul']
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · rw [ite_eq_right (by omega), sub_zero]; exact hs i (by omega)
    · have e : i = k + 1 := by omega
      rw [e, ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_C, hc, sub_self]
      exact R.zero_mem
  have hevt : ev t = ev s := by
    rw [ht, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero k),
      zero_mul, sub_zero]
  have hexp : t ^ 2 * S + z ^ (k + 1) * (PowerSeries.C (2 * c) * (t * S)) +
      z ^ (2 * k + 2) * (PowerSeries.C (c ^ 2) * S) = 1 := by
    rw [← h]
    have e : s = t + z ^ (k + 1) * PowerSeries.C c := by rw [ht]; ring
    rw [e]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have c1 : PowerSeries.coeff (k + 1) (z ^ (k + 1) * (PowerSeries.C (2 * c) * (t * S))) =
      2 * c * (ev s * ev S) := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have e : ev (PowerSeries.C (2 * c) * (t * S)) = 2 * c * (ev s * ev S) := by
      rw [RingHom.map_mul ev (PowerSeries.C (2 * c)) (t * S), PowerSeries.constantCoeff_C,
        RingHom.map_mul ev t S, hevt]
    exact e
  have c2 : PowerSeries.coeff (k + 1) (z ^ (2 * k + 2) * (PowerSeries.C (c ^ 2) * S)) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have c3 : PowerSeries.coeff (k + 1) (1 : PowerSeries F) = 0 := by
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
  have hcoef := congrArg (PowerSeries.coeff (k + 1)) hexp
  rw [c3] at hcoef
  have hcoef' : PowerSeries.coeff (k + 1) (t ^ 2 * S) + 2 * c * (ev s * ev S) = 0 := by
    rw [← c1, ← hcoef, ← add_zero (_ + _), ← c2]
    simp only [map_add]
  have hmem : PowerSeries.coeff (k + 1) (t ^ 2 * S) ∈ R :=
    ((truncRing R (k + 1)).mul_mem (pow_mem htm 2) hS) (k + 1) le_rfl
  have hceq : c = -PowerSeries.coeff (k + 1) (t ^ 2 * S) * (2 * ev s * ev S)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hne]
    linear_combination hcoef'
  refine truncRing_succ hs ?_
  rw [← hc, hceq]
  exact R.mul_mem (R.neg_mem hmem) hinv

end Trunc

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] in
/-- Coefficients of a solution of `D² G = z^a W` below order `a` are killed by `d²`; in general
they are controlled by the earlier coefficients of `W`. -/
theorem coeff_mem_of_dd (d : Derivation C F F) (R : Subring F) (hint : ∀ f : F, d (d f) ∈ R → f ∈ R)
    {G W : PowerSeries F} {a : ℕ} (_ha : 0 < a) (h : psD d (psD d G) = z ^ a * W) (k : ℕ)
    (hW : ∀ i, i + a ≤ k → PowerSeries.coeff i W ∈ R) : PowerSeries.coeff k G ∈ R := by
  apply hint
  rw [← coeff_psD, ← coeff_psD, h, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · exact hW _ (by omega)
  · exact R.zero_mem

omit [CharZero C] in
/-- **Coefficientwise induction of Section 4.5, `sec:d2-tangent-adjacent`.** The large components `A, Cc` have
coefficients in `R` through order `N`; the divided small components satisfy
`D² GA = z^j (-(s₁³ Cc) + O(z^{N+1}))`, `D² GC = z^j (-(s₀³ A) + O(z^{N+1}))` with `j > 0`;
then the divided squared lengths `A·GA`, `Cc·GC` have coefficients in `R` through order `N`. -/
theorem trunc_induction (d : Derivation C F F) (R : Subring F)
    (hint : ∀ f : F, d (d f) ∈ R → f ∈ R) {N j : ℕ} (hj : 0 < j)
    {A Cc GA GC s0 s1 RA RC : PowerSeries F}
    (hA : A ∈ truncRing R N) (hC : Cc ∈ truncRing R N)
    (hGA : psD d (psD d GA) = z ^ j * (-(s1 ^ 3 * Cc) + z ^ (N + 1) * RA))
    (hGC : psD d (psD d GC) = z ^ j * (-(s0 ^ 3 * A) + z ^ (N + 1) * RC))
    (hsA : s0 ^ 2 * (A * GA) = 1) (hsC : s1 ^ 2 * (Cc * GC) = 1)
    (hs0 : ev s0 ∈ R) (hs1 : ev s1 ∈ R)
    (hn0 : 2 * ev s0 * ev (A * GA) ≠ 0) (hi0 : (2 * ev s0 * ev (A * GA))⁻¹ ∈ R)
    (hn1 : 2 * ev s1 * ev (Cc * GC) ≠ 0) (hi1 : (2 * ev s1 * ev (Cc * GC))⁻¹ ∈ R) :
    A * GA ∈ truncRing R N ∧ Cc * GC ∈ truncRing R N := by
  have key : ∀ k, k ≤ N → GA ∈ truncRing R k ∧ GC ∈ truncRing R k ∧ s0 ∈ truncRing R k ∧
      s1 ∈ truncRing R k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨mem_truncRing_zero ?_, mem_truncRing_zero ?_, mem_truncRing_zero hs0,
        mem_truncRing_zero hs1⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact coeff_mem_of_dd d R hint hj hGA 0 fun i hi => absurd hi (by omega)
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact coeff_mem_of_dd d R hint hj hGC 0 fun i hi => absurd hi (by omega)
    | succ k ih =>
      intro hk
      obtain ⟨gA, gC, m0, m1⟩ := ih (by omega)
      have hAk : A ∈ truncRing R k := truncRing_mono R (by omega) hA
      have hCk : Cc ∈ truncRing R k := truncRing_mono R (by omega) hC
      have hWA : -(s1 ^ 3 * Cc) + z ^ (N + 1) * RA ∈ truncRing R k :=
        (truncRing R k).add_mem
          ((truncRing R k).neg_mem ((truncRing R k).mul_mem (pow_mem m1 3) hCk))
          (X_pow_mul_mem_truncRing R (by omega) RA)
      have hWC : -(s0 ^ 3 * A) + z ^ (N + 1) * RC ∈ truncRing R k :=
        (truncRing R k).add_mem
          ((truncRing R k).neg_mem ((truncRing R k).mul_mem (pow_mem m0 3) hAk))
          (X_pow_mul_mem_truncRing R (by omega) RC)
      have gA' : GA ∈ truncRing R (k + 1) :=
        truncRing_succ gA (coeff_mem_of_dd d R hint hj hGA (k + 1) fun i hi => hWA i (by omega))
      have gC' : GC ∈ truncRing R (k + 1) :=
        truncRing_succ gC (coeff_mem_of_dd d R hint hj hGC (k + 1) fun i hi => hWC i (by omega))
      have hA1 : A ∈ truncRing R (k + 1) := truncRing_mono R hk hA
      have hC1 : Cc ∈ truncRing R (k + 1) := truncRing_mono R hk hC
      exact ⟨gA', gC',
        truncRing_sqrt m0 ((truncRing R (k + 1)).mul_mem hA1 gA') hsA hn0 hi0,
        truncRing_sqrt m1 ((truncRing R (k + 1)).mul_mem hC1 gC') hsC hn1 hi1⟩
  obtain ⟨gA, gC, -, -⟩ := key N le_rfl
  exact ⟨(truncRing R N).mul_mem hA gA, (truncRing R N).mul_mem hC gC⟩

/-- Antiderivatives of polynomials in characteristic zero. -/
theorem exists_antiderivative (p : Polynomial C) : ∃ q : Polynomial C, Polynomial.derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, Polynomial.derivative_add⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n : C) + 1)), ?_⟩
    have h := Nat.cast_add_one_ne_zero (R := C) n
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp

/-- A function whose second derivative is a polynomial in `ξ` is a polynomial in `ξ`. -/
theorem FlowCoeff.mem_range_of_dd (P : FlowCoeff C F) {f : F}
    (h : P.d (P.d f) ∈ (Polynomial.aeval (R := C) P.ξ).range) :
    f ∈ (Polynomial.aeval (R := C) P.ξ).range := by
  obtain ⟨p, hp'⟩ := h
  have hp : Polynomial.aeval P.ξ p = P.d (P.d f) := hp'
  obtain ⟨q1, rfl⟩ := exists_antiderivative p
  obtain ⟨q, rfl⟩ := exists_antiderivative q1
  have h0 : P.d (P.d (f - Polynomial.aeval P.ξ q)) = 0 := by
    rw [map_sub, map_sub, P.d_aeval, P.d_aeval, hp, sub_self]
  obtain ⟨a, b, hab⟩ := P.exists_aff h0
  refine ⟨q + aff a b, ?_⟩
  show Polynomial.aeval P.ξ (q + aff a b) = f
  rw [map_add, ← hab]; ring

/-- Third derivative of a product whose factors have accelerations `z^a ef`, `z^j eg`. -/
theorem prod_third_split {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) {f g ef eg za zj : R} (hza : D za = 0) (hzj : D zj = 0)
    (hf : D (D f) = za * ef) (hg : D (D g) = zj * eg) :
    D (D (D (f * g))) = zj * (3 * D f * eg + f * D eg) + za * (D ef * g + 3 * ef * D g) := by
  have hf' : D (D f) = 0 * f + za * ef := by rw [hf]; ring
  have hg' : D (D g) = 0 * g + zj * eg := by rw [hg]; ring
  rw [product_third_error D hf' hg']
  simp only [D.leibniz, smul_eq_mul, hza, hzj, map_zero]
  ring

/-- Newtonian forces for the adjacent labelling: vanishing edges `{0,1}`, `{0,2}` with divided
reciprocals `s 0`, `s 1`; exterior reciprocals `ex 0 = {1,2}`, `ex 1 = {0,3}`, `ex 2 = {1,3}`,
`ex 3 = {2,3}` weighted by `w` (`= z^{3n}`). -/
def adjForce {R : Type*} [CommRing R] (s : Fin 2 → R) (ex : Fin 4 → R) (w : R) (f : Fin 4 → R) :
    Fin 4 → R
  | 0 => s 0 ^ 3 * (f 1 - f 0) + s 1 ^ 3 * (f 2 - f 0) + w * (ex 1 ^ 3 * (f 3 - f 0))
  | 1 => s 0 ^ 3 * (f 0 - f 1) + w * (ex 0 ^ 3 * (f 2 - f 1) + ex 2 ^ 3 * (f 3 - f 1))
  | 2 => s 1 ^ 3 * (f 0 - f 2) + w * (ex 0 ^ 3 * (f 1 - f 2) + ex 3 ^ 3 * (f 3 - f 2))
  | 3 => w * (ex 1 ^ 3 * (f 0 - f 3) + ex 2 ^ 3 * (f 1 - f 3) + ex 3 ^ 3 * (f 2 - f 3))

/-- **Divided flow-box system for two adjacent nontrue binaries** `{0,1}` (large plus component),
`{0,2}` (large minus component) of common length order `n`, with `2m = j + 5n`
(Section 4.5, `sec:d2-tangent-adjacent`). -/
structure AdjacentCore (P : FlowCoeff C F) (n j : ℕ) where
  pp : Fin 4 → PowerSeries F
  qq : Fin 4 → PowerSeries F
  s : Fin 2 → PowerSeries F
  ex : Fin 4 → PowerSeries F
  U : C
  hn : 0 < n
  hp_sum : pp 0 + pp 1 + pp 2 + pp 3 = 0
  hq_sum : qq 0 + qq 1 + qq 2 + qq 3 = 0
  hinertia : pp 0 * qq 0 + pp 1 * qq 1 + pp 2 * qq 2 + pp 3 * qq 3 = 1
  hs0 : s 0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * n)
  hs1 : s 1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = z ^ (2 * n)
  hs0_unit : ev (s 0) ≠ 0
  hex0 : ex 0 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1)) = 1
  hex1 : ex 1 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0)) = 1
  hex2 : ex 2 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1)) = 1
  hex3 : ex 3 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2)) = 1
  hU : s 0 + s 1 = z ^ n * (PowerSeries.C (algebraMap C F U) - (ex 0 + ex 1 + ex 2 + ex 3))
  hNp : ∀ i, psD P.d (psD P.d (pp i)) = z ^ (j + 2 * n) * adjForce s ex (z ^ (3 * n)) pp i
  hNq : ∀ i, psD P.d (psD P.d (qq i)) = z ^ (j + 2 * n) * adjForce s ex (z ^ (3 * n)) qq i

omit [CharZero C] [Algebra C F] in
/-- Limiting algebra of the adjacent configuration: inertia and the four exterior squares
(Section 4.5, `sec:d2-tangent-adjacent`). -/
theorem adj_limit_algebra [CharZero F] {x0 x1 x2 x3 y0 y1 y2 y3 : F}
    (hx : x0 + x1 + x2 + x3 = 0) (hy : y0 + y1 + y2 + y3 = 0)
    (hI : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = 1) (e1 : y1 - y0 = 0) (e2 : x2 - x0 = 0) :
    3 * (x3 - x0) * (y3 - y0) - (x1 - x0) * (y3 - y0) - (y2 - y0) * (x3 - x0) -
        (x1 - x0) * (y2 - y0) = 4 ∧
    (x2 - x1) * (y2 - y1) = -((x1 - x0) * (y2 - y0)) ∧
    (x3 - x1) * (y3 - y1) = ((x3 - x0) - (x1 - x0)) * (y3 - y0) ∧
    (x3 - x2) * (y3 - y2) = (x3 - x0) * ((y3 - y0) - (y2 - y0)) := by
  obtain rfl : y1 = y0 := by linear_combination e1
  obtain rfl : x2 = x0 := by linear_combination e2
  obtain rfl : x3 = -(x2 + x1 + x2) := by linear_combination hx
  obtain rfl : y3 = -(y1 + y1 + y2) := by linear_combination hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 4 * hI
  · ring
  · ring
  · ring

namespace AdjacentCore

variable {P : FlowCoeff C F} {n j : ℕ} (K : AdjacentCore P n j)

omit [CharZero C] in
/-- Opposite leading lengths. -/
theorem ev_s1 : ev (K.s 1) = -ev (K.s 0) := by
  have h := congrArg ev K.hU
  simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
  rw [zero_pow (by have := K.hn; omega), zero_mul] at h
  linear_combination h

omit [CharZero C] in
/-- **Division of the two small components** (Section 4.5, `sec:d2-tangent-adjacent`): the small components
`q₁ - q₀`, `p₂ - p₀` are `z^{2n} GA`, `z^{2n} GC`, the large components have accelerations
`O(z^{j+2n})`, and the divided small components have accelerations `z^j` times the force of the
other vanishing edge on the large component of that edge, up to `O(z^{2n})`. -/
theorem reduce (h1 : ev (K.pp 1 - K.pp 0) ≠ 0) (h2 : ev (K.qq 2 - K.qq 0) ≠ 0) :
    ∃ GA GC EA EC RA RC : PowerSeries F,
      K.qq 1 - K.qq 0 = z ^ (2 * n) * GA ∧ (K.pp 1 - K.pp 0) * GA * K.s 0 ^ 2 = 1 ∧
      K.pp 2 - K.pp 0 = z ^ (2 * n) * GC ∧ (K.qq 2 - K.qq 0) * GC * K.s 1 ^ 2 = 1 ∧
      psD P.d (psD P.d (K.pp 1 - K.pp 0)) = z ^ (j + 2 * n) * EA ∧
      psD P.d (psD P.d (K.qq 2 - K.qq 0)) = z ^ (j + 2 * n) * EC ∧
      psD P.d (psD P.d GA) = z ^ j * (-(K.s 1 ^ 3 * (K.qq 2 - K.qq 0)) + z ^ (2 * n) * RA) ∧
      psD P.d (psD P.d GC) = z ^ j * (-(K.s 0 ^ 3 * (K.pp 1 - K.pp 0)) + z ^ (2 * n) * RC) := by
  have hσ1 := K.ev_s1
  have hc0 : ev (K.s 0 ^ 2 * (K.pp 1 - K.pp 0)) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 K.hs0_unit) h1
  have hc1 : ev (K.s 1 ^ 2 * (K.qq 2 - K.qq 0)) ≠ 0 := by
    rw [map_mul, map_pow, hσ1]
    exact mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr K.hs0_unit)) h2
  obtain ⟨GA, hGA⟩ : ∃ GA, GA = (K.s 0 ^ 2 * (K.pp 1 - K.pp 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨GC, hGC⟩ : ∃ GC, GC = (K.s 1 ^ 2 * (K.qq 2 - K.qq 0))⁻¹ := ⟨_, rfl⟩
  have hinvA : K.s 0 ^ 2 * (K.pp 1 - K.pp 0) * GA = 1 := by
    rw [hGA]; exact PowerSeries.mul_inv_cancel _ hc0
  have hinvC : K.s 1 ^ 2 * (K.qq 2 - K.qq 0) * GC = 1 := by
    rw [hGC]; exact PowerSeries.mul_inv_cancel _ hc1
  have hAb : K.qq 1 - K.qq 0 = z ^ (2 * n) * GA := by
    linear_combination (-(K.qq 1 - K.qq 0)) * hinvA + GA * K.hs0
  have hCb : K.pp 2 - K.pp 0 = z ^ (2 * n) * GC := by
    linear_combination (-(K.pp 2 - K.pp 0)) * hinvC + GC * K.hs1
  have hz : (z ^ (2 * n) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  refine ⟨GA, GC,
    adjForce K.s K.ex (z ^ (3 * n)) K.pp 1 - adjForce K.s K.ex (z ^ (3 * n)) K.pp 0,
    adjForce K.s K.ex (z ^ (3 * n)) K.qq 2 - adjForce K.s K.ex (z ^ (3 * n)) K.qq 0,
    -2 * K.s 0 ^ 3 * GA + z ^ n * ((K.ex 0 ^ 3 * (K.qq 2 - K.qq 1) + K.ex 2 ^ 3 * (K.qq 3 - K.qq 1)) -
      K.ex 1 ^ 3 * (K.qq 3 - K.qq 0)),
    -2 * K.s 1 ^ 3 * GC + z ^ n * ((K.ex 0 ^ 3 * (K.pp 1 - K.pp 2) + K.ex 3 ^ 3 * (K.pp 3 - K.pp 2)) -
      K.ex 1 ^ 3 * (K.pp 3 - K.pp 0)),
    hAb, by linear_combination hinvA, hCb, by linear_combination hinvC, ?_, ?_, ?_, ?_⟩
  · rw [map_sub, map_sub, K.hNp 1, K.hNp 0]; ring
  · rw [map_sub, map_sub, K.hNq 2, K.hNq 0]; ring
  · apply mul_left_cancel₀ hz
    have e : z ^ (2 * n) * psD P.d (psD P.d GA) = psD P.d (psD P.d (K.qq 1 - K.qq 0)) := by
      rw [hAb, psD_X_pow_mul, psD_X_pow_mul]
    rw [e, map_sub, map_sub, K.hNq 1, K.hNq 0]
    simp only [adjForce]
    linear_combination (-2 * K.s 0 ^ 3 * z ^ (j + 2 * n)) * hAb
  · apply mul_left_cancel₀ hz
    have e : z ^ (2 * n) * psD P.d (psD P.d GC) = psD P.d (psD P.d (K.pp 2 - K.pp 0)) := by
      rw [hCb, psD_X_pow_mul, psD_X_pow_mul]
    rw [e, map_sub, map_sub, K.hNp 2, K.hNp 0]
    simp only [adjForce]
    linear_combination (-2 * K.s 1 ^ 3 * z ^ (j + 2 * n)) * hCb

/-- **Section 4.5 at the series level**: the divided flow-box system of two adjacent nontrue
binaries yields the leading data `AdjacentLeading P` (all three regimes `j = 0`, `0 < j < n`,
`j ≥ n` of `j = δ - 2n`), given only that the limiting relative positions `h, k, x, y` are not all
constant. Normalisations: `h = (p₁ - p₀)|₀`, `k = (q₂ - q₀)|₀`, `(x, y) = (p₃ - p₀, q₃ - q₀)|₀`,
`β = (z^n r₀₁⁻¹)|₀⁻¹`, `μ = 1`, `ι = 4`, `λ = -1/2` (`j = n`) or `0` (`j > n`). -/
theorem leading (h1 : ev (K.pp 1 - K.pp 0) ≠ 0) (h2 : ev (K.qq 2 - K.qq 0) ≠ 0)
    (hvar : ¬(P.d (ev (K.pp 1 - K.pp 0)) = 0 ∧ P.d (ev (K.qq 2 - K.qq 0)) = 0 ∧
      P.d (ev (K.pp 3 - K.pp 0)) = 0 ∧ P.d (ev (K.qq 3 - K.qq 0)) = 0)) : AdjacentLeading P := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have h2F : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨GA, GC, EA, EC, RA, RC, hAb, hpA, hCb, hpC, eA, eC, eGA, eGC⟩ := K.reduce h1 h2
  have hσ1 := K.ev_s1
  have hn := K.hn
  have hs0u := K.hs0_unit
  have hUK := K.hU
  have dx : P.d (P.d (ev (K.pp 3 - K.pp 0))) = 0 := by
    have e : psD P.d (psD P.d (K.pp 3 - K.pp 0)) = z ^ (j + 2 * n) *
        (adjForce K.s K.ex (z ^ (3 * n)) K.pp 3 - adjForce K.s K.ex (z ^ (3 * n)) K.pp 0) := by
      rw [map_sub, map_sub, K.hNp 3, K.hNp 0]; ring
    have e' := congrArg ev e
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at e'
    exact e'
  have dy : P.d (P.d (ev (K.qq 3 - K.qq 0))) = 0 := by
    have e : psD P.d (psD P.d (K.qq 3 - K.qq 0)) = z ^ (j + 2 * n) *
        (adjForce K.s K.ex (z ^ (3 * n)) K.qq 3 - adjForce K.s K.ex (z ^ (3 * n)) K.qq 0) := by
      rw [map_sub, map_sub, K.hNq 3, K.hNq 0]; ring
    have e' := congrArg ev e
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at e'
    exact e'
  have hx := congrArg ev K.hp_sum
  have hy := congrArg ev K.hq_sum
  have hI := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_zero, map_one] at hx hy hI
  have evAb : ev (K.qq 1) - ev (K.qq 0) = 0 := by
    rw [← map_sub, hAb, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  have evCb : ev (K.pp 2) - ev (K.pp 0) = 0 := by
    rw [← map_sub, hCb, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  obtain ⟨I4, q0, q2, q3⟩ := adj_limit_algebra hx hy hI evAb evCb
  have f0 := congrArg ev K.hex0
  have f1 := congrArg ev K.hex1
  have f2 := congrArg ev K.hex2
  have f3 := congrArg ev K.hex3
  simp only [map_mul, map_pow, map_sub, map_one] at f0 f1 f2 f3
  obtain ⟨n0, r0⟩ := inv_sq_of_mul f0
  obtain ⟨n1, r1⟩ := inv_sq_of_mul f1
  obtain ⟨n2, r2⟩ := inv_sq_of_mul f2
  obtain ⟨n3, r3⟩ := inv_sq_of_mul f3
  -- abstract the main series
  obtain ⟨A, hA⟩ : ∃ A, A = K.pp 1 - K.pp 0 := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = K.qq 2 - K.qq 0 := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = K.s 0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = K.s 1 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = PowerSeries.C (algebraMap C F K.U) -
      (K.ex 0 + K.ex 1 + K.ex 2 + K.ex 3) := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = ev (K.pp 3 - K.pp 0) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = ev (K.qq 3 - K.qq 0) := ⟨_, rfl⟩
  rw [← hA, ← hCc, ← hxd, ← hyd] at hvar
  rw [← hxd] at dx
  rw [← hyd] at dy
  rw [← hA] at h1 hpA eA eGC
  rw [← hCc] at h2 hpC eC eGA
  rw [← hs0] at hpA eGC hσ1 hs0u hUK
  rw [← hs1] at hpC eGA hσ1 hUK
  rw [← hV] at hUK
  obtain ⟨WA, hWA⟩ : ∃ WA, WA = -(s1 ^ 3 * Cc) + z ^ (2 * n) * RA := ⟨_, rfl⟩
  obtain ⟨WC, hWC⟩ : ∃ WC, WC = -(s0 ^ 3 * A) + z ^ (2 * n) * RC := ⟨_, rfl⟩
  have eGA' := eGA
  have eGC' := eGC
  rw [← hWA] at eGA
  rw [← hWC] at eGC
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ev s0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ev A := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ev Cc := ⟨_, rfl⟩
  rw [← hσ] at hσ1 hs0u
  rw [← hh] at h1 hvar
  rw [← hk] at h2 hvar
  have hh' : h = ev (K.pp 1) - ev (K.pp 0) := by rw [hh, hA, map_sub]
  have hk' : k = ev (K.qq 2) - ev (K.qq 0) := by rw [hk, hCc, map_sub]
  have hx' : x = ev (K.pp 3) - ev (K.pp 0) := by rw [hxd, map_sub]
  have hy' : y = ev (K.qq 3) - ev (K.qq 0) := by rw [hyd, map_sub]
  have z0 : ∀ a : ℕ, 0 < a → ev (z ^ a) = 0 := fun a ha => by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have dh : P.d (P.d h) = 0 := by
    have e := congrArg ev eA
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, z0 _ (by omega), zero_mul, ← hh] at e
    exact e
  have dk : P.d (P.d k) = 0 := by
    have e := congrArg ev eC
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, z0 _ (by omega), zero_mul, ← hk] at e
    exact e
  have gA : h * ev GA * σ ^ 2 = 1 := by
    have e := congrArg ev hpA
    rw [map_mul, map_mul, map_pow, map_one, ← hh, ← hσ] at e
    exact e
  have gC : k * ev GC * σ ^ 2 = 1 := by
    have e := congrArg ev hpC
    rw [map_mul, map_mul, map_pow, map_one, ← hk, hσ1, neg_sq] at e
    exact e
  obtain ⟨β, hβ⟩ : ∃ β, β = σ⁻¹ := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := by rw [hβ]; exact inv_ne_zero hs0u
  have hβσ : β * σ = 1 := by rw [hβ]; exact inv_mul_cancel₀ hs0u
  have hσβ : β⁻¹ = σ := by rw [hβ, inv_inv]
  have hB : β ^ 2 * σ ^ 2 = 1 := by linear_combination (β * σ + 1) * hβσ
  have evGA : ev GA = β ^ 2 / h := by
    rw [eq_div_iff h1]
    linear_combination β ^ 2 * gA - h * ev GA * (β * σ + 1) * hβσ
  have evGC : ev GC = β ^ 2 / k := by
    rw [eq_div_iff h2]
    linear_combination β ^ 2 * gC - k * ev GC * (β * σ + 1) * hβσ
  have evWA : ev WA = σ ^ 3 * k := by
    rw [hWA, map_add, map_neg, map_mul, map_mul, map_pow, z0 _ (by omega), zero_mul, hσ1, ← hk]
    ring
  have evWC : ev WC = -(σ ^ 3 * h) := by
    rw [hWC, map_add, map_neg, map_mul, map_mul, map_pow, z0 _ (by omega), zero_mul, ← hσ, ← hh]
    ring
  have aGA : P.d (P.d (ev GA)) = (0 : F) ^ j * (σ ^ 3 * k) := by
    have e := congrArg ev eGA
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X,
      evWA] at e
    exact e
  have aGC : P.d (P.d (ev GC)) = (0 : F) ^ j * (-(σ ^ 3 * h)) := by
    have e := congrArg ev eGC
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X,
      evWC] at e
    exact e
  have hρ0 : ∀ i : Fin 4, (fun i => (ev (K.ex i))⁻¹) i ≠ 0 := by
    intro i
    fin_cases i <;> [exact n0; exact n1; exact n2; exact n3]
  have hρ : (fun i => (ev (K.ex i))⁻¹) (0 : Fin 4) ^ 2 = -(h * k) ∧
      (fun i => (ev (K.ex i))⁻¹) (1 : Fin 4) ^ 2 = x * y ∧
      (fun i => (ev (K.ex i))⁻¹) (2 : Fin 4) ^ 2 = (x - h) * y ∧
      (fun i => (ev (K.ex i))⁻¹) (3 : Fin 4) ^ 2 = x * (y - k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (ev (K.ex 0))⁻¹ ^ 2 = _
      rw [r0, q0, hh', hk']
    · show (ev (K.ex 1))⁻¹ ^ 2 = _
      rw [r1, hx', hy']
    · show (ev (K.ex 2))⁻¹ ^ 2 = _
      rw [r2, q2, hx', hy', hh']
    · show (ev (K.ex 3))⁻¹ ^ 2 = _
      rw [r3, q3, hx', hy', hk']
  have hI4 : 3 * x * y - h * y - k * x - h * k = algebraMap C F 4 := by
    rw [map_ofNat, hh', hk', hx', hy']; exact I4
  rcases Nat.eq_zero_or_pos j with hj | hj
  · -- critical order `δ = 2n`
    rw [hj, pow_zero, one_mul] at aGA aGC
    refine ⟨h, k, β, x, y, 4, K.U, fun i => (ev (K.ex i))⁻¹, h1, h2, hβ0, dh, dk,
      Or.inl ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · rw [← evGA, aGA, map_one, one_mul, hσβ]; ring
    · rw [← evGC, aGC, map_one, one_mul, hσβ]; ring
  · have hj0 : j ≠ 0 := by omega
    rw [zero_pow hj0, zero_mul] at aGA aGC
    rw [evGA] at aGA
    rw [evGC] at aGC
    -- third derivatives of the two divided squared lengths
    have tA := prod_third_split (psD P.d) (psD_X_pow P.d (j + 2 * n)) (psD_X_pow P.d j) eA eGA
    have tC := prod_third_split (psD P.d) (psD_X_pow P.d (j + 2 * n)) (psD_X_pow P.d j) eC eGC
    obtain ⟨Br, hBr⟩ : ∃ Br, Br = (3 * psD P.d A * WA + A * psD P.d WA) -
        (3 * psD P.d Cc * WC + Cc * psD P.d WC) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = V * (s1 - s0) * (A * GA) * (Cc * GC) := ⟨_, rfl⟩
    have hST : A * GA - Cc * GC = z ^ n * T := by
      rw [hT]
      linear_combination (-(A * GA)) * hpC + (Cc * GC) * hpA +
        (A * GA * (Cc * GC) * (s1 - s0)) * hUK
    obtain ⟨Rr, h3⟩ : ∃ Rr, z ^ n * psD P.d (psD P.d (psD P.d T)) =
        z ^ j * Br + z ^ (j + 2 * n) * Rr := by
      refine ⟨(psD P.d EA * GA + 3 * EA * psD P.d GA) - (psD P.d EC * GC + 3 * EC * psD P.d GC), ?_⟩
      have e : psD P.d (psD P.d (psD P.d (A * GA - Cc * GC))) =
          z ^ n * psD P.d (psD P.d (psD P.d T)) := by
        rw [hST, psD_X_pow_mul, psD_X_pow_mul, psD_X_pow_mul]
      rw [← e, map_sub, map_sub, map_sub, tA, tC, hBr]; ring
    have dB : P.d (β ^ 2) * σ ^ 2 + β ^ 2 * (2 * σ * P.d σ) = 0 := by
      have hB' : β ^ 2 * (σ * σ) = 1 := by rw [← hB]; ring
      have e := congrArg P.d hB'
      simp only [P.d.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at e
      linear_combination e
    have evBr : ev Br = 4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2) := by
      have e0 : ev Br = 3 * P.d h * (σ ^ 3 * k) + h * P.d (σ ^ 3 * k) -
          (3 * P.d k * (-(σ ^ 3 * h)) + k * P.d (-(σ ^ 3 * h))) := by
        rw [hBr]
        simp only [map_sub, map_add, map_mul, constantCoeff_psD, map_ofNat]
        rw [evWA, evWC, ← hh, ← hk]
      have e1 : P.d (σ ^ 3 * k) = 3 * σ ^ 2 * P.d σ * k + σ ^ 3 * P.d k := by
        have e : σ ^ 3 * k = σ * σ * σ * k := by ring
        rw [e]; simp only [P.d.leibniz, smul_eq_mul]; ring
      have e2 : P.d (-(σ ^ 3 * h)) = -(3 * σ ^ 2 * P.d σ * h + σ ^ 3 * P.d h) := by
        have e : σ ^ 3 * h = σ * σ * σ * h := by ring
        rw [e]; simp only [map_neg, P.d.leibniz, smul_eq_mul]; ring
      have e3 : P.d (h * k) = h * P.d k + k * P.d h := by
        rw [P.d.leibniz]; simp only [smul_eq_mul]
      rw [e0, e1, e2, e3, hσβ]
      linear_combination (3 * h * k * σ ^ 3) * dB - (6 * h * k * σ ^ 2 * P.d σ) * hB
    have evV : ev V = algebraMap C F K.U -
        (ev (K.ex 0) + ev (K.ex 1) + ev (K.ex 2) + ev (K.ex 3)) := by
      rw [hV]; simp only [map_sub, map_add, PowerSeries.constantCoeff_C]
    have hsum : ∑ i : Fin 4, ((fun i => (ev (K.ex i))⁻¹) i)⁻¹ =
        ev (K.ex 0) + ev (K.ex 1) + ev (K.ex 2) + ev (K.ex 3) := by
      simp only [Fin.sum_univ_four, inv_inv]
    have evSA : ev (A * GA) = β ^ 2 := by
      rw [map_mul, ← hh, evGA]; field_simp
    have evSC : ev (Cc * GC) = β ^ 2 := by
      rw [map_mul, ← hk, evGC]; field_simp
    have evT : ev T = -(β ^ 3 * ev V + β ^ 3 * ev V) := by
      rw [hT, map_mul, map_mul, map_mul, evSA, evSC, map_sub, hσ1, ← hσ]
      linear_combination (-2 * β ^ 3 * ev V) * hβσ
    refine ⟨h, k, β, x, y, 4, K.U, fun i => (ev (K.ex i))⁻¹, h1, h2, hβ0, dh, dk,
      Or.inr ⟨aGA, aGC, dx, dy, hvar, by norm_num, hI4, hρ0, hρ, ?_⟩⟩
    rcases Nat.lt_or_ge j n with hlt | hge
    · refine Or.inl ⟨?_, ?_⟩
      · -- leading coefficient of order `j < n`
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
        have hz : (z ^ j : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
        have hcanc : z ^ (c + 1) * psD P.d (psD P.d (psD P.d T)) = Br + z ^ (2 * n) * Rr := by
          apply mul_left_cancel₀ hz
          have e : z ^ n = z ^ j * z ^ (c + 1) := by
            rw [← pow_add, show n = j + (c + 1) by omega]
          rw [e] at h3
          linear_combination h3
        have e := congrArg ev hcanc
        rw [map_mul, map_add, map_mul, z0 _ (by omega), z0 _ (by omega), zero_mul, zero_mul,
          add_zero] at e
        rw [← evBr]; exact e.symm
      · -- polynomiality of `U - U_ext` for constant leading length
        intro _ _ dβ0
        obtain ⟨b, hb⟩ := P.const β dβ0
        obtain ⟨R, hR⟩ : ∃ R : Subring F,
            R = (Polynomial.aeval (R := C) P.ξ).range.toSubring := ⟨_, rfl⟩
        have hint : ∀ f : F, P.d (P.d f) ∈ R → f ∈ R := by
          intro f hf; rw [hR] at hf ⊢; exact P.mem_range_of_dd hf
        have cR : ∀ a : C, algebraMap C F a ∈ R := by
          intro a; rw [hR]; exact Subalgebra.algebraMap_mem _ a
        have σR : σ ∈ R := by rw [← hσβ, ← hb, ← map_inv₀]; exact cR _
        have hAR : A ∈ truncRing R n := fun i hi =>
          coeff_mem_of_dd P.d R hint (by omega : 0 < j + 2 * n) eA i fun i' hi' =>
            absurd hi' (by omega)
        have hCR : Cc ∈ truncRing R n := fun i hi =>
          coeff_mem_of_dd P.d R hint (by omega : 0 < j + 2 * n) eC i fun i' hi' =>
            absurd hi' (by omega)
        have ez : (z : PowerSeries F) ^ (2 * n) = z ^ (n + 1) * z ^ (n - 1) := by
          rw [← pow_add]; congr 1; omega
        have eGA2 : psD P.d (psD P.d GA) =
            z ^ j * (-(s1 ^ 3 * Cc) + z ^ (n + 1) * (z ^ (n - 1) * RA)) := by
          rw [eGA', ez]; ring
        have eGC2 : psD P.d (psD P.d GC) =
            z ^ j * (-(s0 ^ 3 * A) + z ^ (n + 1) * (z ^ (n - 1) * RC)) := by
          rw [eGC', ez]; ring
        have e0 : 2 * ev s0 * ev (A * GA) = algebraMap C F (2 * b) := by
          rw [evSA, ← hσ, map_mul, map_ofNat, hb]
          linear_combination (2 * β) * hβσ
        have e1 : 2 * ev s1 * ev (Cc * GC) = algebraMap C F (-(2 * b)) := by
          rw [evSC, hσ1, map_neg, map_mul, map_ofNat, hb]
          linear_combination (-2 * β) * hβσ
        have hb0 : b ≠ 0 := by
          rintro rfl; rw [map_zero] at hb; exact hβ0 hb.symm
        obtain ⟨mA, mC⟩ := trunc_induction P.d R hint hj hAR hCR eGA2 eGC2
          (by linear_combination hpA) (by linear_combination hpC)
          (by rw [← hσ]; exact σR) (by rw [hσ1]; exact R.neg_mem σR)
          (by rw [e0]; exact (_root_.map_ne_zero _).mpr (mul_ne_zero two_ne_zero hb0))
          (by rw [e0, ← map_inv₀]; exact cR _)
          (by rw [e1]; exact (_root_.map_ne_zero _).mpr (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hb0)))
          (by rw [e1, ← map_inv₀]; exact cR _)
        have mT : ev T ∈ R := by
          have e : ev T = PowerSeries.coeff n (A * GA - Cc * GC) := by
            rw [hST, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
              PowerSeries.coeff_zero_eq_constantCoeff_apply]
          rw [e]; exact ((truncRing R n).sub_mem mA mC) n le_rfl
        have eV : ev V = algebraMap C F (-(b⁻¹ ^ 3 / 2)) * ev T := by
          rw [evT, map_neg, map_div₀, map_pow, map_inv₀, hb, map_ofNat, hσβ]
          linear_combination (-(ev V) * ((β * σ) ^ 2 + β * σ + 1)) * hβσ
        have mV : ev V ∈ R := by rw [eV]; exact R.mul_mem (cR _) mT
        rw [hR] at mV
        obtain ⟨p, hp⟩ := mV
        refine ⟨p, ?_⟩
        rw [hsum, ← evV]; exact hp.symm
    · -- `j ≥ n`: third derivative of the order-`n` coefficient
      refine Or.inr ⟨if j = n then -(1 / 2) else 0, ?_⟩
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hge
      have hz : (z ^ n : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
      have hcanc : psD P.d (psD P.d (psD P.d T)) = z ^ c * Br + z ^ (c + 2 * n) * Rr := by
        apply mul_left_cancel₀ hz
        have e : z ^ j = z ^ n * z ^ c := by rw [← pow_add, hc]
        have e' : z ^ (j + 2 * n) = z ^ n * z ^ (c + 2 * n) := by
          rw [← pow_add]; congr 1; omega
        rw [e, e'] at h3
        linear_combination h3
      have e := congrArg ev hcanc
      rw [constantCoeff_psD, constantCoeff_psD, constantCoeff_psD, evT, map_add, map_mul, map_mul,
        z0 _ (by omega : 0 < c + 2 * n), zero_mul, add_zero, evBr, evV, ← hsum] at e
      simp only [map_neg, map_add] at e
      by_cases hc0 : c = 0
      · have hjn : j = n := by omega
        rw [hc0, pow_zero, map_one, one_mul] at e
        rw [ite_eq_left hjn, map_neg, map_div₀, map_one, map_ofNat]
        apply mul_left_cancel₀ h2F
        linear_combination -e
      · have hjn : ¬(j = n) := by omega
        rw [z0 _ (by omega : 0 < c), zero_mul] at e
        rw [ite_eq_right hjn, map_zero, zero_mul]
        apply mul_left_cancel₀ h2F
        linear_combination -e

end AdjacentCore

/-! ## The raw inertial model: order count `δ ≥ 2n` and the hypothesis `hlead` -/

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F

omit [CharZero C] in
/-- Newton's equations of the raw model in divided form for the adjacent labelling, up to the
factor `z^{2m - 3n}`. -/
theorem newton_transfer_adj (d : Derivation C F F) (m : ℤ) (n : ℕ) (rr : Fin 6 → LaurentSeries F)
    (s : Fin 2 → PowerSeries F) (ex : Fin 4 → PowerSeries F) (w : PowerSeries F)
    (hw : (HahnSeries.single (n : ℤ) (1 : F)) ^ 3 = ofPS w)
    (h0 : HahnSeries.single (n : ℤ) (1 : F) * rr 0 = ofPS (s 0))
    (h1 : HahnSeries.single (n : ℤ) (1 : F) * rr 1 = ofPS (s 1))
    (h2 : rr 2 = ofPS (ex 1)) (h3 : rr 3 = ofPS (ex 0)) (h4 : rr 4 = ofPS (ex 2))
    (h5 : rr 5 = ofPS (ex 3))
    (f : Fin 4 → LaurentSeries F) (ff : Fin 4 → PowerSeries F) (hf : ∀ i, f i = ofPS (ff i))
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    ∀ i, ofPS (psD d (psD d (ff i))) =
      HahnSeries.single (2 * m - 3 * n) (1 : F) * ofPS (adjForce s ex w ff i) := by
  have hk : (HahnSeries.single (2 * m) (1 : F) : LaurentSeries F) =
      HahnSeries.single (2 * m - 3 * n) (1 : F) * (HahnSeries.single (n : ℤ) (1 : F)) ^ 3 := by
    have e : (2 * m : ℤ) = (2 * m - 3 * n) + ((n : ℤ) + n + n) := by ring
    rw [pow_three', HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_one, mul_one, mul_one, ← e]
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  intro i
  fin_cases i
  · show ofPS (psD d (psD d (ff 0))) = _ * ofPS (adjForce s ex w ff 0)
    rw [← serD2_ofPS, ← hf 0, hN 0, F0, hk]
    simp only [adjForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h0, ← h1, ← h2, ← hw]; ring
  · show ofPS (psD d (psD d (ff 1))) = _ * ofPS (adjForce s ex w ff 1)
    rw [← serD2_ofPS, ← hf 1, hN 1, F1, hk]
    simp only [adjForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h0, ← h3, ← h4, ← hw]; ring
  · show ofPS (psD d (psD d (ff 2))) = _ * ofPS (adjForce s ex w ff 2)
    rw [← serD2_ofPS, ← hf 2, hN 2, F2, hk]
    simp only [adjForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h1, ← h3, ← h5, ← hw]; ring
  · show ofPS (psD d (psD d (ff 3))) = _ * ofPS (adjForce s ex w ff 3)
    rw [← serD2_ofPS, ← hf 3, hN 3, F3, hk]
    simp only [adjForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h2, ← h4, ← h5, ← hw]; ring

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

omit [CharZero C] in
/-- **Order count of Section 4.5** (Section `sec:d2-tangent-adjacent`): two adjacent vanishing lengths `{0,1}` (order
`n > 0`, large plus component) and `{0,2}` (large minus component), the other four reciprocals
regular. Then `2m - 3n ≥ 2n` (the force of the other vanishing edge on the large component enters
the small equation at order `δ`, while the small component is divisible by `z^{2n}`), and the
divided power-series system exists with `2m = j + 5n`. -/
theorem exists_adjacentCore {n : ℕ} (hn : 0 < n)
    (hr0 : (T.rr 0).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → 0 ≤ (T.rr e).orderTop)
    (hlarge1 : (T.p 1 - T.p 0).coeff 0 ≠ 0) (hlarge2 : (T.q 2 - T.q 0).coeff 0 ≠ 0) :
    ∃ (j : ℕ) (K : AdjacentCore P n j), 2 * m = (j : ℤ) + 5 * n ∧
      (∀ i, ofPS (K.pp i) = T.p i) ∧ (∀ i, ofPS (K.qq i) = T.q i) := by
  choose pp hpp using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.p i)).mp (T.hp_reg i)
  choose qq hqq using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.q i)).mp (T.hq_reg i)
  obtain ⟨x2, hx2⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 2 (by decide) (by decide))
  obtain ⟨x3, hx3⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 3 (by decide) (by decide))
  obtain ⟨x4, hx4⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 4 (by decide) (by decide))
  obtain ⟨x5, hx5⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 5 (by decide) (by decide))
  have hXn : HahnSeries.single (n : ℤ) (1 : F) = ofPS (PowerSeries.X ^ n) :=
    (HahnSeries.ofPowerSeries_X_pow n).symm
  have hne : T.rr 0 ≠ 0 := by
    intro h; rw [h, HahnSeries.orderTop_zero] at hr0; exact WithTop.top_ne_coe hr0
  have ho : (T.rr 0).order = -(n : ℤ) := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hne
    rw [hr0] at this; exact_mod_cast this
  have hreg0 : 0 ≤ (HahnSeries.single (n : ℤ) (1 : F) * T.rr 0).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, hr0, ← WithTop.coe_add]
    simp
  obtain ⟨s0, hs0⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hreg0
  have hs0u : ev s0 ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, ← hs0, HahnSeries.coeff_single_mul, one_mul, zero_sub, ← ho]
    exact fun h => hne (HahnSeries.coeff_order_eq_zero.mp h)
  obtain ⟨s1, hs1d⟩ : ∃ s1 : PowerSeries F,
      s1 = PowerSeries.X ^ n * (PowerSeries.C (algebraMap C F T.U) - (x3 + x2 + x4 + x5)) - s0 :=
    ⟨_, rfl⟩
  have hs1 : HahnSeries.single (n : ℤ) (1 : F) * T.rr 1 = ofPS s1 := by
    have hU := T.hU
    rw [Fin.sum_univ_six] at hU
    rw [hs1d, map_sub, map_mul, map_sub, map_add, map_add, map_add, HahnSeries.ofPowerSeries_C,
      ← hx2, ← hx3, ← hx4, ← hx5, ← hs0, ← hXn]
    linear_combination (HahnSeries.single (n : ℤ) (1 : F)) * hU
  have hσ1 : ev s1 = -ev s0 := by
    rw [hs1d, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hn.ne', zero_mul,
      zero_sub]
  have hw : (HahnSeries.single (n : ℤ) (1 : F)) ^ 3 = ofPS (PowerSeries.X ^ (3 * n)) := by
    rw [hXn, ← map_pow, ← pow_mul, mul_comm n 3]
  have np := newton_transfer_adj P.d m n T.rr ![s0, s1] ![x3, x2, x4, x5] (PowerSeries.X ^ (3 * n))
    hw hs0 hs1 hx2 hx3 hx4 hx5 T.p pp hpp T.hNp
  have nq := newton_transfer_adj P.d m n T.rr ![s0, s1] ![x3, x2, x4, x5] (PowerSeries.X ^ (3 * n))
    hw hs0 hs1 hx2 hx3 hx4 hx5 T.q qq hqq T.hNq
  have hZ0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have hZ1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have hZ2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have hZ3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have hZ4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have hZ5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hX2 : ofPS (PowerSeries.X ^ (2 * n)) = (HahnSeries.single (n : ℤ) (1 : F)) ^ 2 := by
    rw [hXn, ← map_pow, ← pow_mul, mul_comm n 2]
  have hs0eq : s0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = PowerSeries.X ^ (2 * n) := by
    apply ofPS_injective
    rw [hX2]
    simp only [map_mul, map_pow, map_sub]
    rw [← hpp 0, ← hpp 1, ← hqq 0, ← hqq 1, ← hs0]
    linear_combination (HahnSeries.single (n : ℤ) (1 : F)) ^ 2 * hZ0
  have hs1eq : s1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = PowerSeries.X ^ (2 * n) := by
    apply ofPS_injective
    rw [hX2]
    simp only [map_mul, map_pow, map_sub]
    rw [← hpp 0, ← hpp 2, ← hqq 0, ← hqq 2, ← hs1]
    linear_combination (HahnSeries.single (n : ℤ) (1 : F)) ^ 2 * hZ1
  have ha1 : ev (pp 1) - ev (pp 0) ≠ 0 := by
    rw [← map_sub, ← coeff_zero_ofPowerSeries, map_sub, ← hpp 1, ← hpp 0]; exact hlarge1
  have hc1 : ev (qq 2 - qq 0) ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, map_sub, ← hqq 2, ← hqq 0]; exact hlarge2
  have hs1u : ev s1 ≠ 0 := by rw [hσ1]; exact neg_ne_zero.mpr hs0u
  have hCb0 : ev (pp 2) - ev (pp 0) = 0 := by
    have h := congrArg ev hs1eq
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow (by omega)] at h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs1u)) with h' | h'
    · rw [← map_sub]; exact h'
    · exact absurd h' hc1
  by_cases hk : 0 ≤ 2 * m - 5 * (n : ℤ)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
    have hsκ : (HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) : LaurentSeries F) =
        ofPS (PowerSeries.X ^ (j + 2 * n)) := by
      have e : (2 * m - 3 * (n : ℤ)) = ((j + 2 * n : ℕ) : ℤ) := by push_cast; omega
      rw [e, HahnSeries.ofPowerSeries_X_pow]
    have hsum_p := T.hp_sum
    have hsum_q := T.hq_sum
    have hI := T.hinertia
    rw [Fin.sum_univ_four] at hsum_p hsum_q hI
    refine ⟨j,
      { pp := pp, qq := qq, s := ![s0, s1], ex := ![x3, x2, x4, x5], U := T.U, hn := hn,
        hp_sum := ofPS_injective (by
          simp only [map_add, map_zero]; rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3]; exact hsum_p),
        hq_sum := ofPS_injective (by
          simp only [map_add, map_zero]; rw [← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hsum_q),
        hinertia := ofPS_injective (by
          simp only [map_add, map_mul, map_one]
          rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3, ← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hI),
        hs0 := hs0eq,
        hs1 := hs1eq,
        hs0_unit := hs0u,
        hex0 := ofPS_injective (by
          show ofPS (x3 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 1, ← hpp 2, ← hqq 1, ← hqq 2, ← hx3]; exact hZ3),
        hex1 := ofPS_injective (by
          show ofPS (x2 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 0, ← hpp 3, ← hqq 0, ← hqq 3, ← hx2]; exact hZ2),
        hex2 := ofPS_injective (by
          show ofPS (x4 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 1, ← hpp 3, ← hqq 1, ← hqq 3, ← hx4]; exact hZ4),
        hex3 := ofPS_injective (by
          show ofPS (x5 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 2, ← hpp 3, ← hqq 2, ← hqq 3, ← hx5]; exact hZ5),
        hU := by
          show s0 + s1 = PowerSeries.X ^ n *
            (PowerSeries.C (algebraMap C F T.U) - (x3 + x2 + x4 + x5))
          rw [hs1d]; ring,
        hNp := fun i => ofPS_injective (by rw [np i, hsκ, ← map_mul]),
        hNq := fun i => ofPS_injective (by rw [nq i, hsκ, ← map_mul]) },
      by omega, fun i => (hpp i).symm, fun i => (hqq i).symm⟩
  · exfalso
    rw [not_le] at hk
    obtain ⟨jj, hjj⟩ : ∃ jj : ℕ, (jj : ℤ) = 5 * (n : ℤ) - 2 * m :=
      ⟨(5 * (n : ℤ) - 2 * m).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hjpos : 0 < jj := by omega
    have hc1' : ev (s1 ^ 2 * (qq 2 - qq 0)) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hs1u) hc1
    obtain ⟨GC, hGC⟩ : ∃ GC, GC = (s1 ^ 2 * (qq 2 - qq 0))⁻¹ := ⟨_, rfl⟩
    have hinvC : s1 ^ 2 * (qq 2 - qq 0) * GC = 1 := by
      rw [hGC]; exact PowerSeries.mul_inv_cancel _ hc1'
    have hCb : pp 2 - pp 0 = PowerSeries.X ^ (2 * n) * GC := by
      linear_combination (-(pp 2 - pp 0)) * hinvC + GC * hs1eq
    have n2 : ofPS (psD P.d (psD P.d (pp 2))) = HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) *
        ofPS (s1 ^ 3 * (pp 0 - pp 2) +
          PowerSeries.X ^ (3 * n) * (x3 ^ 3 * (pp 1 - pp 2) + x5 ^ 3 * (pp 3 - pp 2))) := np 2
    have n0 : ofPS (psD P.d (psD P.d (pp 0))) = HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) *
        ofPS (s0 ^ 3 * (pp 1 - pp 0) + s1 ^ 3 * (pp 2 - pp 0) +
          PowerSeries.X ^ (3 * n) * (x2 ^ 3 * (pp 3 - pp 0))) := np 0
    have hD : psD P.d (psD P.d (pp 2)) - psD P.d (psD P.d (pp 0)) =
        PowerSeries.X ^ (2 * n) * psD P.d (psD P.d GC) := by
      rw [← map_sub, ← map_sub, hCb, psD_X_pow_mul, psD_X_pow_mul]
    have e20 : ofPS (PowerSeries.X ^ (2 * n)) * ofPS (psD P.d (psD P.d GC)) =
        HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) *
          ofPS ((s1 ^ 3 * (pp 0 - pp 2) +
              PowerSeries.X ^ (3 * n) * (x3 ^ 3 * (pp 1 - pp 2) + x5 ^ 3 * (pp 3 - pp 2))) -
            (s0 ^ 3 * (pp 1 - pp 0) + s1 ^ 3 * (pp 2 - pp 0) +
              PowerSeries.X ^ (3 * n) * (x2 ^ 3 * (pp 3 - pp 0)))) := by
      rw [← map_mul, ← hD, map_sub, n2, n0, map_sub (HahnSeries.ofPowerSeries ℤ F)]; ring
    have hs : (HahnSeries.single (jj : ℤ) (1 : F) : LaurentSeries F) =
        HahnSeries.single (-(2 * m - 3 * (n : ℤ))) (1 : F) *
          ofPS (PowerSeries.X ^ (2 * n)) := by
      have e : (jj : ℤ) = -(2 * m - 3 * (n : ℤ)) + ((2 * n : ℕ) : ℤ) := by push_cast; omega
      rw [HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single, mul_one, ← e]
    have hs' : (HahnSeries.single (-(2 * m - 3 * (n : ℤ))) (1 : F) : LaurentSeries F) *
        HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) = 1 := by
      rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel]; rfl
    have e2 : PowerSeries.X ^ jj * psD P.d (psD P.d GC) =
        (s1 ^ 3 * (pp 0 - pp 2) +
            PowerSeries.X ^ (3 * n) * (x3 ^ 3 * (pp 1 - pp 2) + x5 ^ 3 * (pp 3 - pp 2))) -
          (s0 ^ 3 * (pp 1 - pp 0) + s1 ^ 3 * (pp 2 - pp 0) +
            PowerSeries.X ^ (3 * n) * (x2 ^ 3 * (pp 3 - pp 0))) := by
      apply ofPS_injective
      rw [map_mul, HahnSeries.ofPowerSeries_X_pow, hs, mul_assoc, e20, ← mul_assoc, hs', one_mul]
    have h := congrArg ev e2
    simp only [map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow hjpos.ne', zero_mul, zero_pow (by omega : 3 * n ≠ 0), zero_mul, zero_mul, hσ1] at h
    have h' : ev s0 ^ 3 * (ev (pp 1) - ev (pp 0)) = 0 := by
      linear_combination h + (2 * ev s0 ^ 3) * hCb0
    exact (mul_ne_zero (pow_ne_zero 3 hs0u) ha1) h'

/-- **Section 4.5 for the raw inertial flow-box model, fixed labelling**: vanishing lengths
`{0,1}` (large plus component) and `{0,2}` (large minus component), the other four reciprocals
regular, limiting relative positions not all constant. Yields `AdjacentLeading P`. -/
theorem adjacentLeading {n : ℕ} (hn : 0 < n)
    (hr0 : (T.rr 0).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → 0 ≤ (T.rr e).orderTop)
    (h1 : T.Pc 1 - T.Pc 0 ≠ 0) (h2 : T.Mc 2 - T.Mc 0 ≠ 0)
    (hvar : ¬(P.d (T.Pc 1 - T.Pc 0) = 0 ∧ P.d (T.Mc 2 - T.Mc 0) = 0 ∧
      P.d (T.Pc 3 - T.Pc 0) = 0 ∧ P.d (T.Mc 3 - T.Mc 0) = 0)) : AdjacentLeading P := by
  obtain ⟨j, K, -, hp, hq⟩ := T.exists_adjacentCore hn hr0 hext
    (by rw [HahnSeries.coeff_sub]; exact h1) (by rw [HahnSeries.coeff_sub]; exact h2)
  refine K.leading ?_ ?_ ?_
  · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h1
  · rw [map_sub, T.ev_eq_Mc (hq 2), T.ev_eq_Mc (hq 0)]; exact h2
  · rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_sub, RingHom.map_sub, T.ev_eq_Pc (hp 1),
      T.ev_eq_Pc (hp 0), T.ev_eq_Mc (hq 2), T.ev_eq_Mc (hq 0), T.ev_eq_Pc (hp 3), T.ev_eq_Mc (hq 3)]
    exact hvar

omit [CharZero C] in
theorem d_diff_of_base (d : Derivation C F F) (f : Fin 4 → F) (h : ∀ i, d (f i - f 0) = 0) :
    ∀ i j, d (f i - f j) = 0 := by
  intro i j
  have e : f i - f j = (f i - f 0) - (f j - f 0) := by ring
  rw [e, map_sub, h, h, sub_zero]

/-- **The hypothesis `hlead` of `adjacent_excluded`** for an inertial tangential model, for every
labelling of the bodies: exactly two zeros, adjacent, give `AdjacentLeading P`. The only input is
`hvar`: the limiting relative positions are not all constant on the divisor (curve image). -/
theorem adjacent_hlead [DecidableEq F]
    (hvar : ¬ ∀ i j : Fin 4, P.d (T.Pc i - T.Pc j) = 0 ∧ P.d (T.Mc i - T.Mc j) = 0) :
    maskCount (fun e => eqMask T.Pc e || eqMask T.Mc e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask T.Pc e || eqMask T.Mc e) = true ∧
        (eqMask T.Pc f || eqMask T.Mc f) = true) → AdjacentLeading P := by
  rintro hcount ⟨e, f, hfe, hfc, he, hf⟩
  obtain ⟨i, j, k, l, ⟨hij, hik, hil, hjk, hjl, hkl⟩, hije, hikf⟩ :=
    exists_adjacent_labels e f hfe hfc
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm_of_ne i j k l hij hik hil hjk hjl hkl
  have em0 : edgeMap σ 0 = e := by
    show edgeOfPair (σ 0) (σ 1) = e
    rw [s0, s1]; exact hije
  have em1 : edgeMap σ 1 = f := by
    show edgeOfPair (σ 0) (σ 2) = f
    rw [s0, s2]; exact hikf
  have hmask : ∀ e', (eqMask (T.relabel σ).Pc e' || eqMask (T.relabel σ).Mc e') =
      (eqMask T.Pc (edgeMap σ e') || eqMask T.Mc (edgeMap σ e')) := fun e' => by
    rw [T.eqMask_relabel_Pc, T.eqMask_relabel_Mc]
  have hother : ∀ e', e' ≠ 0 → e' ≠ 1 →
      ¬((eqMask (T.relabel σ).Pc e' || eqMask (T.relabel σ).Mc e') = true) := by
    intro e' h0 h1 hne
    rw [hmask] at hne
    have h3 := three_le_maskCount (m := fun e => eqMask T.Pc e || eqMask T.Mc e) (a := e) (b := f)
      (c := edgeMap σ e') hfe.symm
      (by rw [← em0]; exact fun h => h0 (edgeMap_injective σ h).symm)
      (by rw [← em1]; exact fun h => h1 (edgeMap_injective σ h).symm) he hf hne
    omega
  have hext' : ∀ e', e' ≠ 0 → e' ≠ 1 → 0 ≤ ((T.relabel σ).rr e').orderTop := by
    intro e' h0 h1
    by_contra hlt
    rw [not_le] at hlt
    exact hother e' h0 h1 (((T.relabel σ).pole_iff e').mp hlt)
  have hp0 : ((T.relabel σ).rr 0).orderTop < 0 :=
    ((T.relabel σ).pole_iff 0).mpr (by rw [hmask, em0]; exact he)
  obtain ⟨n, hn, hr0⟩ := (T.relabel σ).exists_pole_order hp0
  have m0 : (T.relabel σ).Pc 0 = (T.relabel σ).Pc 1 ∨ (T.relabel σ).Mc 0 = (T.relabel σ).Mc 1 :=
    (eqMask_or_iff _ _ 0).mp (by rw [hmask, em0]; exact he)
  have m1 : (T.relabel σ).Pc 0 = (T.relabel σ).Pc 2 ∨ (T.relabel σ).Mc 0 = (T.relabel σ).Mc 2 :=
    (eqMask_or_iff _ _ 1).mp (by rw [hmask, em1]; exact hf)
  have m3 : ¬((T.relabel σ).Pc 1 = (T.relabel σ).Pc 2 ∨ (T.relabel σ).Mc 1 = (T.relabel σ).Mc 2) :=
    fun h => hother 3 (by decide) (by decide) ((eqMask_or_iff _ _ 3).mpr h)
  have back : (∀ i, P.d ((T.relabel σ).Pc i - (T.relabel σ).Pc 0) = 0) →
      (∀ i, P.d ((T.relabel σ).Mc i - (T.relabel σ).Mc 0) = 0) → False := by
    intro hP hM
    apply hvar
    intro a b
    have eP := d_diff_of_base P.d (T.relabel σ).Pc hP (σ.symm a) (σ.symm b)
    have eM := d_diff_of_base P.d (T.relabel σ).Mc hM (σ.symm a) (σ.symm b)
    simp only [relabel_Pc, relabel_Mc, Equiv.apply_symm_apply] at eP eM
    exact ⟨eP, eM⟩
  rcases m0 with a0 | a0 <;> rcases m1 with a1 | a1
  · exact absurd (Or.inl (a0.symm.trans a1)) m3
  · -- `{0,1}` large in minus, `{0,2}` large in plus: exchange the circular components
    refine (T.relabel σ).swap.adjacentLeading hn hr0 hext' ?_ ?_ ?_
    · intro h
      exact m3 (Or.inr ((sub_eq_zero.mp h).trans a1))
    · intro h
      exact m3 (Or.inl (a0.symm.trans (sub_eq_zero.mp h).symm))
    · rintro ⟨c1, c2, c3, c4⟩
      refine back (fun i => ?_) (fun i => ?_)
      · fin_cases i
        · show P.d ((T.relabel σ).Pc 0 - (T.relabel σ).Pc 0) = 0
          rw [sub_self, map_zero]
        · show P.d ((T.relabel σ).Pc 1 - (T.relabel σ).Pc 0) = 0
          rw [a0, sub_self, map_zero]
        · exact c2
        · exact c4
      · fin_cases i
        · show P.d ((T.relabel σ).Mc 0 - (T.relabel σ).Mc 0) = 0
          rw [sub_self, map_zero]
        · exact c1
        · show P.d ((T.relabel σ).Mc 2 - (T.relabel σ).Mc 0) = 0
          rw [a1, sub_self, map_zero]
        · exact c3
  · refine (T.relabel σ).adjacentLeading hn hr0 hext' ?_ ?_ ?_
    · intro h
      exact m3 (Or.inl ((sub_eq_zero.mp h).trans a1))
    · intro h
      exact m3 (Or.inr (a0.symm.trans (sub_eq_zero.mp h).symm))
    · rintro ⟨c1, c2, c3, c4⟩
      refine back (fun i => ?_) (fun i => ?_)
      · fin_cases i
        · show P.d ((T.relabel σ).Pc 0 - (T.relabel σ).Pc 0) = 0
          rw [sub_self, map_zero]
        · exact c1
        · show P.d ((T.relabel σ).Pc 2 - (T.relabel σ).Pc 0) = 0
          rw [a1, sub_self, map_zero]
        · exact c3
      · fin_cases i
        · show P.d ((T.relabel σ).Mc 0 - (T.relabel σ).Mc 0) = 0
          rw [sub_self, map_zero]
        · show P.d ((T.relabel σ).Mc 1 - (T.relabel σ).Mc 0) = 0
          rw [a0, sub_self, map_zero]
        · exact c2
        · exact c4
  · exact absurd (Or.inr (a0.symm.trans a1)) m3

/-- **`hAdjacent` of `no_complementary_pole`** for an inertial tangential model (`P := T.Pc`,
`M := T.Mc`), conditional only on `hvar`. -/
theorem hAdjacent [DecidableEq F]
    (hvar : ¬ ∀ i j : Fin 4, P.d (T.Pc i - T.Pc j) = 0 ∧ P.d (T.Mc i - T.Mc j) = 0) :
    maskCount (fun e => eqMask T.Pc e || eqMask T.Mc e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask T.Pc e || eqMask T.Mc e) = true ∧
        (eqMask T.Pc f || eqMask T.Mc f) = true) → False :=
  adjacent_excluded P T.Pc T.Mc (T.adjacent_hlead hvar)

end TangentInertialModel

end Core

end DimTwoTangent
end Saari.EqualMass
