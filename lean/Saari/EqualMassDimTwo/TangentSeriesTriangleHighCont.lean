import Saari.EqualMassDimTwo.TangentSeriesTriangleHighBranch

/-!
# Equal-Mass (`no_dim_two`): continuation of divided coefficients (`0 sorry`)

`saari_equal_mass.tex` Section 4.2 at the level of formal series in `z` over the coefficient field:
for a subring `O ⊆ F` (the holomorphic elements at a point, `RegRing.O`), `coeffLe O N` is the ring
of power series whose coefficients of order `≤ N` lie in `O`.  It is stable under

* multiplication by `z^k` with a gain of `k` orders (`coeffLe_X_pow_mul`),
* inverses (`coeffLe_of_mul_eq_one`) and inverse square roots (`coeffLe_of_sq_mul_eq_one`) of
  series with unit constant term,
* two-fold integration in fast time (`RegRing.coeffLe_of_psD2`): this is the step "each
  coefficient equation is two integrations of a known source".
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

section CoeffLe

variable {F : Type*} [Field F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- power series whose coefficients of order `≤ N` lie in `O`. -/
def coeffLe (O : Subring F) (N : ℕ) : Subring (PowerSeries F) where
  carrier := {f | ∀ n ≤ N, PowerSeries.coeff n f ∈ O}
  mul_mem' := by
    intro f g hf hg n hn
    rw [PowerSeries.coeff_mul]
    refine O.sum_mem fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact O.mul_mem (hf _ (by omega)) (hg _ (by omega))
  one_mem' := by
    intro n _
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' := by
    intro f g hf hg n hn
    rw [map_add]; exact O.add_mem (hf n hn) (hg n hn)
  zero_mem' := by
    intro n _
    rw [map_zero]; exact O.zero_mem
  neg_mem' := by
    intro f hf n hn
    rw [map_neg]; exact O.neg_mem (hf n hn)

variable {O : Subring F}

theorem mem_coeffLe {N : ℕ} {f : PowerSeries F} :
    f ∈ coeffLe O N ↔ ∀ n ≤ N, PowerSeries.coeff n f ∈ O := Iff.rfl

theorem coeffLe_mono {N N' : ℕ} (h : N ≤ N') {f : PowerSeries F} (hf : f ∈ coeffLe O N') :
    f ∈ coeffLe O N := fun n hn => hf n (le_trans hn h)

theorem coeffLe_zero_iff {f : PowerSeries F} : f ∈ coeffLe O 0 ↔ ev f ∈ O := by
  rw [mem_coeffLe]
  constructor
  · intro h
    have := h 0 le_rfl
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  · intro h n hn
    obtain rfl : n = 0 := by omega
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeffLe_C {N : ℕ} {a : F} (ha : a ∈ O) : PowerSeries.C a ∈ coeffLe O N := by
  intro n _
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact ha
  · exact O.zero_mem

/-- multiplication by `z^k` gains `k` orders. -/
theorem coeffLe_X_pow_mul {N k : ℕ} {f : PowerSeries F} (hf : f ∈ coeffLe O N) :
    z ^ k * f ∈ coeffLe O (N + k) := by
  intro n hn
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact hf _ (by omega)
  · exact O.zero_mem

/-- terms of order `> N` are invisible. -/
theorem coeffLe_X_pow_mul_of_lt {N k : ℕ} (h : N < k) (f : PowerSeries F) :
    z ^ k * f ∈ coeffLe O N := by
  intro n hn
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · exact O.zero_mem

/-- inverses of series with unit constant term. -/
theorem coeffLe_of_mul_eq_one {N : ℕ} {f g : PowerSeries F} (h : f * g = 1)
    (hf : f ∈ coeffLe O N) (hu : (ev f)⁻¹ ∈ O) : g ∈ coeffLe O N := by
  have hf0 : ev f ≠ 0 := by
    intro h0
    have := congrArg ev h
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have e := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at e
    simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
    have e2 : PowerSeries.coeff n g = (ev f)⁻¹ * (PowerSeries.coeff n (1 : PowerSeries F) -
        ∑ k ∈ range n, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - (k + 1)) g) := by
      rw [← e]; field_simp; ring
    rw [e2]
    refine O.mul_mem hu (O.sub_mem ((coeffLe O N).one_mem n hn) (O.sum_mem fun k hk => ?_))
    have hk' := Finset.mem_range.mp hk
    exact O.mul_mem (hf _ (by omega)) (ih _ (by omega) (by omega))

/-- inverse square roots: `s² Q = 1`, `Q` known, `s(0)` a unit of `O`. -/
theorem coeffLe_of_sq_mul_eq_one {N : ℕ} {s Q : PowerSeries F} (h : s ^ 2 * Q = 1)
    (hQ : Q ∈ coeffLe O N) (hs : ev s ∈ O) (hsi : (ev s)⁻¹ ∈ O) (h2 : (2 : F)⁻¹ ∈ O)
    (h2ne : (2 : F) ≠ 0) : s ∈ coeffLe O N := by
  have hev := congrArg ev h
  rw [map_mul, map_pow, map_one] at hev
  have hs0 : ev s ≠ 0 := by
    intro h0; rw [h0] at hev; simp at hev
  have hQi : (ev Q)⁻¹ ∈ O := by
    have : (ev Q)⁻¹ = ev s ^ 2 := by
      rw [inv_eq_iff_eq_inv]; exact (eq_inv_of_mul_eq_one_right hev)
    rw [this]; exact O.pow_mem hs 2
  have hR : s ^ 2 ∈ coeffLe O N :=
    coeffLe_of_mul_eq_one (by rw [mul_comm]; exact h) hQ hQi
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hs
    · have e := hR (m + 1) hn
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ'] at e
      simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
      have hsum : ∑ k ∈ range m, PowerSeries.coeff (k + 1) s *
          PowerSeries.coeff (m + 1 - (k + 1)) s ∈ O := O.sum_mem fun k hk => by
        have hk' := Finset.mem_range.mp hk
        exact O.mul_mem (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
      have e2 : PowerSeries.coeff (m + 1) s = (2 : F)⁻¹ * (ev s)⁻¹ *
          ((∑ k ∈ range m, PowerSeries.coeff (k + 1) s * PowerSeries.coeff (m + 1 - (k + 1)) s +
            ev s * PowerSeries.coeff (m + 1) s + PowerSeries.coeff (m + 1) s * ev s) -
          ∑ k ∈ range m, PowerSeries.coeff (k + 1) s * PowerSeries.coeff (m + 1 - (k + 1)) s) := by
        field_simp; ring
      rw [e2]
      exact O.mul_mem (O.mul_mem h2 hsi) (O.sub_mem e hsum)

end CoeffLe

section Integ

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀)

omit [CharZero C] in
/-- **Two integrations of a known source** (TeX Section 4.2). -/
theorem RegRing.coeffLe_of_psD2 {N : ℕ} {f : PowerSeries F}
    (h : psD P.d (psD P.d f) ∈ coeffLe R.O N) : f ∈ coeffLe R.O N := by
  intro n hn
  have := h n hn
  rw [coeff_psD, coeff_psD] at this
  exact R.integ2 this

omit [CharZero C] in
theorem RegRing.coeffLe_psD {N : ℕ} {f : PowerSeries F} (h : f ∈ coeffLe R.O N) :
    psD P.d f ∈ coeffLe R.O N := by
  intro n hn
  rw [coeff_psD]
  exact R.deriv _ (h n hn)

end Integ

end DimTwoTangent
end Saari.EqualMass
