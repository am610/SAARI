import Saari.EqualMassDimTwo.TangentSeriesTriangleHighCont
import Saari.EqualMassDimTwo.TangentSeriesTriangleTrue2

/-!
# Equal-Mass (`no_dim_two`): TeX Section 4.13 with `j > ℓ` (`0 sorry`)

`saari_equal_mass.tex` Section 4.13 (`sec:d2-tangent-true-triangle`), the far regime `j = δ - 2ℓ > ℓ` of a
triangle `{0,1,2}` with true pair `{0,1}`, from the divided series system
`TriCore P t ℓ 0 (2ℓ + j)`:

* `TriCore.far_div`: the divided Newton equations of `A, B, Cs, H` and of the separations of the
  third body from the exterior body, with EXPLICIT interior parts; the exterior forces enter at
  relative order `≥ t + 3ℓ`;
* `far_cont`: continuation (TeX Section 4.2) of all divided interior coefficients through order
  `t + 3ℓ ≥ s + e` at a point of a `RegRing` where `h B ≠ 0`;
* `TriCore.far_false`: `(β³ ν)''' = 0` gives `Cs ∝ B` (`prop_of_third_derivative_zero`), the frame
  constants `P₃ Q₀ = -1/4`, the exterior squares `w (w - h/3)` (twice), `w (w + 2h/3)`, the order
  `0` comparison (`hreg0`) and the order `e = min (2ℓ, 2t)` comparison (`hrege`, purely formal
  expansion of the two opposite exterior reciprocals of the true pair) feed
  `true_triangle_exterior`.

Main statements: `TriCore.far_false`, `trueTriangleFar`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset Polynomial

section Far

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)
local notation "ι" => algebraMap C F

/-- membership in a subring by structural recursion on the expression. -/
local macro "far_mem" : tactic =>
  `(tactic| repeat' (first
    | assumption
    | apply pow_mem
    | apply add_mem
    | apply sub_mem
    | apply neg_mem
    | apply mul_mem))

omit [CharZero C] in
/-- **Divided Newton equations of Section 4.13 with explicit interior parts** (`a = 0`,
`b = 2ℓ + j`): `(p₁ - p₀, q₁ - q₀) = (z^{2ℓ} A, z^{2t} B)`, `(p₂ - p₀, q₂ - q₀) = (H, z^{2s} Cs)`. -/
theorem TriCore.far_div {P : FlowCoeff C F} {t ℓ j : ℕ} (K : TriCore P t ℓ 0 (0 + 2 * ℓ + j))
    (hℓ : 0 < ℓ) (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0) :
    ∃ A B Cs YB YH YA YC YP YQ : PowerSeries F,
      K.pp 1 - K.pp 0 = z ^ (2 * ℓ) * A ∧ K.qq 1 - K.qq 0 = z ^ (2 * t) * B ∧
      K.qq 2 - K.qq 0 = z ^ (2 * (t + ℓ)) * Cs ∧ B * A * K.τ 0 ^ 2 = 1 ∧
      (K.pp 2 - K.pp 0) * Cs * K.τ 1 ^ 2 = 1 ∧
      K.τ 2 ^ 2 * ((K.pp 2 - K.pp 0 - z ^ (2 * ℓ) * A) * (z ^ (2 * ℓ) * Cs - B)) = 1 ∧
      psD P.d (psD P.d B) = z ^ (j + 2 * ℓ) *
        (-((2 * K.τ 0 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * B) +
          ((z ^ ℓ * K.τ 2) ^ 3 - K.τ 1 ^ 3) * (z ^ (2 * ℓ) * Cs) + z ^ (t + 3 * ℓ) * YB) ∧
      psD P.d (psD P.d (K.pp 2 - K.pp 0)) = z ^ (j + 2 * ℓ) *
        (-(2 * K.τ 1 ^ 3 * (K.pp 2 - K.pp 0)) +
          (z ^ ℓ * K.τ 2) ^ 3 * (z ^ (2 * ℓ) * A - (K.pp 2 - K.pp 0)) -
          K.τ 0 ^ 3 * (z ^ (2 * ℓ) * A) + z ^ (3 * (t + ℓ)) * YH) ∧
      psD P.d (psD P.d A) = z ^ j *
        (-(K.τ 1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (2 * ℓ) * (-(2 * K.τ 0 ^ 3 * A) +
          z ^ ℓ * K.τ 2 ^ 3 * (K.pp 2 - K.pp 0 - z ^ (2 * ℓ) * A)) + z ^ (3 * t + 3 * ℓ) * YA) ∧
      psD P.d (psD P.d Cs) = z ^ j *
        (-(K.τ 0 ^ 3 * B) + z ^ (2 * ℓ) * (z ^ ℓ * K.τ 2 ^ 3 * B -
          (2 * K.τ 1 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * Cs) + z ^ (t + 3 * ℓ) * YC) ∧
      psD P.d (psD P.d (K.pp 3 - K.pp 2)) = z ^ (j + 2 * ℓ) *
        (K.τ 1 ^ 3 * (K.pp 2 - K.pp 0) -
          (z ^ ℓ * K.τ 2) ^ 3 * (z ^ (2 * ℓ) * A - (K.pp 2 - K.pp 0)) +
          z ^ (3 * (t + ℓ)) * YP) ∧
      psD P.d (psD P.d (K.qq 3 - K.qq 2)) = z ^ (j + 2 * ℓ) *
        (K.τ 1 ^ 3 * (z ^ (2 * (t + ℓ)) * Cs) -
          (z ^ ℓ * K.τ 2) ^ 3 * (z ^ (2 * t) * B - z ^ (2 * (t + ℓ)) * Cs) +
          z ^ (3 * (t + ℓ)) * YQ) := by
  obtain ⟨A, B, Cs, -, -, -, -, hA, hB, hC, hAB, hHC, h3, -, -, -, -⟩ := K.true_div hℓ hh h01
  have hzb : (z : PowerSeries F) ^ (0 + 2 * ℓ + j) = z ^ (j + 2 * ℓ) := by congr 1; omega
  have hNp : ∀ i, psD P.d (psD P.d (K.pp i)) =
      z ^ (j + 2 * ℓ) * triForce (triT K.τ (z ^ ℓ)) K.ex (z ^ (3 * (t + ℓ))) K.pp i := fun i => by
    have := K.hNp i
    rw [pow_zero, one_mul] at this
    rw [this, hzb]
  have hNq : ∀ i, psD P.d (psD P.d (K.qq i)) =
      z ^ (j + 2 * ℓ) * triForce (triT K.τ (z ^ ℓ)) K.ex (z ^ (3 * (t + ℓ))) K.qq i := fun i => by
    have := K.hNq i
    rw [pow_zero, one_mul] at this
    rw [this, hzb]
  have hz2t : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hz2l : (z ^ (2 * ℓ) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hz2s : (z ^ (2 * (t + ℓ)) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  refine ⟨A, B, Cs,
    K.ex 1 ^ 3 * (K.qq 3 - K.qq 1) - K.ex 0 ^ 3 * (K.qq 3 - K.qq 0),
    K.ex 2 ^ 3 * (K.pp 3 - K.pp 2) - K.ex 0 ^ 3 * (K.pp 3 - K.pp 0),
    K.ex 1 ^ 3 * (K.pp 3 - K.pp 1) - K.ex 0 ^ 3 * (K.pp 3 - K.pp 0),
    K.ex 2 ^ 3 * (K.qq 3 - K.qq 2) - K.ex 0 ^ 3 * (K.qq 3 - K.qq 0),
    (K.ex 0 ^ 3 * (K.pp 0 - K.pp 3) + K.ex 1 ^ 3 * (K.pp 1 - K.pp 3) +
      K.ex 2 ^ 3 * (K.pp 2 - K.pp 3)) - K.ex 2 ^ 3 * (K.pp 3 - K.pp 2),
    (K.ex 0 ^ 3 * (K.qq 0 - K.qq 3) + K.ex 1 ^ 3 * (K.qq 1 - K.qq 3) +
      K.ex 2 ^ 3 * (K.qq 2 - K.qq 3)) - K.ex 2 ^ 3 * (K.qq 3 - K.qq 2),
    hA, hB, hC, hAB, hHC, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hz2t
    have e : z ^ (2 * t) * psD P.d (psD P.d B) = psD P.d (psD P.d (K.qq 1 - K.qq 0)) := by
      rw [hB, psD_X_pow_mul, psD_X_pow_mul]
    rw [e, map_sub, map_sub, hNq 1, hNq 0]
    simp only [triForce, triT]
    linear_combination z ^ (j + 2 * ℓ) * ((-2 * K.τ 0 ^ 3 - (z ^ ℓ * K.τ 2) ^ 3) * hB +
      (-K.τ 1 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * hC)
  · rw [map_sub, map_sub, hNp 2, hNp 0]
    simp only [triForce, triT]
    linear_combination z ^ (j + 2 * ℓ) * ((z ^ ℓ * K.τ 2) ^ 3 - K.τ 0 ^ 3) * hA
  · apply mul_left_cancel₀ hz2l
    have e : z ^ (2 * ℓ) * psD P.d (psD P.d A) = psD P.d (psD P.d (K.pp 1 - K.pp 0)) := by
      rw [hA, psD_X_pow_mul, psD_X_pow_mul]
    rw [e, map_sub, map_sub, hNp 1, hNp 0]
    simp only [triForce, triT]
    linear_combination z ^ (j + 2 * ℓ) * (-(2 * K.τ 0 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3)) * hA
  · apply mul_left_cancel₀ hz2s
    have e : z ^ (2 * (t + ℓ)) * psD P.d (psD P.d Cs) =
        psD P.d (psD P.d (K.qq 2 - K.qq 0)) := by
      rw [hC, psD_X_pow_mul, psD_X_pow_mul]
    rw [e, map_sub, map_sub, hNq 2, hNq 0]
    simp only [triForce, triT]
    linear_combination z ^ (j + 2 * ℓ) * (((z ^ ℓ * K.τ 2) ^ 3 - K.τ 0 ^ 3) * hB +
      (-2 * K.τ 1 ^ 3 - (z ^ ℓ * K.τ 2) ^ 3) * hC)
  · rw [map_sub, map_sub, hNp 3, hNp 2]
    simp only [triForce, triT]
    linear_combination (-(z ^ (j + 2 * ℓ) * (z ^ ℓ * K.τ 2) ^ 3)) * hA
  · rw [map_sub, map_sub, hNq 3, hNq 2]
    simp only [triForce, triT]
    linear_combination z ^ (j + 2 * ℓ) * (K.τ 1 ^ 3 * hC - (z ^ ℓ * K.τ 2) ^ 3 * (hB - hC))

omit [CharZero C] [Algebra C F] in
private lemma far_X_mem (O : Subring F) (N : ℕ) : (z : PowerSeries F) ∈ coeffLe O N := by
  intro n _
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact O.one_mem
  · exact O.zero_mem

omit [CharZero C] [Algebra C F] in
private lemma far_two_mem (O : Subring F) (N : ℕ) : (2 : PowerSeries F) ∈ coeffLe O N := by
  rw [← one_add_one_eq_two]; exact add_mem (one_mem _) (one_mem _)

omit [CharZero C] in
/-- one step of the continuation: two integrations of a source of positive order whose exterior
part is not yet visible. -/
private lemma far_gain {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀) {N c r : ℕ}
    {W X Y : PowerSeries F} (h : psD P.d (psD P.d W) = z ^ c * (X + z ^ r * Y)) (hc : 0 < c)
    (hr : N < r) (hX : X ∈ coeffLe R.O N) : W ∈ coeffLe R.O (N + 1) :=
  R.coeffLe_of_psD2 (by
    rw [h]
    exact coeffLe_mono (by omega)
      (coeffLe_X_pow_mul (k := c) (add_mem hX (coeffLe_X_pow_mul_of_lt hr _))))

omit [CharZero C] in
private lemma far_tau_base {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀) {s y : F}
    (h : s ^ 2 * y = 1) (hy : y ∈ R.O) (hyi : y⁻¹ ∈ R.O) : s ∈ R.O ∧ s⁻¹ ∈ R.O := by
  have e : s ^ 2 = y⁻¹ := eq_inv_of_mul_eq_one_left h
  have hs : s ∈ R.O := R.sqrt s (by rw [e]; exact hyi) (by rw [e, inv_inv]; exact hy)
  refine ⟨hs, ?_⟩
  have e2 : s⁻¹ = s * y := inv_eq_of_mul_eq_one_right (by linear_combination h)
  rw [e2]; exact mul_mem hs hy

omit [CharZero C] [Algebra C F] in
private lemma far_inv_sq_eq {x y : F} (h : x ^ 2 * y = 1) : x⁻¹ ^ 2 = y := by
  rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h

/-- **Continuation of the divided true triangle** (TeX Section 4.2 applied to Section 4.13,
`sec:d2-tangent-true-triangle`): if the leading data are holomorphic at the point and the three leading divided
lengths are units, all divided interior coefficients through order `t + 3ℓ` (before any exterior
force enters) are holomorphic. -/
theorem far_cont {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀) {t ℓ j : ℕ} (hj : 0 < j)
    {H A B Cs τ0 τ1 τ2 YB YH YA YC : PowerSeries F}
    (hs0 : B * A * τ0 ^ 2 = 1) (hs1 : H * Cs * τ1 ^ 2 = 1)
    (hs2 : τ2 ^ 2 * ((H - z ^ (2 * ℓ) * A) * (z ^ (2 * ℓ) * Cs - B)) = 1)
    (eB : psD P.d (psD P.d B) = z ^ (j + 2 * ℓ) *
        (-((2 * τ0 ^ 3 + (z ^ ℓ * τ2) ^ 3) * B) +
          ((z ^ ℓ * τ2) ^ 3 - τ1 ^ 3) * (z ^ (2 * ℓ) * Cs) + z ^ (t + 3 * ℓ) * YB))
    (eH : psD P.d (psD P.d H) = z ^ (j + 2 * ℓ) *
        (-(2 * τ1 ^ 3 * H) + (z ^ ℓ * τ2) ^ 3 * (z ^ (2 * ℓ) * A - H) -
          τ0 ^ 3 * (z ^ (2 * ℓ) * A) + z ^ (3 * (t + ℓ)) * YH))
    (eA : psD P.d (psD P.d A) = z ^ j *
        (-(τ1 ^ 3 * H) + z ^ (2 * ℓ) * (-(2 * τ0 ^ 3 * A) +
          z ^ ℓ * τ2 ^ 3 * (H - z ^ (2 * ℓ) * A)) + z ^ (3 * t + 3 * ℓ) * YA))
    (eC : psD P.d (psD P.d Cs) = z ^ j *
        (-(τ0 ^ 3 * B) + z ^ (2 * ℓ) * (z ^ ℓ * τ2 ^ 3 * B -
          (2 * τ1 ^ 3 + (z ^ ℓ * τ2) ^ 3) * Cs) + z ^ (t + 3 * ℓ) * YC))
    (hH0 : ev H ∈ R.O) (hA0 : ev A ∈ R.O) (hB0 : ev B ∈ R.O) (hC0 : ev Cs ∈ R.O)
    (h0 : ev τ0 ∈ R.O) (h0i : (ev τ0)⁻¹ ∈ R.O) (h1 : ev τ1 ∈ R.O) (h1i : (ev τ1)⁻¹ ∈ R.O)
    (h2 : ev τ2 ∈ R.O) (h2i : (ev τ2)⁻¹ ∈ R.O) :
    ∀ N, N ≤ t + 3 * ℓ → H ∈ coeffLe R.O N ∧ A ∈ coeffLe R.O N ∧ B ∈ coeffLe R.O N ∧
      Cs ∈ coeffLe R.O N ∧ τ0 ∈ coeffLe R.O N ∧ τ1 ∈ coeffLe R.O N ∧ τ2 ∈ coeffLe R.O N := by
  have h2ne : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have h2O : (2 : F)⁻¹ ∈ R.O := by
    have := R.const (2⁻¹ : C)
    rwa [map_inv₀, map_ofNat] at this
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨coeffLe_zero_iff.mpr hH0, coeffLe_zero_iff.mpr hA0, coeffLe_zero_iff.mpr hB0,
      coeffLe_zero_iff.mpr hC0, coeffLe_zero_iff.mpr h0, coeffLe_zero_iff.mpr h1,
      coeffLe_zero_iff.mpr h2⟩
  | succ N ih =>
    intro hN
    obtain ⟨hH, hA, hB, hC, hτ0, hτ1, hτ2⟩ := ih (by omega)
    have hz : (z : PowerSeries F) ∈ coeffLe R.O N := far_X_mem _ _
    have h2m : (2 : PowerSeries F) ∈ coeffLe R.O N := far_two_mem _ _
    have hB' : B ∈ coeffLe R.O (N + 1) := far_gain R eB (by omega) (by omega) (by far_mem)
    have hH' : H ∈ coeffLe R.O (N + 1) := far_gain R eH (by omega) (by omega) (by far_mem)
    have hA' : A ∈ coeffLe R.O (N + 1) := far_gain R eA hj (by omega) (by far_mem)
    have hC' : Cs ∈ coeffLe R.O (N + 1) := far_gain R eC hj (by omega) (by far_mem)
    have hz' : (z : PowerSeries F) ∈ coeffLe R.O (N + 1) := far_X_mem _ _
    refine ⟨hH', hA', hB', hC', ?_, ?_, ?_⟩
    · exact coeffLe_of_sq_mul_eq_one (by linear_combination hs0) (mul_mem hB' hA') h0 h0i h2O
        h2ne
    · exact coeffLe_of_sq_mul_eq_one (by linear_combination hs1) (mul_mem hH' hC') h1 h1i h2O
        h2ne
    · exact coeffLe_of_sq_mul_eq_one hs2 (by far_mem) h2 h2i h2O h2ne

/-- **TeX Section 4.13, `j > ℓ`** (Section `sec:d2-tangent-true-triangle`), from the divided series system. -/
theorem TriCore.far_false [IsAlgClosed C] {P : FlowCoeff C F} {t ℓ j : ℕ}
    (K : TriCore P t ℓ 0 (0 + 2 * ℓ + j)) (hℓ : 0 < ℓ) (hgt : ℓ < j)
    (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0)
    (hv : P.d (ev (K.pp 2 - K.pp 0)) ≠ 0) : False := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have ht := K.ht
  have hj : 0 < j := by omega
  have hb : 0 < 0 + 2 * ℓ + j := by omega
  obtain ⟨A, B, Cs, YB, YH, YA, YC, YP, YQ, hA, hB, hC, hAB, hHC, h3, eB, eH, eA, eC, eP, eQ⟩ :=
    K.far_div hℓ hh h01
  have z0 : ∀ c : ℕ, 0 < c → ev (z ^ c) = 0 := fun c hc => by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have zz : ∀ (c : ℕ) (X : PowerSeries F), 0 < c → ev (z ^ c * X) = 0 := fun c X hc => by
    rw [map_mul, z0 c hc, zero_mul]
  -- leading values
  obtain ⟨h, hhd⟩ : ∃ h, h = ev (K.pp 2 - K.pp 0) := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = ev A := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = ev B := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = ev Cs := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ev (K.τ 0) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ev (K.τ 2) := ⟨_, rfl⟩
  have hσ1 : ev (K.τ 1) = -σ := by rw [hσ]; exact K.ev_τ1 hℓ
  have hσne : σ ≠ 0 := by rw [hσ]; exact K.hτ_unit 0
  rw [← hhd] at hh hv
  have gAB : B0 * A0 * σ ^ 2 = 1 := by
    have e := congrArg ev hAB
    rw [map_mul, map_mul, map_pow, map_one, ← hB0, ← hA0, ← hσ] at e
    exact e
  have gHC : h * C0 * σ ^ 2 = 1 := by
    have e := congrArg ev hHC
    rw [map_mul, map_mul, map_pow, map_one, ← hhd, ← hC0, hσ1, neg_sq] at e
    exact e
  have g3 : ν ^ 2 * (h * (-B0)) = 1 := by
    have e := congrArg ev h3
    rw [map_mul, map_pow, map_mul, map_sub ev (K.pp 2 - K.pp 0) (z ^ (2 * ℓ) * A),
      map_sub ev (z ^ (2 * ℓ) * Cs) B, zz _ _ (by omega), zz _ _ (by omega),
      sub_zero, zero_sub, map_one, ← hν, ← hhd, ← hB0] at e
    exact e
  have hB0ne : B0 ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at gAB; exact zero_ne_one gAB
  have ddh : P.d (P.d h) = 0 := by
    have e := congrArg ev eH
    rw [constantCoeff_psD, constantCoeff_psD, zz _ _ (by omega), ← hhd] at e
    exact e
  have ddB : P.d (P.d B0) = 0 := by
    have e := congrArg ev eB
    rw [constantCoeff_psD, constantCoeff_psD, zz _ _ (by omega), ← hB0] at e
    exact e
  have ddC : P.d (P.d C0) = 0 := by
    have e := congrArg ev eC
    rw [constantCoeff_psD, constantCoeff_psD, zz _ _ hj, ← hC0] at e
    exact e
  obtain ⟨β, hβ⟩ : ∃ β, β = σ⁻¹ := ⟨_, rfl⟩
  have hβσ : β * σ = 1 := by rw [hβ]; exact inv_mul_cancel₀ hσne
  have hBA : B0 * A0 = β ^ 2 := by
    linear_combination β ^ 2 * gAB - B0 * A0 * (β * σ + 1) * hβσ
  have hhC : h * C0 = β ^ 2 := by
    linear_combination β ^ 2 * gHC - h * C0 * (β * σ + 1) * hβσ
  have hC0ne : C0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at gHC; exact zero_ne_one gHC
  -- the third-derivative identity at order `ℓ < j`
  have h3rd : P.d (P.d (P.d (β ^ 3 * ν))) = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, j = ℓ + (c + 1) := ⟨j - ℓ - 1, by omega⟩
    obtain ⟨V, hV⟩ : ∃ V, V = z ^ t * (PowerSeries.C (ι K.U) -
        (K.ex 0 + K.ex 1 + K.ex 2)) - K.τ 2 := ⟨_, rfl⟩
    have hVs : K.τ 0 + K.τ 1 = z ^ ℓ * V := by rw [hV]; linear_combination K.hU
    obtain ⟨Br, Rr, hR⟩ : ∃ Br Rr, z ^ ℓ * psD P.d (psD P.d (psD P.d
        (V * (K.τ 1 - K.τ 0) * (B * A) * ((K.pp 2 - K.pp 0) * Cs)))) =
        z ^ j * Br + z ^ (j + 2 * ℓ) * Rr := by
      obtain ⟨Rr, hR⟩ := two_products_third P.d eB eA eH eC hAB hHC hVs
      exact ⟨_, Rr, hR⟩
    have hzl : (z ^ ℓ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hcanc : psD P.d (psD P.d (psD P.d
        (V * (K.τ 1 - K.τ 0) * (B * A) * ((K.pp 2 - K.pp 0) * Cs)))) =
        z ^ (c + 1) * (Br + z ^ (2 * ℓ) * Rr) := by
      apply mul_left_cancel₀ hzl
      rw [hR, hc]; ring
    have evV : ev V = -ν := by rw [hV, map_sub, zz _ _ ht, zero_sub, ← hν]
    have evT : ev (V * (K.τ 1 - K.τ 0) * (B * A) * ((K.pp 2 - K.pp 0) * Cs)) =
        β ^ 3 * ν + β ^ 3 * ν := by
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_sub, evV, hσ1, ← hσ, ← hB0, ← hA0,
        ← hhd, ← hC0, hBA, hhC]
      linear_combination (2 * β ^ 3 * ν) * hβσ
    have e := congrArg ev hcanc
    rw [constantCoeff_psD, constantCoeff_psD, constantCoeff_psD, evT, zz _ _ (by omega)] at e
    simp only [map_add] at e
    linear_combination (1 / 2 : F) * e
  -- affine leading functions
  obtain ⟨a₁, b₁, eh⟩ := P.exists_aff ddh
  obtain ⟨a', b', eB0⟩ := P.exists_aff ddB
  obtain ⟨aC, bC, eC0⟩ := P.exists_aff ddC
  have hne1 : ¬(a₁ = 0 ∧ b₁ = 0) := by
    rintro ⟨h1, h2⟩; apply hh; rw [eh, h1, h2, aff_zero_zero, map_zero]
  have hneB : ¬(a' = 0 ∧ b' = 0) := by
    rintro ⟨h1, h2⟩; apply hB0ne; rw [eB0, h1, h2, aff_zero_zero, map_zero]
  have hneC : ¬(aC = 0 ∧ bC = 0) := by
    rintro ⟨h1, h2⟩; apply hC0ne; rw [eC0, h1, h2, aff_zero_zero, map_zero]
  have ha₁ : a₁ ≠ 0 := by
    intro h0; apply hv; rw [eh, P.d_aeval_aff, h0, map_zero]
  have hνsq : (ν⁻¹) ^ 2 = -(h * B0) := by
    rw [inv_pow]; exact inv_eq_of_mul_eq_one_right (by linear_combination g3)
  obtain ⟨κ, hκ0, hκa, hκb⟩ := prop_of_third_derivative_zero P hne1 hneB hneC (ε := β)
    (σ := ν⁻¹) (by rw [map_mul, ← eh, ← eC0]; exact hhC.symm)
    (by rw [map_mul, ← eh, ← eB0]; exact hνsq) (by rw [inv_inv]; exact h3rd)
  have hC0κ : C0 = ι κ * B0 := by
    rw [eC0, eB0, hκa, hκb, aeval_aff, aeval_aff, map_mul, map_mul]; ring
  have hA0κ : A0 = ι κ * h := by
    apply mul_left_cancel₀ hB0ne
    rw [hBA, ← hhC, hC0κ]; ring
  have hικ : ι κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ0
  -- the frame: `P₃ Q₀ = -1/4`, both constant
  have eP1 : ev (K.pp 1) - ev (K.pp 0) = 0 := by rw [← map_sub]; exact h01
  have eQ1 : ev (K.qq 1) - ev (K.qq 0) = 0 := by
    have e := congrArg ev hB
    rw [map_sub, zz _ _ (by omega)] at e
    exact e
  have eQ2 : ev (K.qq 2) - ev (K.qq 0) = 0 := by
    have e := congrArg ev hC
    rw [map_sub, zz _ _ (by omega)] at e
    exact e
  have hhd' : h = ev (K.pp 2) - ev (K.pp 0) := by rw [hhd, map_sub]
  have hps := congrArg ev K.hp_sum
  have hqs := congrArg ev K.hq_sum
  have hin := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_zero, map_one] at hps hqs hin
  have h4 : -4 * (ev (K.pp 3) * ev (K.qq 0)) = 1 := by
    linear_combination hin - ev (K.qq 0) * hps - (ev (K.pp 1) - ev (K.pp 3)) * eQ1 -
      (ev (K.pp 2) - ev (K.pp 3)) * eQ2 - ev (K.pp 3) * hqs
  have hP3 : ev (K.pp 3) ≠ 0 := by
    intro h; rw [h, zero_mul, mul_zero] at h4; exact zero_ne_one h4
  have hQ0 : ev (K.qq 0) ≠ 0 := by
    intro h; rw [h, mul_zero, mul_zero] at h4; exact zero_ne_one h4
  have h4F : (4 : F) ≠ 0 := by norm_num
  have hPQ : ev (K.pp 3) * ev (K.qq 0) = ι (-(4 : C)⁻¹) := by
    rw [map_neg, map_inv₀, map_ofNat, eq_neg_iff_add_eq_zero]
    apply mul_left_cancel₀ h4F
    rw [mul_add, mul_inv_cancel₀ h4F, mul_zero]
    linear_combination (-1 : F) * h4
  have dQ0 : P.d (ev (K.qq 0)) = 0 :=
    const_of_affine_mul_const P.d hP3 (K.dd_ev_qq hb 0) (K.dd_ev_pp hb 3)
      (by rw [mul_comm, hPQ, P.d.map_algebraMap])
  obtain ⟨κq, hκq⟩ := P.const _ dQ0
  have hκq0 : κq ≠ 0 := by
    rintro rfl
    rw [map_zero] at hκq; exact hQ0 hκq.symm
  have hικq : ι κq ≠ 0 := (_root_.map_ne_zero _).mpr hκq0
  -- exterior squares
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((4 : C) / 3) (n := 2) (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hιw : ι w ≠ 0 := (_root_.map_ne_zero _).mpr hw0
  have hw2 : ι w ^ 2 = 4 / 3 := by
    rw [← map_pow, hw, map_div₀, map_ofNat, map_ofNat]
  obtain ⟨c, hcd⟩ : ∃ c : C, c = 4 * κq / w := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hcd]; exact div_ne_zero (mul_ne_zero (by norm_num) hκq0) hw0
  have hιc : ι c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have hwc : ι w * ι c = 4 * ev (K.qq 0) := by
    rw [← map_mul, hcd, show w * (4 * κq / w) = 4 * κq by field_simp, map_mul, map_ofNat, hκq]
  have hhaff : aeval P.ξ (aff (c * a₁) (c * b₁)) = ι c * h := by
    rw [eh, aeval_aff, aeval_aff, map_mul, map_mul]; ring
  have hDv : aeval P.ξ (aff (-(c * a₁) / 3) (w - c * b₁ / 3)) = ι w - 3⁻¹ * (ι c * h) := by
    rw [eh, aeval_aff, aeval_aff]
    simp only [map_sub, map_div₀, map_neg, map_mul, map_ofNat]; ring
  have hTv : aeval P.ξ (aff (2 * (c * a₁) / 3) (w + 2 * (c * b₁) / 3)) =
      ι w + 3⁻¹ * (2 * (ι c * h)) := by
    rw [eh, aeval_aff, aeval_aff]
    simp only [map_add, map_div₀, map_mul, map_ofNat]; ring
  have hex0 := congrArg ev K.hex0
  have hex1 := congrArg ev K.hex1
  have hex2 := congrArg ev K.hex2
  rw [map_mul, map_pow, map_mul, map_sub, map_sub, map_one] at hex0 hex1 hex2
  have hqd : ev (K.qq 3) - ev (K.qq 0) = -4 * ev (K.qq 0) := by
    linear_combination hqs - eQ1 - eQ2
  have hp0 : 3 * ev (K.pp 0) = -(h + ev (K.pp 3)) := by
    linear_combination hps - eP1 + hhd'
  have hS0 : (ev (K.pp 3) - ev (K.pp 0)) * (ev (K.qq 3) - ev (K.qq 0)) =
      ι w * (ι w - 3⁻¹ * (ι c * h)) := by
    linear_combination (ev (K.pp 3) - ev (K.pp 0)) * hqd + (4 / 3 : F) * h4 +
      (4 * ev (K.qq 0) / 3) * hp0 - hw2 + (h / 3) * hwc
  have hS1 : (ev (K.pp 3) - ev (K.pp 1)) * (ev (K.qq 3) - ev (K.qq 1)) =
      ι w * (ι w - 3⁻¹ * (ι c * h)) := by
    rw [← hS0]
    linear_combination (-(ev (K.qq 3) - ev (K.qq 1))) * eP1 -
      (ev (K.pp 3) - ev (K.pp 0)) * eQ1
  have hS2 : (ev (K.pp 3) - ev (K.pp 2)) * (ev (K.qq 3) - ev (K.qq 2)) =
      ι w * (ι w + 3⁻¹ * (2 * (ι c * h))) := by
    have e2 : (ev (K.pp 3) - ev (K.pp 2)) * (ev (K.qq 3) - ev (K.qq 2)) =
        (ev (K.pp 3) - ev (K.pp 0)) * (ev (K.qq 3) - ev (K.qq 0)) -
          h * (ev (K.qq 3) - ev (K.qq 0)) := by
      linear_combination (-(ev (K.pp 3) - ev (K.pp 2))) * eQ2 +
        (ev (K.qq 3) - ev (K.qq 0)) * hhd'
    rw [e2, hS0]
    linear_combination (-h) * hwc - h * hqd
  have hρ0 : ((ev (K.ex 0))⁻¹) ^ 2 =
      ι w * aeval P.ξ (aff (-(c * a₁) / 3) (w - c * b₁ / 3)) := by
    rw [hDv, far_inv_sq_eq hex0]; exact hS0
  have hρ1 : ((ev (K.ex 1))⁻¹) ^ 2 =
      ι w * aeval P.ξ (aff (-(c * a₁) / 3) (w - c * b₁ / 3)) := by
    rw [hDv, far_inv_sq_eq hex1]; exact hS1
  have hρ2 : ((ev (K.ex 2))⁻¹) ^ 2 =
      ι w * aeval P.ξ (aff (2 * (c * a₁) / 3) (w + 2 * (c * b₁) / 3)) := by
    rw [hTv, far_inv_sq_eq hex2]; exact hS2
  have h2ne : (2 : F) ≠ 0 := two_ne_zero
  -- continuation of the divided interior system at a point with `h B ≠ 0`
  have hbase : ∀ (x₀ : C) (R : RegRing P x₀), a₁ * x₀ + b₁ ≠ 0 → a' * x₀ + b' ≠ 0 →
      ∀ N, N ≤ t + 3 * ℓ → (K.pp 2 - K.pp 0) ∈ coeffLe R.O N ∧ A ∈ coeffLe R.O N ∧
        B ∈ coeffLe R.O N ∧ Cs ∈ coeffLe R.O N ∧ K.τ 0 ∈ coeffLe R.O N ∧
        K.τ 1 ∈ coeffLe R.O N ∧ K.τ 2 ∈ coeffLe R.O N := by
    intro x₀ R hx1 hx2
    have hhO : h ∈ R.O := by rw [eh]; exact R.aeval_mem _
    have hhi : h⁻¹ ∈ R.O := by rw [eh]; exact R.poly_inv (by rw [eval_aff]; exact hx1)
    have hBO : B0 ∈ R.O := by rw [eB0]; exact R.aeval_mem _
    have hBi : B0⁻¹ ∈ R.O := by rw [eB0]; exact R.poly_inv (by rw [eval_aff]; exact hx2)
    have hκi : (ι κ)⁻¹ ∈ R.O := by rw [← map_inv₀]; exact R.const _
    have hAO : A0 ∈ R.O := by rw [hA0κ]; exact mul_mem (R.const _) hhO
    have hCO : C0 ∈ R.O := by rw [hC0κ]; exact mul_mem (R.const _) hBO
    have b0 := far_tau_base R (s := σ) (y := B0 * A0) (by linear_combination gAB)
      (mul_mem hBO hAO) (by rw [hA0κ, mul_inv, mul_inv]; exact mul_mem hBi (mul_mem hκi hhi))
    have b1 := far_tau_base R (s := ev (K.τ 1)) (y := h * C0)
      (by rw [hσ1]; linear_combination gHC)
      (mul_mem hhO hCO) (by rw [hC0κ, mul_inv, mul_inv]; exact mul_mem hhi (mul_mem hκi hBi))
    have b2 := far_tau_base R (s := ν) (y := h * (-B0)) g3 (mul_mem hhO (neg_mem hBO))
      (by rw [mul_inv, inv_neg]; exact mul_mem hhi (neg_mem hBi))
    exact far_cont R hj hAB hHC h3 eB eH eA eC (by rw [← hhd]; exact hhO)
      (by rw [← hA0]; exact hAO) (by rw [← hB0]; exact hBO) (by rw [← hC0]; exact hCO)
      (by rw [← hσ]; exact b0.1) (by rw [← hσ]; exact b0.2) b1.1 b1.2
      (by rw [← hν]; exact b2.1) (by rw [← hν]; exact b2.2)
  refine true_triangle_exterior P (w := w) (κ := κ / c) (a := c * a₁) (b := c * b₁) (a' := a')
    (b' := b') hw0 (div_ne_zero hκ0 hc0) (mul_ne_zero hc0 ha₁) hneB
    (fun i => (ev (K.ex i))⁻¹) hρ0 hρ1 hρ2 K.U ?_ ?_
  · -- order `0`: regularity of `U - U_ext` away from `h B = 0`
    intro x₀ hx
    obtain ⟨R⟩ := exists_regRing P x₀
    have hx1 : a₁ * x₀ + b₁ ≠ 0 := by
      intro h0; apply left_ne_zero_of_mul hx; linear_combination c * h0
    have hx2 := right_ne_zero_of_mul hx
    obtain ⟨-, -, -, -, hτ0, hτ1, hτ2⟩ := hbase x₀ R hx1 hx2 (t + ℓ) (by omega)
    have e := congrArg (PowerSeries.coeff (t + ℓ)) K.hU
    rw [PowerSeries.coeff_X_pow_mul'] at e
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_sub, map_add, PowerSeries.constantCoeff_C] at e
    refine ⟨R.pt, R.le_one _ ?_⟩
    rw [Fin.sum_univ_three]
    simp only [inv_inv]
    rw [← e]
    exact add_mem (add_mem (hτ0 _ le_rfl) (hτ1 _ le_rfl))
      (coeffLe_mono (Nat.le_add_right _ _) (coeffLe_X_pow_mul (k := ℓ) hτ2) _ le_rfl)
  · -- order `e = min (2ℓ, 2t)` at the target `h = 3w`
    intro x₀ hx hxB hcan
    obtain ⟨R⟩ := exists_regRing P x₀
    have hx' : c * a₁ * x₀ + c * b₁ = 3 * w := hx
    have hcan' : (ev (K.ex 0))⁻¹ + (ev (K.ex 1))⁻¹ = 0 := hcan
    have hx1 : a₁ * x₀ + b₁ ≠ 0 := by
      intro h0
      apply hw0
      linear_combination (-1 / 3 : C) * hx' + (c / 3) * h0
    obtain ⟨e, hed⟩ : ∃ e, e = min (2 * ℓ) (2 * t) := ⟨_, rfl⟩
    have he0 : e ≠ 0 := by omega
    obtain ⟨cA, hcA⟩ : ∃ cA, 2 * ℓ = e + cA := ⟨2 * ℓ - e, by omega⟩
    obtain ⟨cB, hcB⟩ : ∃ cB, 2 * t = e + cB := ⟨2 * t - e, by omega⟩
    have hcAB : cA = 0 ∨ cB = 0 := by omega
    obtain ⟨hH, hAm, hBm, hCm, hτ0, hτ1, hτ2⟩ := hbase x₀ R hx1 hxB (t + ℓ + e) (by omega)
    have h2O : (2 : F)⁻¹ ∈ R.O := by
      have := R.const (2⁻¹ : C)
      rwa [map_inv₀, map_ofNat] at this
    -- the exterior reciprocal of the third body is holomorphic through order `e`
    have hex2m : K.ex 2 ∈ coeffLe R.O e := by
      have hle : e ≤ t + ℓ + e := Nat.le_add_left _ _
      have hH' := coeffLe_mono hle hH
      have hA' := coeffLe_mono hle hAm
      have hB' := coeffLe_mono hle hBm
      have hC' := coeffLe_mono hle hCm
      have hτ1' := coeffLe_mono hle hτ1
      have hτ2' := coeffLe_mono hle hτ2
      have hz : (z : PowerSeries F) ∈ coeffLe R.O e := far_X_mem _ _
      have hPm : K.pp 3 - K.pp 2 ∈ coeffLe R.O e := R.coeffLe_of_psD2 (by
        rw [eP]
        refine mul_mem (pow_mem hz _) (add_mem ?_ (coeffLe_X_pow_mul_of_lt (by omega) _))
        far_mem)
      have hQm : K.qq 3 - K.qq 2 ∈ coeffLe R.O e := R.coeffLe_of_psD2 (by
        rw [eQ]
        refine mul_mem (pow_mem hz _) (add_mem ?_ (coeffLe_X_pow_mul_of_lt (by omega) _))
        far_mem)
      have hT1x : (aff (2 * (c * a₁) / 3) (w + 2 * (c * b₁) / 3)).eval x₀ ≠ 0 := by
        rw [eval_aff]; intro h0; apply hw0
        linear_combination (1 / 3 : C) * h0 - (2 / 9 : C) * hx'
      have bx := far_tau_base R (s := ev (K.ex 2)) hex2
        (by rw [hS2, ← hTv]; exact mul_mem (R.const _) (R.aeval_mem _))
        (by rw [hS2, ← hTv, mul_inv, ← map_inv₀]; exact mul_mem (R.const _) (R.poly_inv hT1x))
      exact coeffLe_of_sq_mul_eq_one K.hex2 (mul_mem hPm hQm) bx.1 bx.2 h2O h2ne
    -- the order-`e` coefficient of the two true-pair exterior reciprocals is holomorphic
    have gO : PowerSeries.coeff e (K.ex 0 + K.ex 1) ∈ R.O := by
      have m : PowerSeries.coeff (t + ℓ + e) (K.τ 0 + K.τ 1 + z ^ ℓ * K.τ 2) ∈ R.O :=
        (add_mem (add_mem hτ0 hτ1) (coeffLe_mono (Nat.le_add_right _ _)
          (coeffLe_X_pow_mul (k := ℓ) hτ2))) _ le_rfl
      have ecoef : PowerSeries.coeff e (K.ex 0 + K.ex 1) =
          -PowerSeries.coeff (t + ℓ + e) (K.τ 0 + K.τ 1 + z ^ ℓ * K.τ 2) -
            PowerSeries.coeff e (K.ex 2) := by
        rw [K.hU, PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, map_sub, PowerSeries.coeff_C, ite_eq_right he0, zero_sub]
        simp only [map_add]
        ring
      rw [ecoef]; exact sub_mem (neg_mem m) (hex2m e le_rfl)
    -- formal expansion of `ex 0 + ex 1` at order `e`
    have hp31 : K.pp 3 - K.pp 1 = (K.pp 3 - K.pp 0) - z ^ e * z ^ cA * A := by
      rw [← pow_add, ← hcA]; linear_combination -hA
    have hq31 : K.qq 3 - K.qq 1 = (K.qq 3 - K.qq 0) - z ^ e * z ^ cB * B := by
      rw [← pow_add, ← hcB]; linear_combination -hB
    have hex1' := K.hex1
    rw [hp31, hq31] at hex1'
    have hex0' := K.hex0
    obtain ⟨u, hu⟩ : ∃ u, u = K.pp 3 - K.pp 0 := ⟨_, rfl⟩
    obtain ⟨v, hvd⟩ : ∃ v, v = K.qq 3 - K.qq 0 := ⟨_, rfl⟩
    rw [← hu, ← hvd] at hex0' hex1'
    obtain ⟨G, hG⟩ : ∃ G, G = -(z ^ cA * (A * v) + z ^ cB * (B * u)) +
        z ^ cA * (z ^ e * z ^ cB) * (A * B) := ⟨_, rfl⟩
    obtain ⟨Wd, hWd⟩ : ∃ Wd, Wd = (K.ex 0 - K.ex 1) * (u * v) *
        ((u - z ^ e * z ^ cA * A) * (v - z ^ e * z ^ cB * B)) := ⟨_, rfl⟩
    have hkey : (K.ex 0 + K.ex 1) * Wd = z ^ e * G := by
      rw [hWd, hG]
      linear_combination ((u - z ^ e * z ^ cA * A) * (v - z ^ e * z ^ cB * B)) * hex0' -
        (u * v) * hex1'
    have evu : ev u = ev (K.pp 3) - ev (K.pp 0) := by rw [hu, map_sub]
    have evv : ev v = ev (K.qq 3) - ev (K.qq 0) := by rw [hvd, map_sub]
    have evG : ev G = -((0 : F) ^ cA * (A0 * ev v) + (0 : F) ^ cB * (B0 * ev u)) := by
      rw [hG, hA0, hB0]
      simp only [map_add, map_neg, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow he0]
      ring
    obtain ⟨e0, he0d⟩ : ∃ e0, e0 = ev (K.ex 0) := ⟨_, rfl⟩
    rw [← he0d] at hex0 hcan'
    have he0ne : e0 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero, zero_mul] at hex0; exact zero_ne_one hex0
    have he1 : ev (K.ex 1) = -e0 := by
      have h1 : (ev (K.ex 1))⁻¹ = -e0⁻¹ := by linear_combination hcan'
      rw [← inv_inv (ev (K.ex 1)), h1, inv_neg, inv_inv]
    have hS0e : ev u * ev v = e0⁻¹ ^ 2 := by
      rw [evu, evv]; exact (far_inv_sq_eq hex0).symm
    have evWd : ev Wd = 2 * e0⁻¹ ^ 3 := by
      rw [hWd]
      simp only [map_mul, map_sub, map_pow, PowerSeries.constantCoeff_X, zero_pow he0, zero_mul,
        sub_zero, he1, ← he0d]
      rw [hS0e]; field_simp; ring
    have hWdne : ev Wd ≠ 0 := by
      rw [evWd]; exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (inv_ne_zero he0ne))
    obtain ⟨Wi, hWi⟩ : ∃ Wi, Wd * Wi = 1 := ⟨_, PowerSeries.mul_inv_cancel _ hWdne⟩
    have hsum : K.ex 0 + K.ex 1 = z ^ e * (G * Wi) := by
      linear_combination Wi * hkey - (K.ex 0 + K.ex 1) * hWi
    have evWi : ev Wi = (2 * e0⁻¹ ^ 3)⁻¹ := by
      have := congrArg ev hWi
      rw [map_mul, map_one, evWd] at this
      exact eq_inv_of_mul_eq_one_right this
    have gval : PowerSeries.coeff e (K.ex 0 + K.ex 1) = ev G * (2 * e0⁻¹ ^ 3)⁻¹ := by
      rw [hsum, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, evWi]
    have hu0 : ev u = ι w * (ι w - 3⁻¹ * (ι c * h)) / (-4 * ι κq) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) hικq), evu, hκq, ← hqd]; exact hS0
    refine ⟨R.pt, 1, 2 * κq * (0 : C) ^ cA / w, w * (0 : C) ^ cB / (8 * κq), one_ne_zero, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rcases hcAB with h0 | h0
      · rw [h0, pow_zero] at h1
        exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hκq0) one_ne_zero) hw0 h1
      · rw [h0, pow_zero] at h2
        exact div_ne_zero (mul_ne_zero hw0 one_ne_zero)
          (mul_ne_zero (by norm_num) hκq0) h2
    · refine R.le_one _ ?_
      convert gO using 1
      rw [gval, evG, evv, hqd, hu0, hhaff, hDv, ← eB0, hA0κ, ← hκq]
      simp only [map_mul, map_div₀, map_one, map_pow, map_zero, map_ofNat, ← he0d]
      field_simp
      ring

/-- **Section 4.13, `j > ℓ`**: the named hypothesis `TrueTriangleFar` holds for every flow
coefficient structure over an algebraically closed constant field. -/
theorem trueTriangleFar [IsAlgClosed C] (P : FlowCoeff C F) : TrueTriangleFar P :=
  fun _ _ _ K hℓ hgt hh h01 hv => K.far_false hℓ hgt hh h01 hv

end Far

end DimTwoTangent
end Saari.EqualMass
