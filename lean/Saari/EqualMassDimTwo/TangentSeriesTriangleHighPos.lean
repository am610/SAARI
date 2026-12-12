import Saari.EqualMassDimTwo.TangentSeriesTriangleHighCont
import Saari.EqualMassDimTwo.TangentSeriesTriangleTrue2
import Saari.EqualMassDimTwo.TangentSeriesInfinite

/-!
# Equal-Mass (`no_dim_two`): TeX Section 4.12 with `δ > 0` (`0 sorry`)

`saari_equal_mass.tex` Section 4.12, case `δ = 2m - 3t > 0`, from the divided series system
`TriCore P t 0 0 b`, `0 < b`:

* the centred interior triangle is a `StarCore P 0 b` (plus columns `pp i - mean`, minus columns
  `(qq i - mean) / z^{2t}`), in both orders, so Section 4.9 (`StarCore.ratio_const_of_pos`,
  `centered_const`) gives leading centred columns `c_i u`, `c'_i u'` with `u, u'` affine;
* the frame constants: `P₃ Q₀ = -1/4`, both constant;
* the exterior squares `ρ_i² = w (w + u p_i)`, `w² = 4/3`;
* the continuation statement of `triangle_delta_pos` (regularity of `U - ∑ ρ_i⁻¹` at a point where
  `u u' ≠ 0`) from the regular ring `RegRing` and coefficientwise two-fold integration.

Main statement: `TriCore.high_pos_false`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset Polynomial

section HighPos

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

theorem fin3_forall {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem inj3 {α : Type*} {c : Fin 3 → α} (h01 : c 0 ≠ c 1) (h02 : c 0 ≠ c 2) (h12 : c 1 ≠ c 2) :
    Function.Injective c := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h h01
    | exact absurd h h02
    | exact absurd h h12
    | exact absurd h.symm h01
    | exact absurd h.symm h02
    | exact absurd h.symm h12

/-- a function on `Fin 3` from its three values. -/
def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

/-- the three interior columns centred at their mean (`x 0 + x 1 + x 2 + x 3 = 0`). -/
noncomputable def cen (x : Fin 4 → PowerSeries F) : Fin 3 → PowerSeries F
  | 0 => x 0 + PowerSeries.C (3⁻¹ : F) * x 3
  | 1 => x 1 + PowerSeries.C (3⁻¹ : F) * x 3
  | 2 => x 2 + PowerSeries.C (3⁻¹ : F) * x 3

/-- Divided Newton equations of a centred triple with explicit remainder of relative order `r`. -/
def StarNewtonEx (d : Derivation C F F) (b r : ℕ) (s W Y : Fin 3 → PowerSeries F) : Prop :=
  psD d (psD d (W 0)) =
    z ^ b * (s 0 ^ 3 * (W 1 - W 0) + s 1 ^ 3 * (W 2 - W 0) + z ^ r * Y 0) ∧
  psD d (psD d (W 1)) =
    z ^ b * (s 0 ^ 3 * (W 0 - W 1) + s 2 ^ 3 * (W 2 - W 1) + z ^ r * Y 1) ∧
  psD d (psD d (W 2)) =
    z ^ b * (s 1 ^ 3 * (W 0 - W 2) + s 2 ^ 3 * (W 1 - W 2) + z ^ r * Y 2)

omit [CharZero C] in
theorem StarNewtonEx.starNewton {d : Derivation C F F} {b r : ℕ} {s W Y : Fin 3 → PowerSeries F}
    (h : StarNewtonEx d b r s W Y) (hr : 0 < r) : StarNewton d 0 b s W := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨h0, h1, h2⟩ := h
  exact ⟨⟨z ^ r * Y 0, by rw [pow_zero, one_mul, h0]; ring⟩,
    ⟨z ^ r * Y 1, by rw [pow_zero, one_mul, h1]; ring⟩,
    ⟨z ^ r * Y 2, by rw [pow_zero, one_mul, h2]; ring⟩⟩

theorem three_ne_zero_F (C : Type*) {F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F] :
    (3 : F) ≠ 0 := by
  rw [← map_ofNat (algebraMap C F) 3]
  exact (_root_.map_ne_zero _).mpr (by norm_num)

theorem c3_mul (C : Type*) {F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F] :
    PowerSeries.C (3⁻¹ : F) * 3 = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := F)) 3, ← map_mul,
    inv_mul_cancel₀ (three_ne_zero_F C), map_one]

/-- **Centring Newton's equations** on the three interior bodies: if the interior differences of
`x` are `z^k` times those of `X` (`∑ X = 0`), then `X` solves the divided three-body system up to
the exterior forces, which enter at relative order `r` (`z^{k+r}` the exterior weight). -/
theorem center_newton (d : Derivation C F F) {x : Fin 4 → PowerSeries F}
    {X τ ex : Fin 3 → PowerSeries F} {k r b : ℕ}
    (hN : ∀ i, psD d (psD d (x i)) = z ^ b * triForce τ ex (z ^ (k + r)) x i)
    (h0 : (x 0 - x 1) + (x 0 - x 2) = z ^ k * (X 0 + X 0 + X 0))
    (hA : x 1 - x 0 = z ^ k * (X 1 - X 0)) (hB : x 2 - x 0 = z ^ k * (X 2 - X 0)) :
    ∃ Y : Fin 3 → PowerSeries F, StarNewtonEx d b r τ X Y := by
  have hc3 := c3_mul C (F := F)
  have h3 : (3 : PowerSeries F) ≠ 0 := fun h => by
    rw [h, mul_zero] at hc3; exact zero_ne_one hc3
  have hz : (z ^ k : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have h1 : (x 1 - x 0) + (x 1 - x 2) = z ^ k * (X 1 + X 1 + X 1) := by
    linear_combination h0 + 3 * hA
  have h2 : (x 2 - x 0) + (x 2 - x 1) = z ^ k * (X 2 + X 2 + X 2) := by
    linear_combination h0 + 3 * hB
  have E0 := congrArg (fun f => psD d (psD d f)) h0
  have E1 := congrArg (fun f => psD d (psD d f)) h1
  have E2 := congrArg (fun f => psD d (psD d f)) h2
  simp only [map_add, map_sub, psD_X_pow_mul, hN, triForce] at E0 E1 E2
  refine ⟨vec3
    (PowerSeries.C (3⁻¹ : F) * (3 * (ex 0 ^ 3 * (x 3 - x 0)) -
      (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))))
    (PowerSeries.C (3⁻¹ : F) * (3 * (ex 1 ^ 3 * (x 3 - x 1)) -
      (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))))
    (PowerSeries.C (3⁻¹ : F) * (3 * (ex 2 ^ 3 * (x 3 - x 2)) -
      (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2)))), ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero h3 hz)
    simp only [vec3]
    linear_combination (-1 : PowerSeries F) * E0 + z ^ b * 3 * τ 0 ^ 3 * hA +
      z ^ b * 3 * τ 1 ^ 3 * hB - z ^ b * z ^ k * z ^ r * (3 * (ex 0 ^ 3 * (x 3 - x 0)) -
        (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))) * hc3
  · apply mul_left_cancel₀ (mul_ne_zero h3 hz)
    simp only [vec3]
    linear_combination (-1 : PowerSeries F) * E1 - z ^ b * 3 * τ 0 ^ 3 * hA +
      z ^ b * 3 * τ 2 ^ 3 * (hB - hA) - z ^ b * z ^ k * z ^ r * (3 * (ex 1 ^ 3 * (x 3 - x 1)) -
        (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))) * hc3
  · apply mul_left_cancel₀ (mul_ne_zero h3 hz)
    simp only [vec3]
    linear_combination (-1 : PowerSeries F) * E2 - z ^ b * 3 * τ 1 ^ 3 * hB +
      z ^ b * 3 * τ 2 ^ 3 * (hA - hB) - z ^ b * z ^ k * z ^ r * (3 * (ex 2 ^ 3 * (x 3 - x 2)) -
        (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))) * hc3

omit [CharZero C] [Algebra C F] in
theorem triT_one (τ : Fin 3 → PowerSeries F) : triT τ 1 = τ := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact one_mul _

omit [CharZero C] [Algebra C F] in
theorem ev_cen (x : Fin 4 → PowerSeries F) :
    ev (cen x 0) = ev (x 0) + 3⁻¹ * ev (x 3) ∧ ev (cen x 1) = ev (x 1) + 3⁻¹ * ev (x 3) ∧
      ev (cen x 2) = ev (x 2) + 3⁻¹ * ev (x 3) := by
  refine ⟨?_, ?_, ?_⟩
  · show ev (x 0 + PowerSeries.C (3⁻¹ : F) * x 3) = _
    rw [map_add, map_mul, PowerSeries.constantCoeff_C]
  · show ev (x 1 + PowerSeries.C (3⁻¹ : F) * x 3) = _
    rw [map_add, map_mul, PowerSeries.constantCoeff_C]
  · show ev (x 2 + PowerSeries.C (3⁻¹ : F) * x 3) = _
    rw [map_add, map_mul, PowerSeries.constantCoeff_C]

/-- **The divided centred triangle of Section 4.12** (`ℓ = 0`, `a = 0`). -/
theorem TriCore.high_star {P : FlowCoeff C F} {t b : ℕ} (K : TriCore P t 0 0 b)
    (h10 : ev (K.pp 1 - K.pp 0) ≠ 0) (h20 : ev (K.pp 2 - K.pp 0) ≠ 0) :
    ∃ M Y Y' : Fin 3 → PowerSeries F,
      cen K.pp 0 + cen K.pp 1 + cen K.pp 2 = 0 ∧ M 0 + M 1 + M 2 = 0 ∧
      K.qq 1 - K.qq 0 = z ^ (2 * t) * (M 1 - M 0) ∧ K.qq 2 - K.qq 0 = z ^ (2 * t) * (M 2 - M 0) ∧
      K.τ 0 ^ 2 * ((cen K.pp 0 - cen K.pp 1) * (M 0 - M 1)) = 1 ∧
      K.τ 1 ^ 2 * ((cen K.pp 0 - cen K.pp 2) * (M 0 - M 2)) = 1 ∧
      K.τ 2 ^ 2 * ((cen K.pp 1 - cen K.pp 2) * (M 1 - M 2)) = 1 ∧
      StarNewtonEx P.d b (3 * t) K.τ (cen K.pp) Y ∧ StarNewtonEx P.d b t K.τ M Y' := by
  have hc3 := c3_mul C (F := F)
  have hz : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hX0 : cen K.pp 0 = K.pp 0 + PowerSeries.C (3⁻¹ : F) * K.pp 3 := rfl
  have hX1 : cen K.pp 1 = K.pp 1 + PowerSeries.C (3⁻¹ : F) * K.pp 3 := rfl
  have hX2 : cen K.pp 2 = K.pp 2 + PowerSeries.C (3⁻¹ : F) * K.pp 3 := rfl
  obtain ⟨G0, hG0⟩ : ∃ G, K.τ 0 ^ 2 * (K.pp 1 - K.pp 0) * G = 1 :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 (K.hτ_unit 0)) h10)⟩
  obtain ⟨G1, hG1⟩ : ∃ G, K.τ 1 ^ 2 * (K.pp 2 - K.pp 0) * G = 1 :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 (K.hτ_unit 1)) h20)⟩
  have hτ0 := K.hτ0
  have hτ1 := K.hτ1
  rw [add_zero] at hτ0 hτ1
  have hq0 : K.qq 1 - K.qq 0 = z ^ (2 * t) * G0 := by
    linear_combination (-(K.qq 1 - K.qq 0)) * hG0 + G0 * hτ0
  have hq1 : K.qq 2 - K.qq 0 = z ^ (2 * t) * G1 := by
    linear_combination (-(K.qq 2 - K.qq 0)) * hG1 + G1 * hτ1
  have hs2 : K.τ 2 ^ 2 * ((K.pp 2 - K.pp 1) * (G1 - G0)) = 1 := by
    apply mul_left_cancel₀ hz
    linear_combination K.hτ2 - K.τ 2 ^ 2 * (K.pp 2 - K.pp 1) * (hq1 - hq0)
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : Fin 3 → PowerSeries F,
      M 0 = -(PowerSeries.C (3⁻¹ : F) * (G0 + G1)) ∧ M 1 = M 0 + G0 ∧ M 2 = M 0 + G1 :=
    ⟨vec3 (-(PowerSeries.C (3⁻¹ : F) * (G0 + G1))) (-(PowerSeries.C (3⁻¹ : F) * (G0 + G1)) + G0)
      (-(PowerSeries.C (3⁻¹ : F) * (G0 + G1)) + G1), rfl, rfl, rfl⟩
  have hNp : ∀ i, psD P.d (psD P.d (K.pp i)) =
      z ^ b * triForce K.τ K.ex (z ^ (0 + 3 * t)) K.pp i := fun i => by
    have := K.hNp i
    rw [pow_zero, one_mul, triT_one, add_zero] at this
    rw [zero_add]; exact this
  have hNq : ∀ i, psD P.d (psD P.d (K.qq i)) =
      z ^ b * triForce K.τ K.ex (z ^ (2 * t + t)) K.qq i := fun i => by
    have := K.hNq i
    rw [pow_zero, one_mul, triT_one, add_zero] at this
    rw [show 2 * t + t = 3 * t by ring]; exact this
  obtain ⟨Y, hY⟩ := center_newton P.d (X := cen K.pp) hNp
    (by rw [hX0, pow_zero, one_mul]; linear_combination (-1 : PowerSeries F) * K.hp_sum -
      K.pp 3 * hc3)
    (by rw [hX0, hX1]; ring) (by rw [hX0, hX2]; ring)
  obtain ⟨Y', hY'⟩ := center_newton P.d (X := M) hNq
    (by rw [hM0]; linear_combination (-1 : PowerSeries F) * hq0 - hq1 +
      z ^ (2 * t) * (G0 + G1) * hc3)
    (by rw [hM1]; linear_combination hq0) (by rw [hM2]; linear_combination hq1)
  refine ⟨M, Y, Y', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hY, hY'⟩
  · rw [hX0, hX1, hX2]; linear_combination K.hp_sum + K.pp 3 * hc3
  · rw [hM1, hM2, hM0]; linear_combination (-(G0 + G1)) * hc3
  · rw [hM1]; linear_combination hq0
  · rw [hM2]; linear_combination hq1
  · rw [hX0, hX1, hM1]; linear_combination hG0
  · rw [hX0, hX2, hM2]; linear_combination hG1
  · rw [hX1, hX2, hM1, hM2]; linear_combination hs2

omit [CharZero C] in
/-- one step of the continuation: a divided Newton system gains one order. -/
theorem StarNewtonEx.mem_succ {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀) {b r N : ℕ}
    {s W Y : Fin 3 → PowerSeries F} (h : StarNewtonEx P.d b r s W Y) (hb : 0 < b) (hN : N < r)
    (hW : ∀ i, W i ∈ coeffLe R.O N) (hs : ∀ i, s i ∈ coeffLe R.O N) :
    ∀ i, W i ∈ coeffLe R.O (N + 1) := by
  have step : ∀ G : PowerSeries F, G ∈ coeffLe R.O N → z ^ b * G ∈ coeffLe R.O (N + 1) :=
    fun G hG => coeffLe_mono (by omega) (coeffLe_X_pow_mul (k := b) hG)
  have force : ∀ (s1 s2 x y w Y : PowerSeries F), s1 ∈ coeffLe R.O N → s2 ∈ coeffLe R.O N →
      x ∈ coeffLe R.O N → y ∈ coeffLe R.O N → w ∈ coeffLe R.O N →
      s1 ^ 3 * (y - x) + s2 ^ 3 * (w - x) + z ^ r * Y ∈ coeffLe R.O N :=
    fun s1 s2 x y w Y h1 h2 hx hy hw =>
      add_mem (add_mem (mul_mem (pow_mem h1 3) (sub_mem hy hx))
        (mul_mem (pow_mem h2 3) (sub_mem hw hx))) (coeffLe_X_pow_mul_of_lt hN _)
  obtain ⟨h0, h1, h2⟩ := h
  refine fin3_forall ?_ ?_ ?_
  · exact R.coeffLe_of_psD2 (by rw [h0]; exact step _ (force _ _ _ _ _ _ (hs 0) (hs 1) (hW 0)
      (hW 1) (hW 2)))
  · exact R.coeffLe_of_psD2 (by rw [h1]; exact step _ (force _ _ _ _ _ _ (hs 0) (hs 2) (hW 1)
      (hW 0) (hW 2)))
  · exact R.coeffLe_of_psD2 (by rw [h2]; exact step _ (force _ _ _ _ _ _ (hs 1) (hs 2) (hW 2)
      (hW 0) (hW 1)))

/-- **Continuation of the divided triangle** (TeX Section 4.2 applied to Section 4.12, `δ > 0`):
if the leading data are holomorphic at the point and the leading lengths are units, all
coefficients up to the order where the exterior bodies enter are holomorphic. -/
theorem star_cont {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀) {b r r' : ℕ} (hb : 0 < b)
    {X M τ Y Y' : Fin 3 → PowerSeries F}
    (hNX : StarNewtonEx P.d b r τ X Y) (hNM : StarNewtonEx P.d b r' τ M Y')
    (hs0 : τ 0 ^ 2 * ((X 0 - X 1) * (M 0 - M 1)) = 1)
    (hs1 : τ 1 ^ 2 * ((X 0 - X 2) * (M 0 - M 2)) = 1)
    (hs2 : τ 2 ^ 2 * ((X 1 - X 2) * (M 1 - M 2)) = 1)
    (hX0 : ∀ i, ev (X i) ∈ R.O) (hM0 : ∀ i, ev (M i) ∈ R.O) (hτ0 : ∀ i, ev (τ i) ∈ R.O)
    (hτi : ∀ i, (ev (τ i))⁻¹ ∈ R.O) :
    ∀ N, N ≤ r → N ≤ r' →
      (∀ i, X i ∈ coeffLe R.O N) ∧ (∀ i, M i ∈ coeffLe R.O N) ∧ (∀ i, τ i ∈ coeffLe R.O N) := by
  have h2ne : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have h2 : (2 : F)⁻¹ ∈ R.O := by
    have := R.const (2⁻¹ : C)
    rwa [map_inv₀, map_ofNat] at this
  intro N
  induction N with
  | zero =>
    intro _ _
    exact ⟨fun i => coeffLe_zero_iff.mpr (hX0 i), fun i => coeffLe_zero_iff.mpr (hM0 i),
      fun i => coeffLe_zero_iff.mpr (hτ0 i)⟩
  | succ N ih =>
    intro h1 h1'
    obtain ⟨hX, hM, hτ⟩ := ih (by omega) (by omega)
    have hX' := hNX.mem_succ R hb (by omega) hX hτ
    have hM' := hNM.mem_succ R hb (by omega) hM hτ
    refine ⟨hX', hM', fin3_forall ?_ ?_ ?_⟩
    · exact coeffLe_of_sq_mul_eq_one hs0 (mul_mem (sub_mem (hX' 0) (hX' 1))
        (sub_mem (hM' 0) (hM' 1))) (hτ0 0) (hτi 0) h2 h2ne
    · exact coeffLe_of_sq_mul_eq_one hs1 (mul_mem (sub_mem (hX' 0) (hX' 2))
        (sub_mem (hM' 0) (hM' 2))) (hτ0 1) (hτi 1) h2 h2ne
    · exact coeffLe_of_sq_mul_eq_one hs2 (mul_mem (sub_mem (hX' 1) (hX' 2))
        (sub_mem (hM' 1) (hM' 2))) (hτ0 2) (hτi 2) h2 h2ne

omit [CharZero C] in
private lemma inv_mem_base {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀)
    {x x' m m' u u' : F} {k k' l l' : C}
    (hx : x = algebraMap C F k * u) (hx' : x' = algebraMap C F k' * u)
    (hm : m = algebraMap C F l * u') (hm' : m' = algebraMap C F l' * u')
    (hu : u⁻¹ ∈ R.O) (hu' : u'⁻¹ ∈ R.O) : ((x - x') * (m - m'))⁻¹ ∈ R.O := by
  have e : (x - x') * (m - m') =
      algebraMap C F (k - k') * u * (algebraMap C F (l - l') * u') := by
    rw [hx, hx', hm, hm', map_sub, map_sub]; ring
  rw [e, mul_inv, mul_inv, mul_inv, ← map_inv₀, ← map_inv₀]
  exact mul_mem (mul_mem (R.const _) hu) (mul_mem (R.const _) hu')

omit [CharZero C] in
private lemma tau_base {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀) {s y : F}
    (h : s ^ 2 * y = 1) (hy : y ∈ R.O) (hyi : y⁻¹ ∈ R.O) : s ∈ R.O ∧ s⁻¹ ∈ R.O := by
  have e : s ^ 2 = y⁻¹ := eq_inv_of_mul_eq_one_left h
  have hs : s ∈ R.O := R.sqrt s (by rw [e]; exact hyi) (by rw [e, inv_inv]; exact hy)
  refine ⟨hs, ?_⟩
  have e2 : s⁻¹ = s * y := inv_eq_of_mul_eq_one_right (by linear_combination h)
  rw [e2]; exact mul_mem hs hy

private lemma inv_sq_eq {x y : F} (h : x ^ 2 * y = 1) : x⁻¹ ^ 2 = y := by
  rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h

private lemma ext_sq {P3 Pi Q3 Qi Q0 ci u w pw : F} (h3 : (3 : F) ≠ 0)
    (hQ : Q3 - Qi = -4 * Q0)
    (hX : Pi = ci * u - 3⁻¹ * P3) (h4 : -4 * (P3 * Q0) = 1) (hw : w ^ 2 = 4 / 3)
    (hp : w * pw = 4 * Q0 * ci) : (P3 - Pi) * (Q3 - Qi) = w * (w + u * pw) := by
  have e3 : (3 : F)⁻¹ * 3 = 1 := inv_mul_cancel₀ h3
  linear_combination (P3 - Pi) * hQ + 4 * Q0 * hX + (4 / 3 : F) * h4 - hw - u * hp +
    4 * P3 * Q0 * e3

/-- **TeX Section 4.12, `δ > 0`** (Section `sec:d2-tangent-finite-triangle`), from the divided series system. -/
theorem TriCore.high_pos_false [IsAlgClosed C] {P : FlowCoeff C F} {t b : ℕ}
    (K : TriCore P t 0 0 b) (hb : 0 < b)
    (h10 : ev (K.pp 1 - K.pp 0) ≠ 0) (h20 : ev (K.pp 2 - K.pp 0) ≠ 0)
    (h21 : ev (K.pp 2 - K.pp 1) ≠ 0) (hvar : ¬ (∀ i, P.d (ev (K.pp i)) = 0)) : False := by
  obtain ⟨M, Y, Y', hXsum, hMsum, hqA, hqB, hs0, hs1, hs2, hNX, hNM⟩ := K.high_star h10 h20
  have ht := K.ht
  have h3F : (3 : F) ≠ 0 := three_ne_zero_F C
  have h4F : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 4]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have hpot : ∃ V : PowerSeries F, K.τ 0 + K.τ 1 + K.τ 2 = z * V := by
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have := K.hU
    rw [pow_zero, one_mul, add_zero] at this
    exact ⟨z ^ t' * (PowerSeries.C (algebraMap C F K.U) - (K.ex 0 + K.ex 1 + K.ex 2)), by
      rw [this, show (z ^ t : PowerSeries F) = z * z ^ t' by rw [ht', pow_succ, mul_comm]]
      ring⟩
  obtain ⟨S1, hS1⟩ : ∃ S : StarCore P 0 b, S.PP = cen K.pp :=
    ⟨⟨cen K.pp, M, K.τ, hXsum, hMsum, hs0, hs1, hs2, hpot, hNX.starNewton (by omega),
      hNM.starNewton ht⟩, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : StarCore P 0 b, S.PP = M :=
    ⟨⟨M, cen K.pp, K.τ, hMsum, hXsum, by rw [mul_comm (M 0 - M 1)]; exact hs0,
      by rw [mul_comm (M 0 - M 2)]; exact hs1, by rw [mul_comm (M 1 - M 2)]; exact hs2, hpot,
      hNM.starNewton ht, hNX.starNewton (by omega)⟩, rfl⟩
  obtain ⟨u, c, hu, hc⟩ := S1.centered_const (S1.ratio_const_of_pos hb)
  obtain ⟨u', c', hu', hc'⟩ := S2.centered_const (S2.ratio_const_of_pos hb)
  have hcX : ∀ i, ev (cen K.pp i) = algebraMap C F (c i) * u := fun i => by
    have := hc i
    unfold StarCore.Pc at this
    rw [hS1] at this; exact this
  have hcM : ∀ i, ev (M i) = algebraMap C F (c' i) * u' := fun i => by
    have := hc' i
    unfold StarCore.Pc at this
    rw [hS2] at this; exact this
  obtain ⟨ec0, ec1, ec2⟩ := ev_cen K.pp
  -- leading columns
  have hP : ∀ i, P.d (P.d (ev (K.pp i))) = 0 := K.dd_ev_pp hb
  have hQ : ∀ i, P.d (P.d (ev (K.qq i))) = 0 := fun i => by
    have e := congrArg ev (K.hNq i)
    rw [pow_zero, one_mul, constantCoeff_psD, constantCoeff_psD, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul] at e
    exact e
  have eQ1 : ev (K.qq 1) - ev (K.qq 0) = 0 := by
    have e := congrArg ev hqA
    rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      zero_mul] at e
    exact e
  have eQ2 : ev (K.qq 2) - ev (K.qq 0) = 0 := by
    have e := congrArg ev hqB
    rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      zero_mul] at e
    exact e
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
  have hPQ : ev (K.pp 3) * ev (K.qq 0) = algebraMap C F (-(4 : C)⁻¹) := by
    rw [map_neg, map_inv₀, map_ofNat, eq_neg_iff_add_eq_zero]
    apply mul_left_cancel₀ h4F
    rw [mul_add, mul_inv_cancel₀ h4F, mul_zero]
    linear_combination (-1 : F) * h4
  have dP3 : P.d (ev (K.pp 3)) = 0 :=
    const_of_affine_mul_const P.d hQ0 (hP 3) (hQ 0) (by rw [hPQ, P.d.map_algebraMap])
  have dQ0 : P.d (ev (K.qq 0)) = 0 :=
    const_of_affine_mul_const P.d hP3 (hQ 0) (hP 3) (by rw [mul_comm, hPQ, P.d.map_algebraMap])
  obtain ⟨π, hπ⟩ := P.const _ dP3
  obtain ⟨κ, hκ⟩ := P.const _ dQ0
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hκ; exact hQ0 hκ.symm
  have hX0 : ev (K.pp 0) = algebraMap C F (c 0) * u - 3⁻¹ * ev (K.pp 3) := by
    linear_combination hcX 0 - ec0
  have hX1 : ev (K.pp 1) = algebraMap C F (c 1) * u - 3⁻¹ * ev (K.pp 3) := by
    linear_combination hcX 1 - ec1
  have hX2 : ev (K.pp 2) = algebraMap C F (c 2) * u - 3⁻¹ * ev (K.pp 3) := by
    linear_combination hcX 2 - ec2
  have c01 : c 0 ≠ c 1 := fun h => h10 (by rw [map_sub, hX1, hX0, h, sub_self])
  have c02 : c 0 ≠ c 2 := fun h => h20 (by rw [map_sub, hX2, hX0, h, sub_self])
  have c12 : c 1 ≠ c 2 := fun h => h21 (by rw [map_sub, hX2, hX1, h, sub_self])
  -- `u` is affine and not constant
  have hne : algebraMap C F (c 1 - c 0) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm c01))
  have hu_eq : u = (c 1 - c 0)⁻¹ • (ev (K.pp 1) - ev (K.pp 0)) := by
    rw [Algebra.smul_def, map_inv₀, eq_inv_mul_iff_mul_eq₀ hne, hX1, hX0, map_sub]; ring
  have hdu : P.d (P.d u) = 0 := by
    rw [hu_eq, P.d.map_smul, P.d.map_smul, map_sub, map_sub, hP 1, hP 0, sub_self, smul_zero]
  obtain ⟨a, b', hab⟩ := P.affine_of_dd_eq_zero hdu
  have ha : a ≠ 0 := by
    rintro rfl
    apply hvar
    have huc : u = algebraMap C F b' := by
      rw [hab]; simp
    have h3' : (3 : F)⁻¹ = algebraMap C F (3⁻¹ : C) := by rw [map_inv₀, map_ofNat]
    intro i
    fin_cases i
    · show P.d (ev (K.pp 0)) = 0
      rw [hX0, huc, ← hπ, h3', ← map_mul, ← map_mul, ← map_sub, P.d.map_algebraMap]
    · show P.d (ev (K.pp 1)) = 0
      rw [hX1, huc, ← hπ, h3', ← map_mul, ← map_mul, ← map_sub, P.d.map_algebraMap]
    · show P.d (ev (K.pp 2)) = 0
      rw [hX2, huc, ← hπ, h3', ← map_mul, ← map_mul, ← map_sub, P.d.map_algebraMap]
    · exact dP3
  -- the minus side
  have evs0 := congrArg ev hs0
  have evs1 := congrArg ev hs1
  have evs2 := congrArg ev hs2
  rw [map_mul, map_pow, map_mul, map_sub, map_sub, map_one] at evs0 evs1 evs2
  have c01' : c' 0 ≠ c' 1 := fun h => by
    rw [hcM 0, hcM 1, h, sub_self, mul_zero, mul_zero] at evs0; exact zero_ne_one evs0
  have c02' : c' 0 ≠ c' 2 := fun h => by
    rw [hcM 0, hcM 2, h, sub_self, mul_zero, mul_zero] at evs1; exact zero_ne_one evs1
  have c12' : c' 1 ≠ c' 2 := fun h => by
    rw [hcM 1, hcM 2, h, sub_self, mul_zero, mul_zero] at evs2; exact zero_ne_one evs2
  obtain ⟨m0, m1, -⟩ := (hNM.starNewton ht).ev_pos hb
  have hne' : algebraMap C F (c' 1 - c' 0) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm c01'))
  have hu_eq' : u' = (c' 1 - c' 0)⁻¹ • (ev (M 1) - ev (M 0)) := by
    rw [Algebra.smul_def, map_inv₀, eq_inv_mul_iff_mul_eq₀ hne', hcM 1, hcM 0, map_sub]; ring
  have hdu' : P.d (P.d u') = 0 := by
    rw [hu_eq', P.d.map_smul, P.d.map_smul, map_sub, map_sub, m1, m0, sub_self, smul_zero]
  obtain ⟨a', b'', hab'⟩ := P.affine_of_dd_eq_zero hdu'
  have hk : ¬ (a' = 0 ∧ b'' = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hu'
    rw [hab']; simp
  -- exterior squares
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((4 : C) / 3) (n := 2) (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hw2 : algebraMap C F w ^ 2 = 4 / 3 := by
    rw [← map_pow, hw, map_div₀, map_ofNat, map_ofNat]
  have hQd : ∀ i : Fin 3, ev (K.qq 3) - ev (K.qq 0) = -4 * ev (K.qq 0) := fun _ => by
    linear_combination hqs - eQ1 - eQ2
  have hp : ∀ i, algebraMap C F w * algebraMap C F (4 * κ * c i / w) =
      4 * ev (K.qq 0) * algebraMap C F (c i) := fun i => by
    rw [← map_mul, ← hκ, show w * (4 * κ * c i / w) = 4 * κ * c i by field_simp, map_mul,
      map_mul, map_ofNat]
  have hex0 := congrArg ev K.hex0
  have hex1 := congrArg ev K.hex1
  have hex2 := congrArg ev K.hex2
  rw [map_mul, map_pow, map_mul, map_sub, map_sub, map_one] at hex0 hex1 hex2
  have hρ : ∀ i, ((ev (K.ex i))⁻¹) ^ 2 = algebraMap C F w *
      (algebraMap C F w + aeval P.ξ (aff a b') * algebraMap C F (4 * κ * c i / w)) := by
    have hu_aff : aeval P.ξ (aff a b') = u := hab.symm
    rw [hu_aff]
    refine fin3_forall ?_ ?_ ?_
    · rw [inv_sq_eq hex0]
      exact ext_sq h3F (hQd 0) hX0 h4 hw2 (hp 0)
    · rw [inv_sq_eq hex1]
      exact ext_sq h3F (by linear_combination hQd 0 - eQ1) hX1 h4 hw2 (hp 1)
    · rw [inv_sq_eq hex2]
      exact ext_sq h3F (by linear_combination hQd 0 - eQ2) hX2 h4 hw2 (hp 2)
  have hpinj : Function.Injective fun i => 4 * κ * c i / w := by
    intro i j h
    have h' : 4 * κ * c i = 4 * κ * c j := by
      have := congrArg (fun x => x * w) h
      simpa [div_mul_cancel₀ _ hw0] using this
    exact inj3 c01 c02 c12 (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : C) ≠ 0) hκ0) h')
  refine triangle_delta_pos P hw0 hpinj ha hk (fun i => (ev (K.ex i))⁻¹) hρ K.U
    (fun x₀ hx => ?_)
  -- continuation at a point where `u u' ≠ 0`
  obtain ⟨R⟩ := exists_regRing P x₀
  have hux : (aff a b').eval x₀ ≠ 0 := by rw [eval_aff]; exact left_ne_zero_of_mul hx
  have hux' : (aff a' b'').eval x₀ ≠ 0 := by rw [eval_aff]; exact right_ne_zero_of_mul hx
  have huO : u ∈ R.O := by rw [hab]; exact R.aeval_mem _
  have huO' : u' ∈ R.O := by rw [hab']; exact R.aeval_mem _
  have hui : u⁻¹ ∈ R.O := by rw [hab]; exact R.poly_inv hux
  have hui' : u'⁻¹ ∈ R.O := by rw [hab']; exact R.poly_inv hux'
  have hXO : ∀ i, ev (cen K.pp i) ∈ R.O := fun i => by
    rw [hcX i]; exact mul_mem (R.const _) huO
  have hMO : ∀ i, ev (M i) ∈ R.O := fun i => by
    rw [hcM i]; exact mul_mem (R.const _) huO'
  have b0 := tau_base R evs0 (mul_mem (sub_mem (hXO 0) (hXO 1)) (sub_mem (hMO 0) (hMO 1)))
    (inv_mem_base R (hcX 0) (hcX 1) (hcM 0) (hcM 1) hui hui')
  have b1 := tau_base R evs1 (mul_mem (sub_mem (hXO 0) (hXO 2)) (sub_mem (hMO 0) (hMO 2)))
    (inv_mem_base R (hcX 0) (hcX 2) (hcM 0) (hcM 2) hui hui')
  have b2 := tau_base R evs2 (mul_mem (sub_mem (hXO 1) (hXO 2)) (sub_mem (hMO 1) (hMO 2)))
    (inv_mem_base R (hcX 1) (hcX 2) (hcM 1) (hcM 2) hui hui')
  obtain ⟨-, -, hτ⟩ := star_cont R hb hNX hNM hs0 hs1 hs2 hXO hMO
    (fin3_forall b0.1 b1.1 b2.1) (fin3_forall b0.2 b1.2 b2.2) t (by omega) le_rfl
  have e := congrArg (PowerSeries.coeff t) K.hU
  rw [pow_zero, one_mul, add_zero, PowerSeries.coeff_X_pow_mul'] at e
  simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_sub, map_add, PowerSeries.constantCoeff_C] at e
  refine ⟨R.pt, R.le_one _ ?_⟩
  rw [Fin.sum_univ_three]
  simp only [inv_inv]
  rw [← e]
  exact add_mem (add_mem (hτ 0 t le_rfl) (hτ 1 t le_rfl)) (hτ 2 t le_rfl)

/-- **Named hypothesis (not proved in this file): Section 4.12 with `δ = 2m - 3t = 0`** (TeX Section `sec:d2-tangent-finite-triangle`), the only
part of `TriangleHigh` not derived from the series: the divided system of an isolated nontrue
triangle with critical force order (`D² x = force`, `b = 0`). -/
def TriangleCritical (P : FlowCoeff C F) : Prop :=
  ∀ (t : ℕ) (K : TriCore P t 0 0 0), ev (K.pp 1 - K.pp 0) ≠ 0 → ev (K.pp 2 - K.pp 0) ≠ 0 →
    ev (K.pp 2 - K.pp 1) ≠ 0 → ¬ (∀ i, P.d (ev (K.pp i)) = 0) → False

/-- **Section 4.12, `δ ≥ 0`, reduced to the critical case `δ = 0`.** -/
theorem triangleHigh_of_critical [IsAlgClosed C] {P : FlowCoeff C F} (h : TriangleCritical P) :
    TriangleHigh P := by
  intro t b K h10 h20 h21 hvar
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact h t K h10 h20 h21 hvar
  · exact K.high_pos_false hb h10 h20 h21 hvar

end HighPos

end DimTwoTangent
end Saari.EqualMass
