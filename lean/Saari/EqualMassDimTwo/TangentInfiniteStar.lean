import Saari.EqualMassDimTwo.TangentInfiniteAdj
import Saari.EqualMassDimTwo.TanAlgebra

/-!
# Equal-Mass (`no_dim_two`): the star of three maximal poles (`0 sorry`)

`saari_equal_mass.tex` Sections 4.9-4.10 (`sec:d2-tangent-star`), at the level of the leading divided
internal triangle.  Notation: `p = P₀ - P₁`, `q = P₀ - P₂` the leading plus differences,
`m = M₀ - M₁`, `n = M₀ - M₂` the minus differences, `b01, b02, b12` the leading signed lengths,
`b01² = p m`, `b02² = q n`, `b12² = (q - p)(n - m)`.

* `star_delta_neg` (`δ < 0`, Section `sec:d2-tangent-star`): the centered Newtonian matrix with weights `b⁻³`
  cannot annihilate both centered columns.
* `critical_star_null_inertia` (`δ = 0`, `Q ≡ 0`, Section `sec:d2-critical-star`): cube-root phases.
* `star_plus_ratio_const` (Section `sec:d2-critical-star`): constant signed-length ratios make the plus ratio
  `q / p` constant.
* `CriticalStarExclusion` : the statement of Section 4.10 (`sec:d2-critical-star`) as a named `Prop`.
  It is NOT proved here (its TeX proof continues the solution analytically to `λ = 0`);
  `star_critical_plus_ratio_const` derives the constancy of the plus ratio from it.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **Section 4.9, `δ < 0`** (Section `sec:d2-tangent-star`). If the centered Newtonian matrix with weights
`b⁻³` annihilates both leading centered columns (forces on bodies `0` and `1` in the plus column,
on body `0` in the minus column), the configuration is collinear with positions `0, 1, u` and
`u² = ±1`, `(u-1)² = ±1`: impossible. -/
theorem star_delta_neg {K : Type*} [Field K] [CharZero K] {p q m n b01 b02 b12 : K}
    (h01 : b01 ^ 2 = p * m) (h02 : b02 ^ 2 = q * n) (h12 : b12 ^ 2 = (q - p) * (n - m))
    (hb01 : b01 ≠ 0) (hb02 : b02 ≠ 0) (hb12 : b12 ≠ 0)
    (hP0 : p * b01⁻¹ ^ 3 + q * b02⁻¹ ^ 3 = 0)
    (hP1 : -p * b01⁻¹ ^ 3 + (q - p) * b12⁻¹ ^ 3 = 0)
    (hM0 : m * b01⁻¹ ^ 3 + n * b02⁻¹ ^ 3 = 0) : False := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hb01 (pow_eq_zero_iff two_ne_zero |>.mp (by rw [h01]; ring))
  have hb3 : b01 ^ 3 ≠ 0 := pow_ne_zero 3 hb01
  have i1 : b01 ^ 3 * b01⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb01, one_pow]
  have i2 : b02 ^ 3 * b02⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb02, one_pow]
  have i3 : b12 ^ 3 * b12⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb12, one_pow]
  have c0 : p * b02 ^ 3 + q * b01 ^ 3 = 0 := by
    linear_combination (b01 ^ 3 * b02 ^ 3) * hP0 - p * b02 ^ 3 * i1 - q * b01 ^ 3 * i2
  have cM0 : m * b02 ^ 3 + n * b01 ^ 3 = 0 := by
    linear_combination (b01 ^ 3 * b02 ^ 3) * hM0 - m * b02 ^ 3 * i1 - n * b01 ^ 3 * i2
  have c1 : -p * b12 ^ 3 + (q - p) * b01 ^ 3 = 0 := by
    linear_combination (b01 ^ 3 * b12 ^ 3) * hP1 + p * b12 ^ 3 * i1 - (q - p) * b01 ^ 3 * i3
  obtain ⟨u, hq⟩ : ∃ u, q = u * p := ⟨q / p, by field_simp⟩
  have hn : n = u * m := by
    have h0 : b01 ^ 3 * (n * p - q * m) = 0 := by linear_combination p * cM0 - m * c0
    have h1 := (mul_eq_zero.mp h0).resolve_left hb3
    apply mul_right_cancel₀ hp
    rw [hq] at h1
    linear_combination h1
  subst hq hn
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hb02 (pow_eq_zero_iff two_ne_zero |>.mp (by rw [h02]; ring))
  have hu1 : u - 1 ≠ 0 := by
    intro h
    apply hb12
    refine pow_eq_zero_iff two_ne_zero |>.mp ?_
    rw [h12]
    linear_combination (p * (u * m - m)) * h
  have hu : u ^ 2 = 1 ∨ u ^ 2 = -1 := by
    have h0 : (b02 - u * b01) * (b02 + u * b01) = 0 := by linear_combination h02 - u ^ 2 * h01
    rcases mul_eq_zero.mp h0 with e | e
    · have e' : b02 = u * b01 := by linear_combination e
      right
      rw [e'] at c0
      have h1 : (p * u * b01 ^ 3) * (u ^ 2 + 1) = 0 := by linear_combination c0
      have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hp hu0) hb3)
      linear_combination h2
    · have e' : b02 = -(u * b01) := by linear_combination e
      left
      rw [e'] at c0
      have h1 : (p * u * b01 ^ 3) * (1 - u ^ 2) = 0 := by linear_combination c0
      have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hp hu0) hb3)
      linear_combination -h2
  have hv : (u - 1) ^ 2 = 1 ∨ (u - 1) ^ 2 = -1 := by
    have h0 : (b12 - (u - 1) * b01) * (b12 + (u - 1) * b01) = 0 := by
      linear_combination h12 - (u - 1) ^ 2 * h01
    rcases mul_eq_zero.mp h0 with e | e
    · have e' : b12 = (u - 1) * b01 := by linear_combination e
      left
      rw [e'] at c1
      have h1 : (p * (u - 1) * b01 ^ 3) * (1 - (u - 1) ^ 2) = 0 := by linear_combination c1
      have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hp hu1) hb3)
      linear_combination -h2
    · have e' : b12 = -((u - 1) * b01) := by linear_combination e
      right
      rw [e'] at c1
      have h1 : (p * (u - 1) * b01 ^ 3) * ((u - 1) ^ 2 + 1) = 0 := by linear_combination c1
      have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hp hu1) hb3)
      linear_combination h2
  exact DimTwoTan.star_collinear_exclusion u hu hv

/-- a cube root of unity is a constant. -/
lemma d_eq_zero_of_cube_eq_one (D : Derivation C F F) {x : F} (h : x ^ 3 = 1) : D x = 0 := by
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h
  have e := congrArg D h
  rw [D.leibniz_pow, D.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at e
  push_cast at e
  rcases mul_eq_zero.mp e with e | e
  · exact absurd e h3
  · exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hx)

/-- **Section 4.10, `Q ≡ 0`** (Section `sec:d2-critical-star`). Zero square sum and zero reciprocal sum of the
three signed lengths make their ratios constant cube-root phases. -/
theorem critical_star_null_inertia (D : Derivation C F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 0) (hrec : a⁻¹ + b⁻¹ + c⁻¹ = 0) :
    D (b / a) = 0 ∧ D (c / a) = 0 := by
  obtain ⟨-, -, h1, h2⟩ := DimTwoTan.cube_phases ha hb hc hsq hrec
  constructor
  · refine d_eq_zero_of_cube_eq_one D ?_
    rw [div_pow, ← h1, div_self (pow_ne_zero 3 ha)]
  · refine d_eq_zero_of_cube_eq_one D ?_
    rw [div_pow, ← h2, ← h1, div_self (pow_ne_zero 3 ha)]

/-- a root of a monic quadratic with constant coefficients is constant. -/
lemma d_eq_zero_of_quadratic (D : Derivation C F F) {X Y s t : F} (hXY : X * Y = t)
    (hsum : X + Y = s) (ds : D s = 0) (dt : D t = 0) : D X = 0 := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have hq : X * X - s * X + t = 0 := by rw [← hsum, ← hXY]; ring
  have e := congrArg D hq
  simp only [map_add, map_sub, D.leibniz, smul_eq_mul, ds, dt, map_zero, mul_zero, add_zero] at e
  have e' : (2 * X - s) * D X = 0 := by linear_combination e
  rcases mul_eq_zero.mp e' with e0 | e0
  · have e1 := congrArg D e0
    rw [map_sub, D.leibniz, d_ofNat_inf D 2, ds, map_zero] at e1
    simp only [smul_eq_mul, mul_zero, add_zero, sub_zero] at e1
    exact (mul_eq_zero.mp e1).resolve_left h2
  · exact e0

/-- **Constant signed-length ratios fix the centered plus ratio** (Section 4.10, `sec:d2-critical-star`):
the shape equations `XY = (b02/b01)²`, `(1-X)(1-Y) = (b12/b01)²` for `X = q/p`, `Y = n/m`. -/
theorem star_plus_ratio_const (D : Derivation C F F) {p q m n b01 b02 b12 : F}
    (h01 : b01 ^ 2 = p * m) (h02 : b02 ^ 2 = q * n) (h12 : b12 ^ 2 = (q - p) * (n - m))
    (hb01 : b01 ≠ 0) (d1 : D (b02 / b01) = 0) (d2 : D (b12 / b01) = 0) : D (q / p) = 0 := by
  have hpm : p * m ≠ 0 := by rw [← h01]; exact pow_ne_zero 2 hb01
  have hp : p ≠ 0 := left_ne_zero_of_mul hpm
  have hm : m ≠ 0 := right_ne_zero_of_mul hpm
  have e1 : (q / p) * (n / m) = (b02 / b01) * (b02 / b01) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← pow_two, ← pow_two, h02, h01]
  have e2 : (q / p) + (n / m) = 1 + (b02 / b01) * (b02 / b01) - (b12 / b01) * (b12 / b01) := by
    have e3 : (b12 / b01) * (b12 / b01) = (q / p - 1) * (n / m - 1) := by
      rw [div_mul_div_comm, ← pow_two, ← pow_two, h12, h01]
      field_simp
    rw [e3, ← e1]; ring
  refine d_eq_zero_of_quadratic D e1 e2 ?_ (d_mul_zero D d1 d1)
  rw [map_sub, map_add, D.map_one_eq_zero, d_mul_zero D d1 d1, d_mul_zero D d2 d2]
  simp

/-- **Section 4.10 as a named statement** (Section `sec:d2-critical-star`; NOT proved in this module).
A centered planar Newtonian triple of unit masses in circular coordinates `(Pc i, Mc i)`, with
force constant `g ≠ 0`, zero doubled kinetic product and zero signed potential, has constant
ratios of its three nonzero signed lengths. -/
def CriticalStarExclusion (P : FlowCoeff C F) : Prop :=
  ∀ (Pc Mc : Fin 3 → F) (b01 b02 b12 : F) (g : C), g ≠ 0 →
    b01 ≠ 0 → b02 ≠ 0 → b12 ≠ 0 →
    b01 ^ 2 = (Pc 0 - Pc 1) * (Mc 0 - Mc 1) →
    b02 ^ 2 = (Pc 0 - Pc 2) * (Mc 0 - Mc 2) →
    b12 ^ 2 = (Pc 1 - Pc 2) * (Mc 1 - Mc 2) →
    Pc 0 + Pc 1 + Pc 2 = 0 → Mc 0 + Mc 1 + Mc 2 = 0 →
    (∀ W : Fin 3 → F, (W = Pc ∨ W = Mc) →
      P.d (P.d (W 0)) = -algebraMap C F g * ((W 0 - W 1) * b01⁻¹ ^ 3 + (W 0 - W 2) * b02⁻¹ ^ 3) ∧
      P.d (P.d (W 1)) = -algebraMap C F g * ((W 1 - W 0) * b01⁻¹ ^ 3 + (W 1 - W 2) * b12⁻¹ ^ 3) ∧
      P.d (P.d (W 2)) = -algebraMap C F g * ((W 2 - W 0) * b02⁻¹ ^ 3 + (W 2 - W 1) * b12⁻¹ ^ 3)) →
    P.d (Pc 0) * P.d (Mc 0) + P.d (Pc 1) * P.d (Mc 1) + P.d (Pc 2) * P.d (Mc 2) = 0 →
    b01⁻¹ + b02⁻¹ + b12⁻¹ = 0 →
    P.d (b02 / b01) = 0 ∧ P.d (b12 / b01) = 0

/-- **Section 4.9-4.10, `δ = 0`**: under `CriticalStarExclusion`, the critical divided system has a
constant centered plus ratio (contradicting the curve in the projective distance boundary). -/
theorem star_critical_plus_ratio_const (P : FlowCoeff C F) (hE : CriticalStarExclusion P)
    (Pc Mc : Fin 3 → F) (b01 b02 b12 : F) (g : C) (hg : g ≠ 0)
    (hb01 : b01 ≠ 0) (hb02 : b02 ≠ 0) (hb12 : b12 ≠ 0)
    (h01 : b01 ^ 2 = (Pc 0 - Pc 1) * (Mc 0 - Mc 1))
    (h02 : b02 ^ 2 = (Pc 0 - Pc 2) * (Mc 0 - Mc 2))
    (h12 : b12 ^ 2 = (Pc 1 - Pc 2) * (Mc 1 - Mc 2))
    (hPc : Pc 0 + Pc 1 + Pc 2 = 0) (hMc : Mc 0 + Mc 1 + Mc 2 = 0)
    (hN : ∀ W : Fin 3 → F, (W = Pc ∨ W = Mc) →
      P.d (P.d (W 0)) = -algebraMap C F g * ((W 0 - W 1) * b01⁻¹ ^ 3 + (W 0 - W 2) * b02⁻¹ ^ 3) ∧
      P.d (P.d (W 1)) = -algebraMap C F g * ((W 1 - W 0) * b01⁻¹ ^ 3 + (W 1 - W 2) * b12⁻¹ ^ 3) ∧
      P.d (P.d (W 2)) = -algebraMap C F g * ((W 2 - W 0) * b02⁻¹ ^ 3 + (W 2 - W 1) * b12⁻¹ ^ 3))
    (hkin : P.d (Pc 0) * P.d (Mc 0) + P.d (Pc 1) * P.d (Mc 1) + P.d (Pc 2) * P.d (Mc 2) = 0)
    (hpot : b01⁻¹ + b02⁻¹ + b12⁻¹ = 0) :
    P.d ((Pc 0 - Pc 2) / (Pc 0 - Pc 1)) = 0 := by
  obtain ⟨d1, d2⟩ := hE Pc Mc b01 b02 b12 g hg hb01 hb02 hb12 h01 h02 h12 hPc hMc hN hkin hpot
  refine star_plus_ratio_const P.d h01 h02 ?_ hb01 d1 d2
  rw [h12]; ring

end DimTwoTangent
end Saari.EqualMass
