import Saari.EqualMassDimTwo.TangentCriticalStarAlg

/-!
# Equal-Mass (`no_dim_two`): the critical star at `λ = 0` (`0 sorry`)

`saari_equal_mass.tex` Section 4.10 (`sec:d2-critical-star`), algebraic form.  The coefficient field here
is `(F, ∂_λ)` with time coordinate `ξ = λ` (the ratio of two signed lengths), and `pt` is a point
`λ = 0`.  Data: the shape functions `X, Y` (`X Y = λ²`, `(X-1)(Y-1)(1+λ)² = λ²`), the first signed
length `a`, `μ = a² λ'`, the logarithmic `λ`-derivatives `π, ν` of the first relative vector, and
the constants `α` (inertia rate), `Λ` (angular momentum), `γ` (force constant).

`critical_star_branch`: on the branch `X → 1` (`Y → 0`), the kinetic relation `hK`, the
conservation laws `hν`, `hπ`, `ha` and Newton's equation `hN` for the minus component of the
second relative vector are contradictory.  Proof: all functions are holomorphic at the point
(`λ μ` is a square root of a unit), Newton's equation gives `a = λ² h` with `h` holomorphic, the
regular logarithmic derivative of `a` then makes `a` flat, and `a` is algebraic over `C(λ)`.

`critical_star_core`: both branches, by the exchange of the circular axes.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

set_option maxHeartbeats 1600000 in
/-- **Section 4.10 at the place `λ = 0`, branch `X → 1`.** -/
theorem critical_star_branch (P : FlowCoeff C F) (pt : FlowPoint P 0)
    {X Y a μ π ν : F} {α Λ γ : C} (hγ : γ ≠ 0) (ha0 : a ≠ 0) (hμ0 : μ ≠ 0)
    (h1 : X * Y = P.ξ ^ 2)
    (h2 : (X - 1) * (Y - 1) * (1 + P.ξ) ^ 2 = P.ξ ^ 2)
    (hbr : pt.v (X - 1) < 1)
    (hK : 12 * μ ^ 2 * P.d X * P.d Y = algebraMap C F (Λ ^ 2 - α ^ 2))
    (hν : 2 * (2 + 2 * X * Y - X - Y) * μ * ν =
      algebraMap C F (α + Λ) - 2 * μ * (2 * X - 1) * P.d Y)
    (hπ : 2 * (2 + 2 * X * Y - X - Y) * μ * π =
      algebraMap C F (α - Λ) - 2 * μ * (2 * Y - 1) * P.d X)
    (ha : 2 * P.d a = (π + ν) * a)
    (hN : μ * (P.d (μ * (P.d Y + ν * Y)) - π * (μ * (P.d Y + ν * Y))) * P.ξ ^ 3 =
      -(algebraMap C F γ) * a * (P.ξ ^ 3 + 2 * Y - (Y - 1) * (1 + P.ξ) ^ 3)) : False := by
  have dsq : ∀ x : F, P.d (x ^ 2) = 2 * x * P.d x := fun x => by
    rw [pow_two, P.d.leibniz, smul_eq_mul]; ring
  obtain ⟨l, hl⟩ : ∃ l, l = P.ξ := ⟨_, rfl⟩
  rw [← hl] at h1 h2 hN
  have ht : pt.t = l := by rw [hl]; simp [FlowPoint.t]
  have Dl : P.d l = 1 := by rw [hl]; exact P.d_ξ
  have vl : pt.Val l 0 := ht ▸ pt.val_t
  have holl : pt.Hol l := vl.hol
  have hl0 : l ≠ 0 := ht ▸ pt.t_ne_zero
  have v2 := pt.val_ofNat 2
  have h20 : (2 : F) ≠ 0 := v2.ne_zero two_ne_zero
  have v1l : pt.Val (1 + l) 1 := (pt.val_one.add vl).congr (by norm_num)
  have h1l0 : 1 + l ≠ 0 := v1l.ne_zero one_ne_zero
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (1 + l)⁻¹ := ⟨_, rfl⟩
  have hιm : (1 + l) * ι = 1 := by rw [hι]; exact mul_inv_cancel₀ h1l0
  have vι : pt.Val ι 1 := by rw [hι]; exact (v1l.inv one_ne_zero).congr (by norm_num)
  have Dι : P.d ι = -ι ^ 2 := by
    rw [hι, P.d.leibniz_inv, map_add, P.d.map_one_eq_zero, Dl]; simp
  -- the sum `s = X + Y`
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + l ^ 2 - l ^ 2 * ι ^ 2 := ⟨_, rfl⟩
  have vs : pt.Val s 1 := by
    rw [hs]
    exact ((pt.val_one.add (vl.pow 2)).sub ((vl.pow 2).mul (vι.pow 2))).congr (by norm_num)
  have hXY : X + Y = s := by
    rw [hs]
    linear_combination h1 - ι ^ 2 * h2 + (X - 1) * (Y - 1) * ((1 + l) * ι + 1) * hιm
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = 2 - 2 * ι ^ 2 + 2 * l * ι ^ 3 := ⟨_, rfl⟩
  have vs₁ : pt.Val s₁ 0 := by
    rw [hs₁]
    exact ((v2.sub (v2.mul (vι.pow 2))).add ((v2.mul vl).mul (vι.pow 3))).congr (by norm_num)
  have Ds : P.d s = l * s₁ := by
    rw [hs, hs₁, map_sub, map_add, P.d.map_one_eq_zero, P.d.leibniz, dsq, dsq, Dl, Dι]
    simp only [smul_eq_mul]; ring
  -- the difference `ρ = X - Y`, a square root of a unit
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = X - Y := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = s ^ 2 - 4 * l ^ 2 := by
    rw [hρ]; linear_combination (X + Y + s) * hXY - 4 * h1
  have vdisc : pt.Val (s ^ 2 - 4 * l ^ 2) 1 :=
    ((vs.pow 2).sub ((pt.val_ofNat 4).mul (vl.pow 2))).congr (by norm_num)
  have holρ : pt.Hol ρ := FlowPoint.Hol.sqrt hρ2 vdisc.hol (vdisc.unit one_ne_zero)
  have v2i : pt.Val (2 : F)⁻¹ (2 : C)⁻¹ := v2.inv two_ne_zero
  have hX2 : X = (ρ + s) * 2⁻¹ := by
    rw [hρ, ← hXY]; field_simp; ring
  have vX : pt.Val X 1 := by
    refine ⟨?_, by rw [map_one]; exact hbr⟩
    rw [hX2]; exact (holρ.add vs.hol).mul v2i.hol
  have hY : Y = s - X := by linear_combination hXY
  have vY : pt.Val Y 0 := by
    rw [hY]; exact (vs.sub vX).congr (by norm_num)
  have hX0 : X ≠ 0 := vX.ne_zero one_ne_zero
  have vXi : pt.Val X⁻¹ 1 := (vX.inv one_ne_zero).congr (by norm_num)
  have hYX : Y = l ^ 2 * X⁻¹ := by
    field_simp; linear_combination h1
  have vρ : pt.Val ρ 1 := by
    have e : ρ = 2 * X - s := by rw [hρ]; linear_combination -hXY
    rw [e]; exact ((v2.mul vX).sub vs).congr (by norm_num)
  have hρ0 : ρ ≠ 0 := vρ.ne_zero one_ne_zero
  -- implicit differentiation
  have hquad : X ^ 2 - s * X + l ^ 2 = 0 := by linear_combination -h1 + X * hXY
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = (X * s₁ - 2) * ρ⁻¹ := ⟨_, rfl⟩
  have vX₁ : pt.Val X₁ (-2) := by
    rw [hX₁]
    exact (((vX.mul vs₁).sub v2).mul (vρ.inv one_ne_zero)).congr (by norm_num)
  have DX : P.d X = l * X₁ := by
    have h := congrArg P.d hquad
    rw [map_add, map_sub, dsq, P.d.leibniz, dsq, Ds, Dl, map_zero] at h
    simp only [smul_eq_mul] at h
    have e : ρ = 2 * X - s := by rw [hρ]; linear_combination -hXY
    rw [hX₁]
    field_simp
    rw [e]
    linear_combination h
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ = s₁ - X₁ := ⟨_, rfl⟩
  have vY₁ : pt.Val Y₁ 2 := by
    rw [hY₁]; exact (vs₁.sub vX₁).congr (by norm_num)
  have DY : P.d Y = l * Y₁ := by
    rw [hY, map_sub, Ds, DX, hY₁]; ring
  have hX₁0 : X₁ ≠ 0 := vX₁.ne_zero (by norm_num)
  have hY₁0 : Y₁ ≠ 0 := vY₁.ne_zero (by norm_num)
  -- `M = λ μ` is a square root of a unit
  obtain ⟨M, hM⟩ : ∃ M, M = l * μ := ⟨_, rfl⟩
  have hM0 : M ≠ 0 := by rw [hM]; exact mul_ne_zero hl0 hμ0
  obtain ⟨W, hW⟩ : ∃ W, W = 12 * X₁ * Y₁ := ⟨_, rfl⟩
  have vW : pt.Val W (-48) := by
    rw [hW]; exact (((pt.val_ofNat 12).mul vX₁).mul vY₁).congr (by norm_num)
  have hW0 : W ≠ 0 := vW.ne_zero (by norm_num)
  have hMW : M ^ 2 * W = algebraMap C F (Λ ^ 2 - α ^ 2) := by
    rw [← hK, DX, DY, hM, hW]; ring
  have hκ : Λ ^ 2 - α ^ 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hMW
    exact mul_ne_zero (pow_ne_zero 2 hM0) hW0 hMW
  have hM2 : M ^ 2 = algebraMap C F (Λ ^ 2 - α ^ 2) * W⁻¹ := by
    rw [← hMW]; field_simp
  have vM2 : pt.Val (algebraMap C F (Λ ^ 2 - α ^ 2) * W⁻¹) ((Λ ^ 2 - α ^ 2) * (-48)⁻¹) :=
    (pt.val_const _).mul (vW.inv (by norm_num))
  have hu : (Λ ^ 2 - α ^ 2) * (-48 : C)⁻¹ ≠ 0 := mul_ne_zero hκ (by norm_num)
  have holM : pt.Hol M := FlowPoint.Hol.sqrt hM2 vM2.hol (vM2.unit hu)
  have vM1 : pt.v M = 1 := val_eq_one_of_sq hM2 (vM2.unit hu)
  have holMi : pt.Hol M⁻¹ := holM.inv vM1
  have hμi : l * M⁻¹ = μ⁻¹ := by rw [hM]; field_simp
  -- `H`, `ν`, `π`
  obtain ⟨H, hH⟩ : ∃ H, H = 2 + 2 * X * Y - X - Y := ⟨_, rfl⟩
  rw [← hH] at hν hπ
  have vH : pt.Val H 1 := by
    rw [hH]; exact (((v2.add ((v2.mul vX).mul vY)).sub vX).sub vY).congr (by norm_num)
  have hH0 : H ≠ 0 := vH.ne_zero one_ne_zero
  have v2H : pt.Val (2 * H) 2 := (v2.mul vH).congr (by norm_num)
  have h2H0 : 2 * H ≠ 0 := v2H.ne_zero two_ne_zero
  have hol2Hi : pt.Hol (2 * H)⁻¹ := (v2H.inv two_ne_zero).hol
  have ν_eq : ν = (algebraMap C F (α + Λ) * (l * M⁻¹) - 2 * (2 * X - 1) * (l * Y₁)) *
      (2 * H)⁻¹ := by
    rw [hμi]; rw [DY] at hν
    field_simp
    linear_combination hν
  have π_eq : π = (algebraMap C F (α - Λ) * (l * M⁻¹) - 2 * (2 * Y - 1) * (l * X₁)) *
      (2 * H)⁻¹ := by
    rw [hμi]; rw [DX] at hπ
    field_simp
    linear_combination hπ
  have holν : pt.Hol ν := by
    rw [ν_eq]
    exact (((pt.hol_const _).mul (holl.mul holMi)).sub
      ((v2.hol.mul ((v2.hol.mul vX.hol).sub pt.val_one.hol)).mul (holl.mul vY₁.hol))).mul hol2Hi
  have holπ : pt.Hol π := by
    rw [π_eq]
    exact (((pt.hol_const _).mul (holl.mul holMi)).sub
      ((v2.hol.mul ((v2.hol.mul vY.hol).sub pt.val_one.hol)).mul (holl.mul vX₁.hol))).mul hol2Hi
  -- the momentum `w0`
  obtain ⟨w0, hw0⟩ : ∃ w, w = μ * (P.d Y + ν * Y) := ⟨_, rfl⟩
  rw [← hw0] at hN
  have w0_eq : w0 = M * (Y₁ + ν * l * X⁻¹) := by
    rw [hw0, DY, hM]
    conv_lhs => rw [hYX]
    ring
  have holw0 : pt.Hol w0 := by
    rw [w0_eq]; exact holM.mul (vY₁.hol.add ((holν.mul holl).mul vXi.hol))
  -- Newton: `a = λ² h`
  obtain ⟨R, hR⟩ : ∃ R, R = l ^ 3 + 2 * Y - (Y - 1) * (1 + l) ^ 3 := ⟨_, rfl⟩
  rw [← hR] at hN
  have vR : pt.Val R 1 := by
    rw [hR]
    exact (((vl.pow 3).add (v2.mul vY)).sub ((vY.sub pt.val_one).mul (v1l.pow 3))).congr
      (by norm_num)
  have vγR : pt.Val (algebraMap C F γ * R) γ := ((pt.val_const γ).mul vR).congr (by ring)
  have hγR0 : algebraMap C F γ * R ≠ 0 := vγR.ne_zero hγ
  obtain ⟨h, hh⟩ : ∃ h, h = -(M * (P.d w0 - π * w0)) * (algebraMap C F γ * R)⁻¹ := ⟨_, rfl⟩
  have holh : pt.Hol h := by
    rw [hh]
    exact ((holM.mul (holw0.deriv.sub (holπ.mul holw0))).neg).mul (vγR.inv hγ).hol
  have a_eq : a = pt.t ^ (1 + 1) * h := by
    rw [ht, hh, ← mul_assoc]
    refine (eq_mul_inv_iff_mul_eq₀ hγR0).mpr ?_
    rw [hM]
    linear_combination hN
  have hD : P.d a = ((π + ν) * 2⁻¹) * a := by
    field_simp; linear_combination ha
  have flat := pt.flat_of_logDeriv' ((holπ.add holν).mul v2i.hol) hD 1 holh a_eq
  -- algebraicity of `a`
  have lA : l ∈ P.algCl := by rw [hl]; exact P.algCl_xi
  have A2 : (2 : F) ∈ P.algCl := P.algCl_ofNat 2
  have ιA : ι ∈ P.algCl := by
    rw [hι]; exact P.algCl.inv_mem (P.algCl.add_mem P.algCl.one_mem lA)
  have sA : s ∈ P.algCl := by
    rw [hs]
    exact P.algCl.sub_mem (P.algCl.add_mem P.algCl.one_mem (P.algCl.pow_mem lA 2))
      (P.algCl.mul_mem (P.algCl.pow_mem lA 2) (P.algCl.pow_mem ιA 2))
  have ρA : ρ ∈ P.algCl := by
    apply P.algCl_of_sq
    rw [hρ2]
    exact P.algCl.sub_mem (P.algCl.pow_mem sA 2)
      (P.algCl.mul_mem (P.algCl_ofNat 4) (P.algCl.pow_mem lA 2))
  have XA : X ∈ P.algCl := by
    rw [hX2]; exact P.algCl.mul_mem (P.algCl.add_mem ρA sA) (P.algCl.inv_mem A2)
  have YA : Y ∈ P.algCl := by rw [hY]; exact P.algCl.sub_mem sA XA
  have DXA : P.d X ∈ P.algCl := P.algCl_d XA
  have DYA : P.d Y ∈ P.algCl := P.algCl_d YA
  have μA : μ ∈ P.algCl := by
    apply P.algCl_of_sq
    have hne : 12 * P.d X * P.d Y ≠ 0 := by
      rw [DX, DY]
      exact mul_ne_zero (mul_ne_zero (pt.val_ofNat 12 |>.ne_zero (by norm_num))
        (mul_ne_zero hl0 hX₁0)) (mul_ne_zero hl0 hY₁0)
    have e : μ ^ 2 = algebraMap C F (Λ ^ 2 - α ^ 2) * (12 * P.d X * P.d Y)⁻¹ := by
      refine (eq_mul_inv_iff_mul_eq₀ hne).mpr ?_
      rw [← hK]; ring
    rw [e]
    exact P.algCl.mul_mem (P.algCl_const _)
      (P.algCl.inv_mem (P.algCl.mul_mem (P.algCl.mul_mem (P.algCl_ofNat 12) DXA) DYA))
  have HA : H ∈ P.algCl := by
    rw [hH]
    exact P.algCl.sub_mem (P.algCl.sub_mem (P.algCl.add_mem A2
      (P.algCl.mul_mem (P.algCl.mul_mem A2 XA) YA)) XA) YA
  have dA : (2 * H * μ)⁻¹ ∈ P.algCl :=
    P.algCl.inv_mem (P.algCl.mul_mem (P.algCl.mul_mem A2 HA) μA)
  have νA : ν ∈ P.algCl := by
    have e : ν = (algebraMap C F (α + Λ) - 2 * μ * (2 * X - 1) * P.d Y) * (2 * H * μ)⁻¹ := by
      field_simp; linear_combination hν
    rw [e]
    exact P.algCl.mul_mem (P.algCl.sub_mem (P.algCl_const _)
      (P.algCl.mul_mem (P.algCl.mul_mem (P.algCl.mul_mem A2 μA)
        (P.algCl.sub_mem (P.algCl.mul_mem A2 XA) P.algCl.one_mem)) DYA)) dA
  have πA : π ∈ P.algCl := by
    have e : π = (algebraMap C F (α - Λ) - 2 * μ * (2 * Y - 1) * P.d X) * (2 * H * μ)⁻¹ := by
      field_simp; linear_combination hπ
    rw [e]
    exact P.algCl.mul_mem (P.algCl.sub_mem (P.algCl_const _)
      (P.algCl.mul_mem (P.algCl.mul_mem (P.algCl.mul_mem A2 μA)
        (P.algCl.sub_mem (P.algCl.mul_mem A2 YA) P.algCl.one_mem)) DXA)) dA
  have w0A : w0 ∈ P.algCl := by
    rw [hw0]; exact P.algCl.mul_mem μA (P.algCl.add_mem DYA (P.algCl.mul_mem νA YA))
  have RA : R ∈ P.algCl := by
    rw [hR]
    exact P.algCl.sub_mem (P.algCl.add_mem (P.algCl.pow_mem lA 3) (P.algCl.mul_mem A2 YA))
      (P.algCl.mul_mem (P.algCl.sub_mem YA P.algCl.one_mem)
        (P.algCl.pow_mem (P.algCl.add_mem P.algCl.one_mem lA) 3))
  have aA : a ∈ P.algCl := by
    have e : a = -(μ * (P.d w0 - π * w0) * l ^ 3) * (algebraMap C F γ * R)⁻¹ := by
      refine (eq_mul_inv_iff_mul_eq₀ hγR0).mpr ?_
      linear_combination hN
    rw [e]
    exact P.algCl.mul_mem (P.algCl.neg_mem (P.algCl.mul_mem (P.algCl.mul_mem μA
      (P.algCl.sub_mem (P.algCl_d w0A) (P.algCl.mul_mem πA w0A))) (P.algCl.pow_mem lA 3)))
      (P.algCl.inv_mem (P.algCl.mul_mem (P.algCl_const _) RA))
  obtain ⟨k, hk⟩ := pt.not_flat aA ha0
  exact hk (flat k)

/-- **Section 4.10 at the place `λ = 0`**, both branches (`X → 1` or `Y → 1`; the second is
the first after the exchange of the two circular axes). -/
theorem critical_star_core (P : FlowCoeff C F) (pt : FlowPoint P 0)
    {X Y a μ π ν : F} {α Λ γ : C} (hγ : γ ≠ 0) (ha0 : a ≠ 0) (hμ0 : μ ≠ 0)
    (h1 : X * Y = P.ξ ^ 2)
    (h2 : (X - 1) * (Y - 1) * (1 + P.ξ) ^ 2 = P.ξ ^ 2)
    (hK : 12 * μ ^ 2 * P.d X * P.d Y = algebraMap C F (Λ ^ 2 - α ^ 2))
    (hν : 2 * (2 + 2 * X * Y - X - Y) * μ * ν =
      algebraMap C F (α + Λ) - 2 * μ * (2 * X - 1) * P.d Y)
    (hπ : 2 * (2 + 2 * X * Y - X - Y) * μ * π =
      algebraMap C F (α - Λ) - 2 * μ * (2 * Y - 1) * P.d X)
    (ha : 2 * P.d a = (π + ν) * a)
    (hNY : μ * (P.d (μ * (P.d Y + ν * Y)) - π * (μ * (P.d Y + ν * Y))) * P.ξ ^ 3 =
      -(algebraMap C F γ) * a * (P.ξ ^ 3 + 2 * Y - (Y - 1) * (1 + P.ξ) ^ 3))
    (hNX : μ * (P.d (μ * (P.d X + π * X)) - ν * (μ * (P.d X + π * X))) * P.ξ ^ 3 =
      -(algebraMap C F γ) * a * (P.ξ ^ 3 + 2 * X - (X - 1) * (1 + P.ξ) ^ 3)) : False := by
  have ht : pt.t = P.ξ := by simp [FlowPoint.t]
  have vl : pt.Val P.ξ 0 := ht ▸ pt.val_t
  have v1l : pt.Val (1 + P.ξ) 1 := (pt.val_one.add vl).congr (by norm_num)
  have hlt : pt.v ((X - 1) * (Y - 1)) < 1 := by
    have e : (X - 1) * (Y - 1) = P.ξ ^ 2 * ((1 + P.ξ) ^ 2)⁻¹ := by
      have := v1l.ne_zero one_ne_zero
      field_simp
      linear_combination h2
    rw [e]
    have hv := ((vl.pow 2).mul ((v1l.pow 2).inv (by norm_num))).2
    simpa using hv
  have hbr : pt.v (X - 1) < 1 ∨ pt.v (Y - 1) < 1 := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    rw [map_mul] at hlt
    exact absurd (one_le_mul_of_one_le_of_one_le hcon.1 hcon.2) (not_le.mpr hlt)
  rcases hbr with hbr | hbr
  · exact critical_star_branch P pt hγ ha0 hμ0 h1 h2 hbr hK hν hπ ha hNY
  · refine critical_star_branch P pt (X := Y) (Y := X) (π := ν) (ν := π) (α := α) (Λ := -Λ)
      hγ ha0 hμ0 (by rw [mul_comm]; exact h1) (by rw [← h2]; ring) hbr ?_ ?_ ?_ ?_ hNX
    · have e : (-Λ) ^ 2 - α ^ 2 = Λ ^ 2 - α ^ 2 := by ring
      rw [e, ← hK]; ring
    · rw [← sub_eq_add_neg]
      linear_combination hπ
    · rw [sub_neg_eq_add]
      linear_combination hν
    · linear_combination ha

end DimTwoTangent
end Saari.EqualMass
