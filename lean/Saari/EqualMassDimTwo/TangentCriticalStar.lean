import Saari.EqualMassDimTwo.TangentCriticalStarCore
import Saari.EqualMassDimTwo.TangentInfiniteStar

/-!
# Equal-Mass (`no_dim_two`): exclusion of the critical star system (`0 sorry`)

`saari_equal_mass.tex` Section 4.10 (`sec:d2-critical-star`).  Main result:

`criticalStarExclusion (P : FlowCoeff C F) : CriticalStarExclusion P`

for EVERY coefficient field `P : FlowCoeff C F` (`C` of characteristic zero), i.e. exactly the
hypothesis `hE` of `StarCore.ratio_const_of_crit` / `TangentPoleModel.star_lengths_const` /
`star_critical_plus_ratio_const`.

Proof (algebraic replacement of the analytic continuation to `λ = 0` of the TeX proof).
Suppose `λ = b02 / b01` is not constant.  Then `λ` is transcendental over `C`, and
`D = (λ')⁻¹ d` is a derivation with `D λ = 1` and the same constants: a new `FlowCoeff` with time
coordinate `λ`.  In relative coordinates `p, q = X p` (plus) and `m, n = Y m` (minus), with
`a = b01`, `a² = p m`:

* `X Y = λ²`, `(X - 1)(Y - 1)(1 + λ)² = λ²` (shape equations, from `∑ 1/b = 0`);
* Lagrange-Jacobi: `(3 Q)' = α` is constant; the angular momentum `3 L = Λ` is constant;
* with `μ = a² λ'`, `π = D p / p`, `ν = D m / m`: the two conservation laws and the zero kinetic
  product give `2 H μ ν = α + Λ - 2 μ (2X-1) D Y`, `2 H μ π = α - Λ - 2 μ (2Y-1) D X`
  (`H = 2 + 2XY - X - Y = 3 G`) and `12 μ² D X D Y = Λ² - α²`;
* Newton's equations for `n = Y m` and `q = X p` transfer to `D` (`critStar_newton_transfer`).

`critical_star_core` (module `Saari.EqualMassDimTwo.TangentCriticalStarCore`) derives the contradiction
at a point `λ = 0` of the new coefficient field.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **Transfer of a relative Newton equation** to a rescaled derivation `d = ℓ D`: with
`a² = p m`, `D p = π p`, `D m = ν m`, `μ = a² ℓ` and `w = μ (D Y + ν Y)` (so that
`d (Y m) = (m / a²) w`), the equation `(Y m)'' a³ = -γ m R` reads `μ (D w - π w) = -γ a R`. -/
theorem critStar_newton_transfer (d D : Derivation C F F) {ℓ : F} (hdD : ∀ x, d x = ℓ * D x)
    {a p m π ν μ Y γ' R : F} (ha0 : a ≠ 0) (hm0 : m ≠ 0)
    (hpm : a ^ 2 = p * m) (hp : D p = π * p) (hm : D m = ν * m) (hμ : μ = a ^ 2 * ℓ)
    (hNewt : d (d (Y * m)) * a ^ 3 = -γ' * m * R) :
    μ * (D (μ * (D Y + ν * Y)) - π * (μ * (D Y + ν * Y))) = -γ' * a * R := by
  have dmul : ∀ x y : F, D (x * y) = x * D y + y * D x := fun x y => by
    rw [D.leibniz]; simp [smul_eq_mul]
  obtain ⟨w, hw⟩ : ∃ w, w = μ * (D Y + ν * Y) := ⟨_, rfl⟩
  rw [← hw]
  obtain ⟨z, hz⟩ : ∃ z, z = d (Y * m) := ⟨_, rfl⟩
  rw [← hz, hdD z] at hNewt
  have hza : z * a ^ 2 = m * w := by
    rw [hz, hdD, dmul, hm, hw, hμ]; ring
  have hDa : D (a ^ 2) = (π + ν) * a ^ 2 := by
    rw [hpm, dmul, hm, hp]; ring
  have hDz : a ^ 2 * D z = m * (D w - π * w) := by
    have h := congrArg D hza
    rw [dmul, dmul, hDa, hm] at h
    linear_combination h - (π + ν) * hza
  apply mul_left_cancel₀ hm0
  rw [hμ]
  linear_combination -a ^ 2 * ℓ * hDz + a * hNewt

set_option maxHeartbeats 1600000 in
/-- **Section 4.10: exclusion of the critical star system.**  A centered planar Newtonian triple
of unit masses in circular coordinates with zero doubled kinetic product and zero signed
potential has constant ratios of its three nonzero signed lengths, over any flow-box coefficient
field. -/
theorem criticalStarExclusion (P : FlowCoeff C F) : CriticalStarExclusion P := by
  intro Pc Mc a b02 b12 g hg ha0 hb02 hb12 h01 h02 h12 hPc hMc hN hkin hpot
  by_contra hcon
  have dmul : ∀ x y : F, P.d (x * y) = x * P.d y + y * P.d x := fun x y => by
    rw [P.d.leibniz]; simp [smul_eq_mul]
  have d2 : P.d (2 : F) = 0 := d_ofNat_inf P.d 2
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  obtain ⟨cg, hcg⟩ : ∃ cg, cg = algebraMap C F g := ⟨_, rfl⟩
  rw [← hcg] at hN
  -- the ratio `λ`
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = b02 / a := ⟨_, rfl⟩
  have hb02e : b02 = a * lam := by rw [hlam]; field_simp
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h, mul_zero] at hb02e; exact hb02 hb02e
  have i1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have i2 : b02 * b02⁻¹ = 1 := mul_inv_cancel₀ hb02
  have i3 : b12 * b12⁻¹ = 1 := mul_inv_cancel₀ hb12
  have hsum : b02 * b12 + a * b12 + a * b02 = 0 := by
    linear_combination (a * b02 * b12) * hpot - b02 * b12 * i1 - a * b12 * i2 - a * b02 * i3
  have hb12e : b12 * (1 + lam) = -(a * lam) := by
    apply mul_left_cancel₀ ha0
    rw [hb02e] at hsum
    linear_combination hsum
  have h1lam : 1 + lam ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb12e
    exact mul_ne_zero ha0 hlam0 (neg_eq_zero.mp hb12e.symm)
  have hdl : P.d lam ≠ 0 := by
    intro h
    apply hcon
    rw [← hlam]
    refine ⟨h, ?_⟩
    have e : b12 / a = -lam * (1 + lam)⁻¹ := by
      field_simp
      linear_combination hb12e
    rw [e, dmul, P.d.leibniz_inv, map_neg, map_add, h]
    simp
  -- relative coordinates
  obtain ⟨p, hp⟩ : ∃ p, p = Pc 0 - Pc 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Pc 0 - Pc 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Mc 0 - Mc 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Mc 0 - Mc 2 := ⟨_, rfl⟩
  have h01' : a ^ 2 = p * m := by rw [hp, hm]; exact h01
  have h02' : (a * lam) ^ 2 = q * n := by rw [hq, hn, ← hb02e]; exact h02
  have h12' : b12 ^ 2 = (q - p) * (n - m) := by rw [hq, hn, hp, hm, h12]; ring
  have hpm0 : p * m ≠ 0 := by rw [← h01']; exact pow_ne_zero 2 ha0
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpm0
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hpm0
  obtain ⟨w01, hw01⟩ : ∃ w, w = a⁻¹ ^ 3 := ⟨_, rfl⟩
  obtain ⟨w02, hw02⟩ : ∃ w, w = b02⁻¹ ^ 3 := ⟨_, rfl⟩
  obtain ⟨w12, hw12⟩ : ∃ w, w = b12⁻¹ ^ 3 := ⟨_, rfl⟩
  rw [← hw01, ← hw02, ← hw12] at hN
  obtain ⟨hP0, hP1, hP2⟩ := hN Pc (Or.inl rfl)
  obtain ⟨hM0, hM1, hM2⟩ := hN Mc (Or.inr rfl)
  have ddp : P.d (P.d p) = -cg * (2 * p * w01 + q * w02 - (q - p) * w12) := by
    rw [hp, hq, map_sub, map_sub, hP0, hP1]; ring
  have ddq : P.d (P.d q) = -cg * (p * w01 + 2 * q * w02 + (q - p) * w12) := by
    rw [hp, hq, map_sub, map_sub, hP0, hP2]; ring
  have ddm : P.d (P.d m) = -cg * (2 * m * w01 + n * w02 - (n - m) * w12) := by
    rw [hm, hn, map_sub, map_sub, hM0, hM1]; ring
  have ddn : P.d (P.d n) = -cg * (m * w01 + 2 * n * w02 + (n - m) * w12) := by
    rw [hm, hn, map_sub, map_sub, hM0, hM2]; ring
  -- the potential in relative form
  have hW : p * m * w01 + q * n * w02 + (q - p) * (n - m) * w12 = 0 := by
    have e1 : a ^ 2 * w01 = a⁻¹ := by rw [hw01]; field_simp
    have e2 : b02 ^ 2 * w02 = b02⁻¹ := by rw [hw02]; field_simp
    have e3 : b12 ^ 2 * w12 = b12⁻¹ := by rw [hw12]; field_simp
    rw [← hb02e] at h02'
    linear_combination hpot + e1 + e2 + e3 - w01 * h01' - w02 * h02' - w12 * h12'
  -- the kinetic product in relative form
  have eP0 : 3 * P.d (Pc 0) = P.d p + P.d q := by
    have h := congrArg P.d hPc
    rw [hp, hq]
    simp only [map_sub, map_add, map_zero] at h ⊢
    linear_combination h
  have eP1 : 3 * P.d (Pc 1) = P.d q - 2 * P.d p := by
    have h := congrArg P.d hPc
    rw [hp, hq]
    simp only [map_sub, map_add, map_zero] at h ⊢
    linear_combination h
  have eP2 : 3 * P.d (Pc 2) = P.d p - 2 * P.d q := by
    have h := congrArg P.d hPc
    rw [hp, hq]
    simp only [map_sub, map_add, map_zero] at h ⊢
    linear_combination h
  have eM0 : 3 * P.d (Mc 0) = P.d m + P.d n := by
    have h := congrArg P.d hMc
    rw [hm, hn]
    simp only [map_sub, map_add, map_zero] at h ⊢
    linear_combination h
  have eM1 : 3 * P.d (Mc 1) = P.d n - 2 * P.d m := by
    have h := congrArg P.d hMc
    rw [hm, hn]
    simp only [map_sub, map_add, map_zero] at h ⊢
    linear_combination h
  have eM2 : 3 * P.d (Mc 2) = P.d m - 2 * P.d n := by
    have h := congrArg P.d hMc
    rw [hm, hn]
    simp only [map_sub, map_add, map_zero] at h ⊢
    linear_combination h
  have hkin' : 2 * P.d p * P.d m + 2 * P.d q * P.d n - P.d p * P.d n - P.d q * P.d m = 0 := by
    have h : 3 * (2 * P.d p * P.d m + 2 * P.d q * P.d n - P.d p * P.d n - P.d q * P.d m) = 0 := by
      linear_combination 9 * hkin - 3 * P.d (Mc 0) * eP0 - (P.d p + P.d q) * eM0
        - 3 * P.d (Mc 1) * eP1 - (P.d q - 2 * P.d p) * eM1
        - 3 * P.d (Mc 2) * eP2 - (P.d p - 2 * P.d q) * eM2
    exact (mul_eq_zero.mp h).resolve_left h3
  -- Lagrange-Jacobi: the inertia rate is constant
  obtain ⟨Q₃, hQ⟩ : ∃ Q₃, Q₃ = 2 * (p * m) + 2 * (q * n) - p * n - q * m := ⟨_, rfl⟩
  have dQ : P.d Q₃ = 2 * (p * P.d m + m * P.d p) + 2 * (q * P.d n + n * P.d q)
      - (p * P.d n + n * P.d p) - (q * P.d m + m * P.d q) := by
    rw [hQ]; simp only [map_add, map_sub, dmul, d2]; ring
  have ddQ : P.d (P.d Q₃) = 0 := by
    rw [dQ]
    simp only [map_add, map_sub, dmul, d2, ddp, ddq, ddm, ddn]
    linear_combination 2 * hkin' - 6 * cg * hW
  obtain ⟨α, hα⟩ := P.const _ ddQ
  -- the angular momentum is constant
  obtain ⟨L₃, hL⟩ : ∃ L₃, L₃ = 2 * (p * P.d m - m * P.d p) + 2 * (q * P.d n - n * P.d q)
      - (p * P.d n - n * P.d p) - (q * P.d m - m * P.d q) := ⟨_, rfl⟩
  have dL : P.d L₃ = 0 := by
    rw [hL]
    simp only [map_add, map_sub, dmul, d2, ddp, ddq, ddm, ddn]
    ring
  obtain ⟨Λ, hΛ⟩ := P.const _ dL
  -- the derivation `D = d / λ'` and its coefficient field
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = P.d lam := ⟨_, rfl⟩
  have hℓ0 : ℓ ≠ 0 := by rw [hℓ]; exact hdl
  obtain ⟨D, hD⟩ : ∃ D : Derivation C F F, D = ℓ⁻¹ • P.d := ⟨_, rfl⟩
  have hdD : ∀ x, P.d x = ℓ * D x := fun x => by
    rw [hD, Derivation.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hℓ0, one_mul]
  have hDlam : D lam = 1 := by
    apply mul_left_cancel₀ hℓ0
    rw [← hdD, mul_one, hℓ]
  obtain ⟨P', hP'd, hP'ξ⟩ : ∃ P' : FlowCoeff C F, P'.d = D ∧ P'.ξ = lam :=
    ⟨{ d := D, ξ := lam, d_ξ := hDlam,
       const := fun x hx => P.const x (by rw [hdD, hx, mul_zero]) }, rfl, rfl⟩
  obtain ⟨pt⟩ := P'.exists_flowPoint 0
  have dmulD : ∀ x y : F, D (x * y) = x * D y + y * D x := fun x y => by
    rw [D.leibniz]; simp [smul_eq_mul]
  -- shape functions
  obtain ⟨X, hX⟩ : ∃ X, X = q * p⁻¹ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = n * m⁻¹ := ⟨_, rfl⟩
  have hq_eq : q = X * p := by rw [hX]; field_simp
  have hn_eq : n = Y * m := by rw [hY]; field_simp
  have h02'' : (a * lam) ^ 2 = (X * p) * (Y * m) := by rw [← hq_eq, ← hn_eq]; exact h02'
  have h12'' : b12 ^ 2 = (X * p - p) * (Y * m - m) := by rw [← hq_eq, ← hn_eq]; exact h12'
  have hXY : X * Y = lam ^ 2 := by
    apply mul_right_cancel₀ hpm0
    linear_combination -h02'' + lam ^ 2 * h01'
  have hXY2 : (X - 1) * (Y - 1) * (1 + lam) ^ 2 = lam ^ 2 := by
    apply mul_right_cancel₀ hpm0
    linear_combination -(1 + lam) ^ 2 * h12'' + (b12 * (1 + lam) - a * lam) * hb12e
      + lam ^ 2 * h01'
  -- logarithmic derivatives
  obtain ⟨π, hπd⟩ : ∃ π, π = D p * p⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = D m * m⁻¹ := ⟨_, rfl⟩
  have hDp : D p = π * p := by rw [hπd]; field_simp
  have hDm : D m = ν * m := by rw [hνd]; field_simp
  have hDq : D q = (X * π + D X) * p := by rw [hq_eq, dmulD, hDp]; ring
  have hDn : D n = (Y * ν + D Y) * m := by rw [hn_eq, dmulD, hDm]; ring
  have dp_eq : P.d p = ℓ * (π * p) := by rw [hdD, hDp]
  have dm_eq : P.d m = ℓ * (ν * m) := by rw [hdD, hDm]
  have dq_eq : P.d q = ℓ * ((X * π + D X) * p) := by rw [hdD, hDq]
  have dn_eq : P.d n = ℓ * ((Y * ν + D Y) * m) := by rw [hdD, hDn]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = a ^ 2 * ℓ := ⟨_, rfl⟩
  have hμ0 : μ ≠ 0 := by rw [hμ]; exact mul_ne_zero (pow_ne_zero 2 ha0) hℓ0
  obtain ⟨H, hH⟩ : ∃ H, H = 2 + 2 * X * Y - X - Y := ⟨_, rfl⟩
  have Aα : algebraMap C F α =
      μ * ((π + ν) * H + (2 * X - 1) * D Y + (2 * Y - 1) * D X) := by
    rw [hα, dQ, dp_eq, dm_eq, dq_eq, dn_eq, hq_eq, hn_eq, hμ, hH]
    linear_combination (-ℓ * ((π + ν) * (2 + 2 * X * Y - X - Y) + (2 * X - 1) * D Y
      + (2 * Y - 1) * D X)) * h01'
  have BΛ : algebraMap C F Λ =
      μ * ((ν - π) * H + (2 * X - 1) * D Y - (2 * Y - 1) * D X) := by
    rw [hΛ, hL, dp_eq, dm_eq, dq_eq, dn_eq, hq_eq, hn_eq, hμ, hH]
    linear_combination (-ℓ * ((ν - π) * (2 + 2 * X * Y - X - Y) + (2 * X - 1) * D Y
      - (2 * Y - 1) * D X)) * h01'
  have hKin : π * ν * H + π * (2 * X - 1) * D Y + ν * (2 * Y - 1) * D X + 2 * D X * D Y = 0 := by
    have h := hkin'
    rw [dp_eq, dm_eq, dq_eq, dn_eq] at h
    have h' : (ℓ ^ 2 * (p * m)) *
        (π * ν * H + π * (2 * X - 1) * D Y + ν * (2 * Y - 1) * D X + 2 * D X * D Y) = 0 := by
      rw [hH]; linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (pow_ne_zero 2 hℓ0) hpm0)
  -- the hypotheses of the core
  have cν : 2 * (2 + 2 * X * Y - X - Y) * μ * ν =
      algebraMap C F (α + Λ) - 2 * μ * (2 * X - 1) * D Y := by
    rw [map_add, ← hH]; linear_combination -Aα - BΛ
  have cπ : 2 * (2 + 2 * X * Y - X - Y) * μ * π =
      algebraMap C F (α - Λ) - 2 * μ * (2 * Y - 1) * D X := by
    rw [map_sub, ← hH]; linear_combination -Aα + BΛ
  have cK : 12 * μ ^ 2 * D X * D Y = algebraMap C F (Λ ^ 2 - α ^ 2) := by
    rw [map_sub, map_pow, map_pow]
    linear_combination
      (algebraMap C F α + μ * ((π + ν) * H + (2 * X - 1) * D Y + (2 * Y - 1) * D X)) * Aα
      - (algebraMap C F Λ + μ * ((ν - π) * H + (2 * X - 1) * D Y - (2 * Y - 1) * D X)) * BΛ
      + 4 * μ ^ 2 * H * hKin + (-8 * μ ^ 2 * D X * D Y) * hH
  have ca : 2 * D a = (π + ν) * a := by
    have h := congrArg D h01'
    rw [pow_two, dmulD, dmulD, hDp, hDm] at h
    apply mul_left_cancel₀ ha0
    linear_combination h - (π + ν) * h01'
  -- Newton's equations
  obtain ⟨li, hli⟩ : ∃ li, li = lam⁻¹ := ⟨_, rfl⟩
  have hlim : lam * li = 1 := by rw [hli]; exact mul_inv_cancel₀ hlam0
  have k1 : a ^ 3 * w01 = 1 := by rw [hw01]; field_simp
  have k2 : a ^ 3 * w02 = li ^ 3 := by
    have e : a * b02⁻¹ = li := by
      apply mul_right_cancel₀ (mul_ne_zero hb02 hlam0)
      linear_combination a * lam * i2 - b02 * hlim - hb02e
    rw [hw02, ← mul_pow, e]
  have k3 : a ^ 3 * w12 = -((1 + lam) * li) ^ 3 := by
    have e : a * b12⁻¹ = -((1 + lam) * li) := by
      apply mul_right_cancel₀ (mul_ne_zero hb12 hlam0)
      linear_combination a * lam * i3 + (1 + lam) * b12 * hlim + hb12e
    rw [hw12, ← mul_pow, e]; ring
  have hNY := critStar_newton_transfer P.d D hdD (γ' := cg) (Y := Y)
    (R := 1 + 2 * Y * li ^ 3 - (Y - 1) * (1 + lam) ^ 3 * li ^ 3) ha0 hm0 h01' hDp hDm hμ
    (by rw [← hn_eq, ddn, hn_eq]
        linear_combination -cg * m * k1 - 2 * cg * (Y * m) * k2 - cg * (Y * m - m) * k3)
  have hNX := critStar_newton_transfer P.d D hdD (γ' := cg) (Y := X) (p := m) (m := p)
    (R := 1 + 2 * X * li ^ 3 - (X - 1) * (1 + lam) ^ 3 * li ^ 3) ha0 hp0
    (by rw [h01']; ring) hDm hDp hμ
    (by rw [← hq_eq, ddq, hq_eq]
        linear_combination -cg * p * k1 - 2 * cg * (X * p) * k2 - cg * (X * p - p) * k3)
  have cNY : μ * (D (μ * (D Y + ν * Y)) - π * (μ * (D Y + ν * Y))) * lam ^ 3 =
      -(algebraMap C F g) * a * (lam ^ 3 + 2 * Y - (Y - 1) * (1 + lam) ^ 3) := by
    rw [hNY, ← hcg]
    linear_combination (-cg * a * (2 * Y - (Y - 1) * (1 + lam) ^ 3)
      * ((lam * li) ^ 2 + lam * li + 1)) * hlim
  have cNX : μ * (D (μ * (D X + π * X)) - ν * (μ * (D X + π * X))) * lam ^ 3 =
      -(algebraMap C F g) * a * (lam ^ 3 + 2 * X - (X - 1) * (1 + lam) ^ 3) := by
    rw [hNX, ← hcg]
    linear_combination (-cg * a * (2 * X - (X - 1) * (1 + lam) ^ 3)
      * ((lam * li) ^ 2 + lam * li + 1)) * hlim
  rw [← hP'd] at cK cν cπ ca cNY cNX
  rw [← hP'ξ] at cNY cNX hXY hXY2
  exact critical_star_core P' pt hg ha0 hμ0 hXY hXY2 cK cν cπ ca cNY cNX

end DimTwoTangent
end Saari.EqualMass
