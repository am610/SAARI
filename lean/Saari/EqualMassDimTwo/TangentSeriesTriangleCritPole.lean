import Saari.EqualMassDimTwo.TangentSeriesTriangleCritMod
import Saari.EqualMassDimTwo.TangentSeriesTriangleHighPos

/-!
# Equal-Mass (`no_dim_two`): the pole of the critical triangle (`0 sorry`)

TeX Section 4.12, `δ = 0`, the continuation step (Section `sec:d2-tangent-finite-triangle`) in algebraic form.  The divided
centred triangle `X, M, τ` solves `X'' = N(τ) X + z^{3t} Y`, `M'' = N(τ) M + z^t Y'`.  Over a
finitely generated differential ring `O` containing the leading coefficients, all coefficients of
order `< t` are *moderate* (lie in finitely generated `d`-stable `O`-modules: linear equations
with coefficients in `O`), and the coefficients of order `t` span a Fuchsian module at a simple
zero `π` of an exterior square whose exponents are `0`; the exterior reciprocal `y`
(`ε y = -y/2`) cannot lie in it (`EigChain.no_pole`).

Main statement: `crit_pole_false`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

section CritPole

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- series with constant coefficient in `O`, coefficients of order `< N` in `R` and coefficient
of order `N` in the `O`-module `Wm ⊇ R`. -/
noncomputable def linRing (O R : Subalgebra C F) (Wm : Submodule O F) (_hOR : O ≤ R) (hRW : ∀ x ∈ R, x ∈ Wm)
    (N : ℕ) : Subring (PowerSeries F) where
  carrier := {f | ev f ∈ O ∧ (∀ n < N, PowerSeries.coeff n f ∈ R) ∧ PowerSeries.coeff N f ∈ Wm}
  mul_mem' := by
    rintro f g ⟨hf0, hfl, hfN⟩ ⟨hg0, hgl, hgN⟩
    refine ⟨by rw [map_mul]; exact O.mul_mem hf0 hg0, fun n hn => ?_, ?_⟩
    · rw [PowerSeries.coeff_mul]
      refine R.sum_mem fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact R.mul_mem (hfl _ (by omega)) (hgl _ (by omega))
    · rw [PowerSeries.coeff_mul]
      refine Wm.sum_mem fun p hp => ?_
      have hpN := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : p.1 = 0
      · have h2 : p.2 = N := by omega
        rw [h1, h2, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact critMod_mul_mem Wm hf0 hgN
      · by_cases h2 : p.2 = 0
        · have h1' : p.1 = N := by omega
          rw [h1', h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm]
          exact critMod_mul_mem Wm hg0 hfN
        · exact hRW _ (R.mul_mem (hfl _ (by omega)) (hgl _ (by omega)))
  one_mem' := by
    refine ⟨by rw [map_one]; exact O.one_mem, fun n _ => ?_, ?_⟩
    · rw [PowerSeries.coeff_one]; split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    · rw [PowerSeries.coeff_one]; split_ifs
      · exact hRW _ R.one_mem
      · exact Wm.zero_mem
  add_mem' := by
    rintro f g ⟨hf0, hfl, hfN⟩ ⟨hg0, hgl, hgN⟩
    exact ⟨by rw [map_add]; exact O.add_mem hf0 hg0,
      fun n hn => by rw [map_add]; exact R.add_mem (hfl n hn) (hgl n hn),
      by rw [map_add]; exact Wm.add_mem hfN hgN⟩
  zero_mem' := ⟨by rw [map_zero]; exact O.zero_mem, fun n _ => by rw [map_zero]; exact R.zero_mem,
    by rw [map_zero]; exact Wm.zero_mem⟩
  neg_mem' := by
    rintro f ⟨hf0, hfl, hfN⟩
    exact ⟨by rw [map_neg]; exact O.neg_mem hf0,
      fun n hn => by rw [map_neg]; exact R.neg_mem (hfl n hn),
      by rw [map_neg]; exact Wm.neg_mem hfN⟩

omit [CharZero C] in
theorem mem_linRing {O R : Subalgebra C F} {Wm : Submodule O F} {hOR : O ≤ R}
    {hRW : ∀ x ∈ R, x ∈ Wm} {N : ℕ} {f : PowerSeries F} :
    f ∈ linRing O R Wm hOR hRW N ↔
      ev f ∈ O ∧ (∀ n < N, PowerSeries.coeff n f ∈ R) ∧ PowerSeries.coeff N f ∈ Wm := Iff.rfl

/-- the top coefficient of an inverse square root. -/
theorem linRing_sqrt {O R : Subalgebra C F} {Wm : Submodule O F} {hOR : O ≤ R}
    {hRW : ∀ x ∈ R, x ∈ Wm} {N : ℕ} (hN : 0 < N) {s y : PowerSeries F} (h : s ^ 2 * y = 1)
    (hy : y ∈ linRing O R Wm hOR hRW N) (hs0 : ev s ∈ O)
    (hsl : ∀ n < N, PowerSeries.coeff n s ∈ R) : s ∈ linRing O R Wm hOR hRW N := by
  refine ⟨hs0, hsl, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = PowerSeries.coeff N s := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = s - PowerSeries.C a * z ^ N := ⟨_, rfl⟩
  have hs'L : s' ∈ linRing O R Wm hOR hRW N := by
    refine ⟨?_, fun n hn => ?_, ?_⟩
    · rw [hs', map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
        mul_zero, sub_zero]
      exact hs0
    · rw [hs', map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega),
        mul_zero, sub_zero]
      exact hsl n hn
    · rw [hs', map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one,
        ha, sub_self]
      exact Wm.zero_mem
  have hA : PowerSeries.coeff N (s' ^ 2 * y) ∈ Wm :=
    ((linRing O R Wm hOR hRW N).mul_mem (pow_mem hs'L 2) hy).2.2
  have e : s ^ 2 * y = s' ^ 2 * y +
      z ^ N * (PowerSeries.C a * (2 * s' * y + PowerSeries.C a * z ^ N * y)) := by
    rw [hs']; ring
  have e2 := congrArg (PowerSeries.coeff N) (e.symm.trans h)
  rw [map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_one,
    ite_eq_right (by omega)] at e2
  simp only [map_mul, map_add, map_pow, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, zero_pow (by omega : N ≠ 0), mul_zero, zero_mul,
    add_zero] at e2
  have e0 := congrArg ev h
  simp only [map_mul, map_pow, map_one] at e0
  have hs'0 : ev s' = ev s := by
    rw [hs', map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      mul_zero, sub_zero]
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have e3 : (ev (2 : PowerSeries F)) = 2 := by
    rw [← map_ofNat (PowerSeries.C (R := F)) 2, PowerSeries.constantCoeff_C]
  rw [hs'0, e3] at e2
  have key : a = algebraMap C F (-(2⁻¹ : C)) * (ev s * PowerSeries.coeff N (s' ^ 2 * y)) := by
    rw [map_neg, map_inv₀, map_ofNat]
    field_simp
    linear_combination (ev s) * e2 - 2 * a * e0
  rw [← ha, key]
  exact critMod_algebraMap_mul_mem Wm _ (critMod_mul_mem Wm hs0 hA)

/-- the three divided forces of a centred triple. -/
noncomputable def starF (s W : Fin 3 → PowerSeries F) : Fin 3 → PowerSeries F
  | 0 => s 0 ^ 3 * (W 1 - W 0) + s 1 ^ 3 * (W 2 - W 0)
  | 1 => s 0 ^ 3 * (W 0 - W 1) + s 2 ^ 3 * (W 2 - W 1)
  | 2 => s 1 ^ 3 * (W 0 - W 2) + s 2 ^ 3 * (W 1 - W 2)

omit [CharZero C] in
theorem StarNewtonEx.eq {d : Derivation C F F} {r : ℕ} {s W Y : Fin 3 → PowerSeries F}
    (h : StarNewtonEx d 0 r s W Y) (i : Fin 3) :
    psD d (psD d (W i)) = starF s W i + z ^ r * Y i := by
  obtain ⟨h0, h1, h2⟩ := h
  revert i
  refine fin3_forall ?_ ?_ ?_
  · rw [h0, pow_zero, one_mul]; rfl
  · rw [h1, pow_zero, one_mul]; rfl
  · rw [h2, pow_zero, one_mul]; rfl

omit [CharZero C] in
theorem StarNewtonEx.coeff_lt {d : Derivation C F F} {r N : ℕ} {s W Y : Fin 3 → PowerSeries F}
    (h : StarNewtonEx d 0 r s W Y) (hN : N < r) (i : Fin 3) :
    d (d (PowerSeries.coeff N (W i))) = PowerSeries.coeff N (starF s W i) := by
  have e := congrArg (PowerSeries.coeff N) (h.eq i)
  rw [coeff_psD, coeff_psD, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
    add_zero] at e
  exact e

omit [CharZero C] in
theorem StarNewtonEx.coeff_eq {d : Derivation C F F} {r : ℕ} {s W Y : Fin 3 → PowerSeries F}
    (h : StarNewtonEx d 0 r s W Y) (i : Fin 3) :
    d (d (PowerSeries.coeff r (W i))) = PowerSeries.coeff r (starF s W i) + ev (Y i) := by
  have e := congrArg (PowerSeries.coeff r) (h.eq i)
  rw [coeff_psD, coeff_psD, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
  exact e

/-- **linearisation at order `N`**: modulo lower coefficients the order-`N` coefficients of the
reciprocals and of the forces are `O`-combinations of those of the positions. -/
theorem crit_lin_step {O R : Subalgebra C F} {Wm : Submodule O F} (hOR : O ≤ R)
    (hRW : ∀ x ∈ R, x ∈ Wm) {N : ℕ} (hN : 0 < N) {X M τ : Fin 3 → PowerSeries F}
    (hs0 : τ 0 ^ 2 * ((X 0 - X 1) * (M 0 - M 1)) = 1)
    (hs1 : τ 1 ^ 2 * ((X 0 - X 2) * (M 0 - M 2)) = 1)
    (hs2 : τ 2 ^ 2 * ((X 1 - X 2) * (M 1 - M 2)) = 1)
    (hX0 : ∀ i, ev (X i) ∈ O) (hM0 : ∀ i, ev (M i) ∈ O) (hτ0 : ∀ i, ev (τ i) ∈ O)
    (hlow : ∀ n < N, ∀ i, PowerSeries.coeff n (X i) ∈ R ∧ PowerSeries.coeff n (M i) ∈ R ∧
      PowerSeries.coeff n (τ i) ∈ R)
    (hXN : ∀ i, PowerSeries.coeff N (X i) ∈ Wm) (hMN : ∀ i, PowerSeries.coeff N (M i) ∈ Wm) :
    (∀ i, PowerSeries.coeff N (τ i) ∈ Wm) ∧ (∀ i, PowerSeries.coeff N (starF τ X i) ∈ Wm) ∧
      (∀ i, PowerSeries.coeff N (starF τ M i) ∈ Wm) := by
  have hX : ∀ i, X i ∈ linRing O R Wm hOR hRW N := fun i =>
    ⟨hX0 i, fun n hn => (hlow n hn i).1, hXN i⟩
  have hM : ∀ i, M i ∈ linRing O R Wm hOR hRW N := fun i =>
    ⟨hM0 i, fun n hn => (hlow n hn i).2.1, hMN i⟩
  have hτ : ∀ i, τ i ∈ linRing O R Wm hOR hRW N := by
    refine fin3_forall ?_ ?_ ?_
    · exact linRing_sqrt hN hs0 (mul_mem (sub_mem (hX 0) (hX 1)) (sub_mem (hM 0) (hM 1)))
        (hτ0 0) fun n hn => (hlow n hn 0).2.2
    · exact linRing_sqrt hN hs1 (mul_mem (sub_mem (hX 0) (hX 2)) (sub_mem (hM 0) (hM 2)))
        (hτ0 1) fun n hn => (hlow n hn 1).2.2
    · exact linRing_sqrt hN hs2 (mul_mem (sub_mem (hX 1) (hX 2)) (sub_mem (hM 1) (hM 2)))
        (hτ0 2) fun n hn => (hlow n hn 2).2.2
  have hF : ∀ W : Fin 3 → PowerSeries F, (∀ i, W i ∈ linRing O R Wm hOR hRW N) →
      ∀ i, starF τ W i ∈ linRing O R Wm hOR hRW N := by
    intro W hW
    refine fin3_forall ?_ ?_ ?_
    · exact add_mem (mul_mem (pow_mem (hτ 0) 3) (sub_mem (hW 1) (hW 0)))
        (mul_mem (pow_mem (hτ 1) 3) (sub_mem (hW 2) (hW 0)))
    · exact add_mem (mul_mem (pow_mem (hτ 0) 3) (sub_mem (hW 0) (hW 1)))
        (mul_mem (pow_mem (hτ 2) 3) (sub_mem (hW 2) (hW 1)))
    · exact add_mem (mul_mem (pow_mem (hτ 1) 3) (sub_mem (hW 0) (hW 2)))
        (mul_mem (pow_mem (hτ 2) 3) (sub_mem (hW 1) (hW 2)))
  exact ⟨fun i => (hτ i).2.2, fun i => (hF X hX i).2.2, fun i => (hF M hM i).2.2⟩

/-- the moderate elements as an `O`-submodule. -/
def modSub (O : Subalgebra C F) (d : Derivation C F F) (hO : ∀ x ∈ O, d x ∈ O) :
    Submodule O F where
  carrier := {x | IsModerate O d x}
  add_mem' := fun ha hb => IsModerate.add ha hb
  zero_mem' := IsModerate.of_mem hO O.zero_mem
  smul_mem' := fun o x hx => by
    show IsModerate O d (o • x)
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact IsModerate.mul (IsModerate.of_mem hO o.2) hx

/-- **all coefficients below the exterior order are moderate.** -/
theorem crit_moderate {d : Derivation C F F} (O : Subalgebra C F) (hO : ∀ x ∈ O, d x ∈ O)
    {t : ℕ} {X M τ Y Y' : Fin 3 → PowerSeries F}
    (hNX : StarNewtonEx d 0 (3 * t) τ X Y) (hNM : StarNewtonEx d 0 t τ M Y')
    (hs0 : τ 0 ^ 2 * ((X 0 - X 1) * (M 0 - M 1)) = 1)
    (hs1 : τ 1 ^ 2 * ((X 0 - X 2) * (M 0 - M 2)) = 1)
    (hs2 : τ 2 ^ 2 * ((X 1 - X 2) * (M 1 - M 2)) = 1)
    (hX0 : ∀ i, ev (X i) ∈ O) (hM0 : ∀ i, ev (M i) ∈ O) (hτ0 : ∀ i, ev (τ i) ∈ O) :
    ∀ N, N ≤ t → ∀ n < N, ∀ i, PowerSeries.coeff n (X i) ∈ modRing O d hO ∧
      PowerSeries.coeff n (M i) ∈ modRing O d hO ∧ PowerSeries.coeff n (τ i) ∈ modRing O d hO := by
  have hOR : O ≤ modRing O d hO := fun x hx => IsModerate.of_mem hO hx
  intro N
  induction N with
  | zero => intro _ n hn; omega
  | succ N ih =>
    intro hNt n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact ih (by omega) n hlt
    have low := ih (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · intro i
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact ⟨hOR (hX0 i), hOR (hM0 i), hOR (hτ0 i)⟩
    obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Fin 3 → F, g = ![fun i => PowerSeries.coeff n (X i),
        fun i => d (PowerSeries.coeff n (X i)), fun i => PowerSeries.coeff n (M i),
        fun i => d (PowerSeries.coeff n (M i))] := ⟨_, rfl⟩
    have g0 : ∀ i, g 0 i = PowerSeries.coeff n (X i) := fun i => by rw [hg]; rfl
    have g1 : ∀ i, g 1 i = d (PowerSeries.coeff n (X i)) := fun i => by rw [hg]; rfl
    have g2 : ∀ i, g 2 i = PowerSeries.coeff n (M i) := fun i => by rw [hg]; rfl
    have g3 : ∀ i, g 3 i = d (PowerSeries.coeff n (M i)) := fun i => by rw [hg]; rfl
    obtain ⟨v, hv⟩ : ∃ v : Fin (4 * 3) → F,
        v = fun k => g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := ⟨_, rfl⟩
    have hvk : ∀ a i, v (finProdFinEquiv (a, i)) = g a i := fun a i => by
      rw [hv]; simp only [Equiv.symm_apply_apply]
    have hmem : ∀ a i, g a i ∈ Submodule.span O (Set.range v) := fun a i =>
      Submodule.subset_span ⟨finProdFinEquiv (a, i), hvk a i⟩
    have hRW : ∀ x ∈ modRing O d hO, x ∈ Submodule.span O (Set.range v) ⊔ modSub O d hO :=
      fun x hx => Submodule.mem_sup_right hx
    obtain ⟨-, hFX, hFM⟩ := crit_lin_step hOR hRW hpos hs0 hs1 hs2 hX0 hM0 hτ0 low
      (fun i => Submodule.mem_sup_left (by rw [← g0]; exact hmem 0 i))
      (fun i => Submodule.mem_sup_left (by rw [← g2]; exact hmem 2 i))
    have hga : ∀ a i, ∃ x ∈ Submodule.span O (Set.range v), ∃ s : F, IsModerate O d s ∧
        d (g a i) = x + s := by
      intro a i
      fin_cases a
      · exact ⟨g 1 i, hmem 1 i, 0, IsModerate.of_mem hO O.zero_mem, by
          show d (g 0 i) = _
          rw [g0, g1, add_zero]⟩
      · obtain ⟨x, hx, s, hs, e⟩ := Submodule.mem_sup.mp (hFX i)
        exact ⟨x, hx, s, hs, by
          show d (g 1 i) = _
          rw [g1, hNX.coeff_lt (by omega), e]⟩
      · exact ⟨g 3 i, hmem 3 i, 0, IsModerate.of_mem hO O.zero_mem, by
          show d (g 2 i) = _
          rw [g2, g3, add_zero]⟩
      · obtain ⟨x, hx, s, hs, e⟩ := Submodule.mem_sup.mp (hFM i)
        exact ⟨x, hx, s, hs, by
          show d (g 3 i) = _
          rw [g3, hNM.coeff_lt (by omega), e]⟩
    have hlin : ∀ k, ∃ x ∈ Submodule.span O (Set.range v), ∃ s : F, IsModerate O d s ∧
        d (v k) = x + s := by
      intro k
      obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [hvk]; exact hga a i
    have hmod := IsModerate.of_linear hO v hlin
    have hgm : ∀ a i, IsModerate O d (g a i) := fun a i => by
      rw [← hvk]; exact hmod _
    have hle : Submodule.span O (Set.range v) ⊔ modSub O d hO ≤ modSub O d hO := by
      refine sup_le (Submodule.span_le.mpr ?_) le_rfl
      rintro _ ⟨k, rfl⟩
      exact hmod k
    obtain ⟨hτN, -, -⟩ := crit_lin_step hOR hRW hpos hs0 hs1 hs2 hX0 hM0 hτ0 low
      (fun i => Submodule.mem_sup_left (by rw [← g0]; exact hmem 0 i))
      (fun i => Submodule.mem_sup_left (by rw [← g2]; exact hmem 2 i))
    intro i
    exact ⟨by rw [← g0]; exact hgm 0 i, by rw [← g2]; exact hgm 2 i, hle (hτN i)⟩

/-- **TeX Section 4.12, `δ = 0`, Section `sec:d2-tangent-finite-triangle` (the pole of the exterior reciprocal).**
`O` a Noetherian differential ring containing the leading coefficients of the divided triangle;
`π ∈ O` a non-unit with `γ π' = 1`; `y` with `π γ y' = -y/2` (an exterior reciprocal); the
exterior force at order `t` has at most the pole `π⁻¹ y`; and `y` is, up to `O`, the order-`t`
coefficient of the interior reciprocal sum.  Contradiction. -/
theorem crit_pole_false {d : Derivation C F F} (O : Subalgebra C F) [IsNoetherianRing O]
    (hO : ∀ x ∈ O, d x ∈ O) {t : ℕ} (ht : 0 < t) {X M τ Y Y' : Fin 3 → PowerSeries F}
    (hNX : StarNewtonEx d 0 (3 * t) τ X Y) (hNM : StarNewtonEx d 0 t τ M Y')
    (hs0 : τ 0 ^ 2 * ((X 0 - X 1) * (M 0 - M 1)) = 1)
    (hs1 : τ 1 ^ 2 * ((X 0 - X 2) * (M 0 - M 2)) = 1)
    (hs2 : τ 2 ^ 2 * ((X 1 - X 2) * (M 1 - M 2)) = 1)
    (hX0 : ∀ i, ev (X i) ∈ O) (hM0 : ∀ i, ev (M i) ∈ O) (hτ0 : ∀ i, ev (τ i) ∈ O)
    {π γ y : F} (hπ : π ∈ O) (hπu : π⁻¹ ∉ O) (hγ : γ ∈ O) (hγπ : γ * d π = 1)
    (hy0 : y ≠ 0) (hdy : 2 * (π * γ * d y) = -y)
    (hY' : ∀ i, ∃ a ∈ O, ∃ o ∈ O, π * ev (Y' i) = a * y + π * o)
    (hy : ∃ o ∈ O, y = o - PowerSeries.coeff t (τ 0 + τ 1 + τ 2)) : False := by
  classical
  have hOR : O ≤ modRing O d hO := fun x hx => IsModerate.of_mem hO hx
  have low := crit_moderate O hO hNX hNM hs0 hs1 hs2 hX0 hM0 hτ0 t le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = fun i => PowerSeries.coeff t (X i) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → F, m = fun i => PowerSeries.coeff t (M i) := ⟨_, rfl⟩
  have hxi : ∀ i, PowerSeries.coeff t (X i) = x i := fun i => by rw [hx]
  have hmi : ∀ i, PowerSeries.coeff t (M i) = m i := fun i => by rw [hm]
  obtain ⟨S6, hS6⟩ : ∃ S : Set F, S = Set.range x ∪ Set.range m := ⟨_, rfl⟩
  have hxS : ∀ i, x i ∈ Submodule.span O S6 := fun i =>
    Submodule.subset_span (by rw [hS6]; exact Or.inl ⟨i, rfl⟩)
  have hmS : ∀ i, m i ∈ Submodule.span O S6 := fun i =>
    Submodule.subset_span (by rw [hS6]; exact Or.inr ⟨i, rfl⟩)
  have hRW : ∀ r ∈ modRing O d hO, r ∈ Submodule.span O S6 ⊔ modSub O d hO :=
    fun r hr => Submodule.mem_sup_right hr
  obtain ⟨hτt, hFX, hFM⟩ := crit_lin_step hOR hRW ht hs0 hs1 hs2 hX0 hM0 hτ0 low
    (fun i => Submodule.mem_sup_left (by rw [hxi]; exact hxS i))
    (fun i => Submodule.mem_sup_left (by rw [hmi]; exact hmS i))
  choose aτ haτ rτ hrτ eτ using fun i => Submodule.mem_sup.mp (hτt i)
  choose aX haX rX hrX eX using fun i => Submodule.mem_sup.mp (hFX i)
  choose aM haM rM hrM eM using fun i => Submodule.mem_sup.mp (hFM i)
  obtain ⟨W0, hW0fg, hW0d, h1W0, hW0r⟩ := exists_common_module hO
    (univ.image rτ ∪ univ.image rX ∪ univ.image rM) (by
      intro r hr
      simp only [mem_union, mem_image, mem_univ, true_and] at hr
      rcases hr with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact hrτ i
      · exact hrX i
      · exact hrM i)
  have hOW0 : ∀ o ∈ O, o ∈ W0 := fun o ho => by
    have := critMod_mul_mem W0 ho h1W0
    rwa [mul_one] at this
  have hrτ0 : ∀ i, rτ i ∈ W0 := fun i => hW0r _ (mem_union_left _ (mem_union_left _
    (mem_image_of_mem _ (mem_univ i))))
  have hrX0 : ∀ i, rX i ∈ W0 := fun i => hW0r _ (mem_union_left _ (mem_union_right _
    (mem_image_of_mem _ (mem_univ i))))
  have hrM0 : ∀ i, rM i ∈ W0 := fun i => hW0r _ (mem_union_right _
    (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨Sa, hSa⟩ : ∃ S : Set F, S = S6 ∪ Set.range (fun i => d (x i)) := ⟨_, rfl⟩
  obtain ⟨Sd, hSd⟩ : ∃ S : Set F, S = Set.range (fun i => d (m i)) := ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W1 : Submodule O F, W1 = W0 ⊔ Submodule.span O Sa := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule O F, W = W1 ⊔ Submodule.span O Sd := ⟨_, rfl⟩
  have h01 : W0 ≤ W1 := by rw [hW1]; exact le_sup_left
  have h1W : W1 ≤ W := by rw [hW]; exact le_sup_left
  have h6 : Submodule.span O S6 ≤ W1 := by
    rw [hW1]
    exact le_trans (Submodule.span_mono (by rw [hSa]; exact Set.subset_union_left)) le_sup_right
  have hdx1 : ∀ i, d (x i) ∈ W1 := fun i => by
    rw [hW1]
    exact Submodule.mem_sup_right (Submodule.subset_span (by rw [hSa]; exact Or.inr ⟨i, rfl⟩))
  have hdmW : ∀ i, d (m i) ∈ W := fun i => by
    rw [hW]
    exact Submodule.mem_sup_right (Submodule.subset_span (by rw [hSd]; exact ⟨i, rfl⟩))
  have ddx : ∀ i, d (d (x i)) = aX i + rX i := fun i => by
    rw [← hxi, hNX.coeff_lt (by omega), eX i]
  have ddm : ∀ i, d (d (m i)) = aM i + rM i + ev (Y' i) := fun i => by
    rw [← hmi, hNM.coeff_eq, eM i]
  have hy1 : y ∈ W1 := by
    obtain ⟨o, ho, e⟩ := hy
    rw [e, map_add, map_add, ← eτ 0, ← eτ 1, ← eτ 2]
    have h : ∀ j, aτ j + rτ j ∈ W1 := fun j => add_mem (h6 (haτ j)) (h01 (hrτ0 j))
    exact sub_mem (h01 (hOW0 o ho)) (add_mem (add_mem (h 0) (h 1)) (h 2))
  obtain ⟨ε, hε⟩ : ∃ ε : Derivation C F F, ∀ w, ε w = π * (γ * d w) :=
    ⟨(π * γ) • d, fun w => by rw [Derivation.smul_apply, smul_eq_mul, mul_assoc]⟩
  have hεO : ∀ o ∈ O, ∃ o' ∈ O, ε o = π * o' := fun o ho =>
    ⟨γ * d o, O.mul_mem hγ (hO o ho), hε o⟩
  have stepA : ∀ w ∈ W0, ∃ a ∈ W0, ∃ b ∈ W, ε w - (0 : C) • w = a + π * b := fun w hw =>
    ⟨0, zero_mem _, γ * d w, critMod_mul_mem W hγ (h1W (h01 (hW0d w hw))), by
      rw [zero_smul, sub_zero, zero_add, hε]⟩
  have hSaW : ∀ g ∈ Sa, g ∈ W := fun g hg => h1W (by
    rw [hW1]; exact Submodule.mem_sup_right (Submodule.subset_span hg))
  have hdSa : ∀ g ∈ Sa, d g ∈ W := by
    intro g hg
    rw [hSa, hS6] at hg
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact h1W (hdx1 i)
    · exact hdmW i
    · show d (d (x i)) ∈ W
      rw [ddx]; exact h1W (add_mem (h6 (haX i)) (h01 (hrX0 i)))
  have stepB : ∀ w ∈ W1, ∃ a ∈ W1, ∃ b ∈ W, ε w - (0 : C) • w = a + π * b := by
    intro w hw
    rw [hW1] at hw
    obtain ⟨a, ha, b, hb, e⟩ := eigStep_of_gens hεO (h01.trans h1W) 0 stepA Sa hSaW
      (fun g hg => ⟨0, zero_mem _, γ * d g, critMod_mul_mem W hγ (hdSa g hg), by
        rw [zero_smul, sub_zero, zero_add, hε]⟩) w hw
    exact ⟨a, h01 ha, b, hb, e⟩
  have stepB0 : ∀ w ∈ W1, ∃ a ∈ W0, ∃ b ∈ W, ε w - (0 : C) • w = a + π * b := by
    intro w hw
    rw [hW1] at hw
    exact eigStep_of_gens hεO (h01.trans h1W) 0 stepA Sa hSaW
      (fun g hg => ⟨0, zero_mem _, γ * d g, critMod_mul_mem W hγ (hdSa g hg), by
        rw [zero_smul, sub_zero, zero_add, hε]⟩) w hw
  have stepC : ∀ w ∈ W, ∃ a ∈ W1, ∃ b ∈ W, ε w - (0 : C) • w = a + π * b := by
    intro w hw
    rw [hW] at hw
    refine eigStep_of_gens hεO h1W 0 stepB Sd (fun g hg => by
      rw [hW]; exact Submodule.mem_sup_right (Submodule.subset_span hg)) ?_ w hw
    intro g hg
    rw [hSd] at hg
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨a, ha, o, ho, e⟩ := hY' i
    refine ⟨γ * (a * y), critMod_mul_mem W1 hγ (critMod_mul_mem W1 ha hy1),
      γ * (aM i + rM i + o), critMod_mul_mem W hγ (h1W (add_mem (add_mem (h6 (haM i))
        (h01 (hrM0 i))) (h01 (hOW0 o ho)))), ?_⟩
    show ε (d (m i)) - (0 : C) • d (m i) = _
    rw [zero_smul, sub_zero, hε, ddm]
    linear_combination γ * e
  have hεW : ∀ w ∈ W, ε w ∈ W := by
    intro w hw
    obtain ⟨a, ha, b, hb, e⟩ := stepC w hw
    rw [zero_smul, sub_zero] at e
    rw [e]; exact add_mem (h1W ha) (critMod_mul_mem W hπ hb)
  have hWfg : W.FG := by
    rw [hW, hW1]
    refine (hW0fg.sup (Submodule.fg_span ?_)).sup (Submodule.fg_span ?_)
    · rw [hSa, hS6]
      exact ((Set.finite_range x).union (Set.finite_range m)).union (Set.finite_range _)
    · rw [hSd]; exact Set.finite_range _
  have hch : EigChain O ε π W (insert 0 (insert 0 (insert 0 ∅))) W :=
    EigChain.step 0 (EigChain.step 0 (EigChain.step 0 EigChain.bot (fun w hw => by
      obtain ⟨a, _, b, hb, e⟩ := stepA w hw
      exact ⟨0, zero_mem _, γ * d w, critMod_mul_mem W hγ (h1W (h01 (hW0d w hw))), by
        rw [zero_smul, sub_zero, zero_add, hε]⟩)) stepB0) stepC
  have hπ0 : π ≠ 0 := by
    rintro rfl
    apply hπu; rw [inv_zero]; exact O.zero_mem
  have hεπ : ε π = π := by rw [hε, hγπ, mul_one]
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have hεy : ε y = algebraMap C F (-(2⁻¹ : C)) * y := by
    rw [hε, map_neg, map_inv₀, map_ofNat]
    field_simp
    linear_combination hdy
  have hεinv : ε π⁻¹ = -π⁻¹ := by
    have e := congrArg ε (mul_inv_cancel₀ hπ0)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hεπ, smul_eq_mul, smul_eq_mul] at e
    apply mul_left_cancel₀ hπ0
    linear_combination e
  have hμ : ∀ k : ℕ, ε (π⁻¹ ^ k * y) = (-(2⁻¹ : C) - (k : C)) • (π⁻¹ ^ k * y) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_mul, hεy, Algebra.smul_def, Nat.cast_zero, sub_zero]
    | succ k ih =>
      have e : π⁻¹ ^ (k + 1) * y = π⁻¹ * (π⁻¹ ^ k * y) := by ring
      rw [e, Derivation.leibniz, ih, hεinv]
      rw [smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
      simp only [map_sub, map_neg, Nat.cast_succ, map_add, map_one]
      ring
  refine EigChain.no_pole hπ hπu ⟨1, O.one_mem, by rw [hεπ, mul_one]⟩ hWfg hεW hch hy0
    (h1W hy1) _ hμ (fun k hk => ?_)
  simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, or_self] at hk
  have h2C : (2 : C) ≠ 0 := by norm_num
  have h1 : ((2 * k + 1 : ℕ) : C) = 0 := by
    push_cast
    field_simp at hk
    linear_combination -hk
  exact absurd (Nat.cast_eq_zero.mp h1) (by omega)

end CritPole

end DimTwoTangent
end Saari.EqualMass
