import Saari.EqualMassDimTwo.TangentCombined

/-!
# Equal-Mass (`no_dim_two`, D2.6): series-level layer of the tangential flow box (`0 sorry`)

`saari_equal_mass.tex` Section 4.2 (coefficient continuation).  In a flow box the physical-time field
is `X = z^{-m} ∂_ξ`, acting coefficientwise on Laurent series in `z` over the differential field
`(F, d)`.

* `psD d`, `serD d`: the coefficientwise derivations of `F⟦X⟧` and `F⸨X⸩` (`D z = 0`);
* `TangentFlowBox.emb_X_eq`: `emb (X f) = z^{-m} · serD (emb f)`;
* `constantCoeff_psD`: evaluation at the divisor `z = 0` commutes with `D`
  (leading coefficients of regular series satisfy the reduced equations);
* `TangentInertialModel`: inertial circular Newton system over `F⸨X⸩` with regular positions (finite
  shape), and the leading-coefficient facts `hzero`, `hP`, `hM` assumed by
  `no_complementary_pole` (`TangentInertialModel.pole_iff`, `two_le_card_image_P/M`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section Deriv

variable {C F : Type*} [Field C] [Field F] [Algebra C F]

/-- Coefficientwise derivation of power series (`∂_ξ` in the flow box, `D z = 0`). -/
noncomputable def psD (d : Derivation C F F) : Derivation C (PowerSeries F) (PowerSeries F) :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => d (PowerSeries.coeff n f)
      map_add' := by intro f g; ext n; simp
      map_smul' := by intro c f; ext n; simp }
    (by
      intro f g
      rw [smul_eq_mul, smul_eq_mul, mul_comm g]
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        map_sum, Derivation.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _)

@[simp] theorem coeff_psD (d : Derivation C F F) (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff n (psD d f) = d (PowerSeries.coeff n f) := by
  simp [psD]

/-- Evaluation on the divisor commutes with the flow-box derivative. -/
@[simp] theorem constantCoeff_psD (d : Derivation C F F) (f : PowerSeries F) :
    PowerSeries.constantCoeff (psD d f) = d (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psD,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem psD_X (d : Derivation C F F) : psD d (PowerSeries.X : PowerSeries F) = 0 := by
  ext n
  rw [coeff_psD, PowerSeries.coeff_X]
  split_ifs <;> simp

@[simp] theorem psD_X_pow (d : Derivation C F F) (k : ℕ) :
    psD d ((PowerSeries.X : PowerSeries F) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, psD_X, smul_zero, smul_zero]

@[simp] theorem psD_X_pow_mul (d : Derivation C F F) (k : ℕ) (f : PowerSeries F) :
    psD d (PowerSeries.X ^ k * f) = PowerSeries.X ^ k * psD d f := by
  rw [Derivation.leibniz, psD_X_pow, smul_zero, add_zero, smul_eq_mul]

@[simp] theorem psD_C (d : Derivation C F F) (a : F) :
    psD d (PowerSeries.C a) = PowerSeries.C (d a) := by
  ext n
  rw [coeff_psD, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

/-- Coefficientwise derivation of Laurent series. -/
noncomputable def serD (d : Derivation C F F) : Derivation C (LaurentSeries F) (LaurentSeries F) where
  toFun := fun f => f.map d
  map_add' := fun f g => by ext n; simp
  map_smul' := fun c f => by
    dsimp only [RingHom.id_apply]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul]
    refine Eq.trans (congrArg d ?_) (d.map_smul c (f.coeff n))
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero, Algebra.smul_def]
  map_one_eq_zero' := by
    ext n
    change d ((1 : LaurentSeries F).coeff n) = 0
    by_cases h : n = 0
    · subst h
      have : (1 : LaurentSeries F).coeff 0 = 1 := by simp
      rw [this]; exact d.map_one_eq_zero
    · have : (1 : LaurentSeries F).coeff n = 0 := HahnSeries.coeff_single_of_ne h
      rw [this]; simp
  leibniz' := fun f g => by
    have hs1 : (g.map d).support ⊆ g.support := by
      intro a ha
      rw [HahnSeries.mem_support] at ha ⊢
      intro h0; apply ha; rw [HahnSeries.map_coeff, h0]; simp
    have hs2 : (f.map d).support ⊆ f.support := by
      intro a ha
      rw [HahnSeries.mem_support] at ha ⊢
      intro h0; apply ha; rw [HahnSeries.map_coeff, h0]; simp
    change (f * g).map d = f * g.map d + g * f.map d
    rw [mul_comm g]
    ext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
      HahnSeries.coeff_mul_right' g.isPWO_support hs1,
      HahnSeries.coeff_mul_left' f.isPWO_support hs2]
    simp only [map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, HahnSeries.map_coeff]
    congr 1
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _

@[simp] theorem coeff_serD (d : Derivation C F F) (f : LaurentSeries F) (n : ℤ) :
    (serD d f).coeff n = d (f.coeff n) := rfl

@[simp] theorem serD_single (d : Derivation C F F) (k : ℤ) (a : F) :
    serD d (HahnSeries.single k a) = HahnSeries.single k (d a) := by
  ext n
  rw [coeff_serD]
  by_cases h : n = k
  · subst h; simp
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, map_zero]

/-- `D z^k = 0`: the flow-box derivative preserves powers of `z`. -/
theorem serD_single_mul (d : Derivation C F F) (k : ℤ) (f : LaurentSeries F) :
    serD d (HahnSeries.single k (1 : F) * f) = HahnSeries.single k (1 : F) * serD d f := by
  rw [Derivation.leibniz, serD_single, Derivation.map_one_eq_zero, HahnSeries.single_eq_zero,
    smul_zero, add_zero, smul_eq_mul]

theorem serD_ofPowerSeries (d : Derivation C F F) (g : PowerSeries F) :
    serD d (HahnSeries.ofPowerSeries ℤ F g) = HahnSeries.ofPowerSeries ℤ F (psD d g) := by
  ext n
  rw [coeff_serD]
  have h1 := PowerSeries.coeff_coe (f := g) n
  have h2 := PowerSeries.coeff_coe (f := psD d g) n
  change (HahnSeries.ofPowerSeries ℤ F g).coeff n = _ at h1
  change (HahnSeries.ofPowerSeries ℤ F (psD d g)).coeff n = _ at h2
  rw [h1, h2]
  split_ifs <;> simp

/-- **`X = z^{-m} ∂_ξ`** as an identity of Laurent series (Section 4.2). -/
theorem TangentFlowBox.emb_X_eq {L : Type*} [Field L] [Algebra C L] {X : Derivation C L L}
    (FB : TangentFlowBox C F X) (f : L) :
    FB.emb (X f) = HahnSeries.single (-FB.m) (1 : F) * serD FB.d (FB.emb f) := by
  ext n
  rw [FB.emb_X, HahnSeries.coeff_single_mul, one_mul, coeff_serD, sub_neg_eq_add]

/-- The coefficient of `z^0` is multiplicative on regular series. -/
theorem coeff_zero_ofPowerSeries (g : PowerSeries F) :
    (HahnSeries.ofPowerSeries ℤ F g).coeff 0 = PowerSeries.constantCoeff g := by
  have h := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) g 0
  simpa using h

end Deriv

/-! ## Inertial circular Newton system in the flow box -/

section Inertial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **Inertial tangential model** (Sections 4.2-4.3): the inertial circular components `p, q` of the
four bodies as regular Laurent series in the divisor coordinate, the reciprocal distances `rr`, and
Newton's equations for `X = z^{-m} D` (`D = serD d`), i.e. `D² p = z^{2m} · force`. This is the
flow-box analogue of `FiniteInertialLaurentModel`. -/
structure TangentInertialModel (P : FlowCoeff C F) (m : ℤ) where
  p : Fin 4 → LaurentSeries F
  q : Fin 4 → LaurentSeries F
  rr : Fin 6 → LaurentSeries F
  U : C
  hp_reg : ∀ i, 0 ≤ (p i).orderTop
  hq_reg : ∀ i, 0 ≤ (q i).orderTop
  hp_sum : ∑ i, p i = 0
  hq_sum : ∑ i, q i = 0
  hinertia : ∑ i, p i * q i = 1
  hZr : ∀ e : Fin 6, rr e ^ 2 * ((p (sqDistPair e).2 - p (sqDistPair e).1) *
    (q (sqDistPair e).2 - q (sqDistPair e).1)) = 1
  hU : ∑ e, rr e = HahnSeries.C (algebraMap C F U)
  hNp : ∀ i, serD P.d (serD P.d (p i)) = HahnSeries.single (2 * m) (1 : F) *
    ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (p j - p i)
  hNq : ∀ i, serD P.d (serD P.d (q i)) = HahnSeries.single (2 * m) (1 : F) *
    ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (q j - q i)

omit [CharZero C] in
theorem coeff_zero_mul_of_reg {f g : LaurentSeries F} (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  obtain ⟨a, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries f).mp hf
  obtain ⟨b, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries g).mp hg
  rw [← map_mul, coeff_zero_ofPowerSeries, coeff_zero_ofPowerSeries, coeff_zero_ofPowerSeries,
    map_mul]

omit [CharZero C] in
theorem orderTop_mul_nonneg {f g : LaurentSeries F} (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    0 ≤ (f * g).orderTop := by
  obtain ⟨a, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries f).mp hf
  obtain ⟨b, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries g).mp hg
  rw [← map_mul]
  exact (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩

omit [CharZero C] in
theorem orderTop_sub_nonneg {f g : LaurentSeries F} (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    0 ≤ (f - g).orderTop := by
  obtain ⟨a, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries f).mp hf
  obtain ⟨b, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries g).mp hg
  rw [← map_sub]
  exact (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩

omit [CharZero C] in
/-- A series with regular square is regular. -/
theorem orderTop_nonneg_of_sq {f : LaurentSeries F} (h : 0 ≤ (f ^ 2).orderTop) :
    0 ≤ f.orderTop := by
  by_cases hf : f = 0
  · rw [hf, HahnSeries.orderTop_zero]; exact le_top
  · have h2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero h2, pow_two, HahnSeries.order_mul hf hf] at h
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
    have h' : (0 : ℤ) ≤ f.order + f.order := by exact_mod_cast h
    exact_mod_cast (by omega : (0 : ℤ) ≤ f.order)

omit [CharZero C] in
theorem four_ne_zero' (C : Type*) {F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F] :
    (4 : F) ≠ 0 := by
  rw [← map_ofNat (algebraMap C F) 4]; exact (_root_.map_ne_zero _).mpr (by norm_num)

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- limiting circular coordinates on the divisor. -/
def Pc (i : Fin 4) : F := (T.p i).coeff 0
/-- limiting circular coordinates on the divisor. -/
def Mc (i : Fin 4) : F := (T.q i).coeff 0

/-- squared distance of edge `e`. -/
noncomputable def Zs (e : Fin 6) : LaurentSeries F :=
  (T.p (sqDistPair e).2 - T.p (sqDistPair e).1) * (T.q (sqDistPair e).2 - T.q (sqDistPair e).1)

omit [CharZero C] in
theorem Zs_reg (e : Fin 6) : 0 ≤ (T.Zs e).orderTop :=
  orderTop_mul_nonneg (orderTop_sub_nonneg (T.hp_reg _) (T.hp_reg _))
    (orderTop_sub_nonneg (T.hq_reg _) (T.hq_reg _))

omit [CharZero C] in
theorem coeff_Zs (e : Fin 6) : (T.Zs e).coeff 0 =
    (T.Pc (sqDistPair e).2 - T.Pc (sqDistPair e).1) * (T.Mc (sqDistPair e).2 - T.Mc (sqDistPair e).1) := by
  unfold Zs
  rw [coeff_zero_mul_of_reg (orderTop_sub_nonneg (T.hp_reg _) (T.hp_reg _))
    (orderTop_sub_nonneg (T.hq_reg _) (T.hq_reg _))]
  simp [Pc, Mc]

omit [CharZero C] in
/-- **Leading orders of the embedded distances**: the reciprocal distance of an edge has a pole on
the divisor iff the limiting squared distance vanishes. -/
theorem pole_iff_coeff (e : Fin 6) : (T.rr e).orderTop < 0 ↔ (T.Zs e).coeff 0 = 0 := by
  have hZr : T.rr e ^ 2 * T.Zs e = 1 := T.hZr e
  constructor
  · intro hpole
    by_contra hne
    obtain ⟨g, hg⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (T.Zs_reg e)
    have hc : PowerSeries.constantCoeff g ≠ 0 := by
      rw [hg, coeff_zero_ofPowerSeries] at hne; exact hne
    have hinv : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
    have hsq : T.rr e ^ 2 = HahnSeries.ofPowerSeries ℤ F g⁻¹ := by
      have h1 : HahnSeries.ofPowerSeries ℤ F g * HahnSeries.ofPowerSeries ℤ F g⁻¹ = 1 := by
        rw [← map_mul, hinv, map_one]
      rw [hg] at hZr
      linear_combination (HahnSeries.ofPowerSeries ℤ F g⁻¹) * hZr - (T.rr e ^ 2) * h1
    have hreg : 0 ≤ (T.rr e).orderTop :=
      orderTop_nonneg_of_sq (by rw [hsq]; exact (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩)
    exact absurd hreg (not_le.mpr hpole)
  · intro h0
    by_contra hreg
    rw [not_lt] at hreg
    have h1 := congrArg (fun s : LaurentSeries F => s.coeff 0) hZr
    change (T.rr e ^ 2 * T.Zs e).coeff 0 = (1 : LaurentSeries F).coeff 0 at h1
    rw [coeff_zero_mul_of_reg (by rw [pow_two]; exact orderTop_mul_nonneg hreg hreg) (T.Zs_reg e),
      h0, mul_zero] at h1
    have : (1 : LaurentSeries F).coeff 0 = 1 := by simp
    rw [this] at h1
    exact zero_ne_one h1

omit [CharZero C] in
/-- **`hzero` of `no_complementary_pole`**: pole of the reciprocal distance iff the limiting
circular coordinates agree in one component. -/
theorem pole_iff [DecidableEq F] (e : Fin 6) :
    (T.rr e).orderTop < 0 ↔ (eqMask T.Pc e || eqMask T.Mc e) = true := by
  rw [T.pole_iff_coeff, T.coeff_Zs, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  unfold eqMask
  rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  exact or_congr eq_comm eq_comm

omit [CharZero C] in
theorem sum_Pc : ∑ i, T.Pc i = 0 := by
  have h := congrArg (fun s : LaurentSeries F => s.coeff 0) T.hp_sum
  simp only [Fin.sum_univ_four, HahnSeries.coeff_add, HahnSeries.coeff_zero] at h
  rw [Fin.sum_univ_four]
  exact h

omit [CharZero C] in
theorem sum_Mc : ∑ i, T.Mc i = 0 := by
  have h := congrArg (fun s : LaurentSeries F => s.coeff 0) T.hq_sum
  simp only [Fin.sum_univ_four, HahnSeries.coeff_add, HahnSeries.coeff_zero] at h
  rw [Fin.sum_univ_four]
  exact h

omit [CharZero C] in
theorem sum_Pc_mul_Mc : ∑ i, T.Pc i * T.Mc i = 1 := by
  have h := congrArg (fun s : LaurentSeries F => s.coeff 0) T.hinertia
  simp only [Fin.sum_univ_four, HahnSeries.coeff_add] at h
  rw [coeff_zero_mul_of_reg (T.hp_reg _) (T.hq_reg _), coeff_zero_mul_of_reg (T.hp_reg _) (T.hq_reg _),
    coeff_zero_mul_of_reg (T.hp_reg _) (T.hq_reg _), coeff_zero_mul_of_reg (T.hp_reg _) (T.hq_reg _)] at h
  have h1 : (1 : LaurentSeries F).coeff 0 = 1 := by simp
  rw [h1] at h
  rw [Fin.sum_univ_four]
  exact h

private theorem two_le_card_of_sum {P M : Fin 4 → F} (h4 : (4 : F) ≠ 0) (hs : ∑ i, P i = 0)
    (hI : ∑ i, P i * M i = 1) [DecidableEq F] : 2 ≤ (univ.image P).card := by
  by_contra hlt
  rw [not_le] at hlt
  have hle : (univ.image P).card ≤ 1 := by omega
  have hconst : ∀ i j, P i = P j := fun i j =>
    Finset.card_le_one.mp hle _ (mem_image_of_mem P (mem_univ i)) _ (mem_image_of_mem P (mem_univ j))
  have h0 : P 0 = 0 := by
    rw [Fin.sum_univ_four, hconst 1 0, hconst 2 0, hconst 3 0] at hs
    have : (4 : F) * P 0 = 0 := by linear_combination hs
    exact (mul_eq_zero.mp this).resolve_left h4
  have hall : ∀ i, P i = 0 := fun i => (hconst i 0).trans h0
  simp [hall] at hI

/-- **`hP` of `no_complementary_pole`** (nonzero inertia column). -/
theorem two_le_card_image_Pc [DecidableEq F] : 2 ≤ (univ.image T.Pc).card :=
  two_le_card_of_sum (four_ne_zero' C) T.sum_Pc T.sum_Pc_mul_Mc

/-- **`hM` of `no_complementary_pole`**. -/
theorem two_le_card_image_Mc [DecidableEq F] : 2 ≤ (univ.image T.Mc).card :=
  two_le_card_of_sum (four_ne_zero' C) T.sum_Mc
    (by rw [← T.sum_Pc_mul_Mc]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)

end TangentInertialModel

end Inertial

end DimTwoTangent
end Saari.EqualMass
