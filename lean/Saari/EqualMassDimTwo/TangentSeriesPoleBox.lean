import Saari.EqualMassDimTwo.TangentInertialBox

/-!
# Equal-Mass (`no_dim_two`, D2.6): flow box with a uniformizer in normal form (`0 sorry`)

For the infinite-shape tangential places (TeX Sections 4.8-4.10) the reoriented frame has poles
along the divisor, and the rotation gauge needs exact divisions by powers of `z`.

* `exists_flowBoxData_fun`: flow-box data whose subalgebra `B` contains finitely many prescribed
  elements of the valuation ring which may depend on the uniformizer of the flow-box data;
* `exists_tangentFlowBox_unif`: the tangential flow box with `emb ϖ = z · J(unit)` for the
  uniformizer `ϖ`, and `emb s ∈ J(K⟦z⟧⟦ξ⟧)` for the prescribed elements `s ∈ S₃ ϖ`;
* `J_dvd_of_le_orderTop`: an element of `J(K⟦z⟧⟦ξ⟧)` of `z`-order `≥ k` is `z^k · J(…)`;
* `orderTop_eq_of_hord`, `mem_of_orderTop_nonneg_of_hord`: the `z`-order of a flow-box embedding is
  the divisorial valuation (independent of the flow box).
-/

open scoped BigOperators Polynomial nonZeroDivisors

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Saari.EqualMass

namespace DimTwoFlowBox

universe u v


set_option maxHeartbeats 1600000 in
open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Flow-box data containing prescribed regular elements depending on the uniformizer.**
Variant of `exists_flowBoxData_with` (same proof; the finite set `S₃ ϖ ⊆ O` may depend on the
uniformizer `ϖ` of the flow-box data). -/
theorem exists_flowBoxData_fun {K : Type v} {L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K L]
    (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) (S₃ : P.O → Finset P.O) :
    ∃ FD : FlowBoxData K (O := P.O) X, ∀ s ∈ S₃ (FD.ϖ : P.O), s ∈ FD.B := by
  classical
  obtain ⟨S, hSfin, hS⟩ := hfg
  let F := IntermediateField.adjoin K P.T
  have hinj : Function.Injective (algebraMap P.O L) := IsFractionRing.injective P.O L
  -- `F ⊆ O`
  have hFO : ∀ c : F, ∃ w : P.O, algebraMap P.O L w = (c : L) := by
    intro c
    by_cases hc : (c : L) = 0
    · exact ⟨0, by rw [map_zero, hc]⟩
    · obtain ⟨w, -, hw⟩ := P.hT_units c c.2 hc
      exact ⟨w, hw⟩
  choose fO hfO using hFO
  let φO : F →+* P.O :=
    { toFun := fO
      map_one' := hinj (by rw [hfO, map_one]; rfl)
      map_mul' := fun a b => hinj (by rw [map_mul, hfO, hfO, hfO]; rfl)
      map_zero' := hinj (by rw [hfO, map_zero]; rfl)
      map_add' := fun a b => hinj (by rw [map_add, hfO, hfO, hfO]; rfl) }
  letI : Algebra F P.O := φO.toAlgebra
  have hφO : ∀ c : F, algebraMap P.O L (algebraMap F P.O c) = (c : L) := hfO
  haveI : IsScalarTower F P.O L := IsScalarTower.of_algebraMap_eq fun c => (hφO c).symm
  haveI : IsScalarTower K F P.O := IsScalarTower.of_algebraMap_eq fun k => hinj (by
    rw [hφO, ← IsScalarTower.algebraMap_apply K P.O L]; rfl)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨g₀, hg₀, hg₀g⟩ := P.hg_mem
  -- `P.g` is transcendental over `F` and `L` is algebraic over `K[g, T]`
  have htr : Transcendental F P.g := by
    have h1 := P.hbasis.1.transcendental_adjoin
      (s := {i : ↥(insert P.g P.T) | (i : L) ≠ P.g}) (i := ⟨P.g, Set.mem_insert _ _⟩) (by simp)
    have himg : (Subtype.val '' {i : ↥(insert P.g P.T) | (i : L) ≠ P.g}) = P.T := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hne, rfl⟩
        exact hy.resolve_left hne
      · intro hx
        exact ⟨⟨x, Set.mem_insert_of_mem _ hx⟩, fun h => P.hg_notMem (h ▸ hx), rfl⟩
    rw [himg] at h1
    intro halgF
    exact h1 ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K P.T)
      (IntermediateField.adjoin K P.T) L).mpr halgF)
  have halg : ∀ y : L, IsAlgebraic (Algebra.adjoin K (insert P.g P.T)) y := by
    intro y
    have h1 : IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : ↥(insert P.g P.T) → L))) y :=
      P.hbasis.isAlgebraic.isAlgebraic y
    refine h1.tower_top_of_subalgebra_le (Algebra.adjoin_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact i.2
  -- the curve `L / F(g)`
  let φ : F[X] →ₐ[F] L := Polynomial.aeval P.g
  letI : Algebra F[X] L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower F F[X] L := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hφ_inj : Function.Injective (algebraMap F[X] L) := transcendental_iff_injective.mp htr
  let K0 := FractionRing F[X]
  let ιK0 : K0 →+* L := IsFractionRing.lift hφ_inj
  letI : Algebra K0 L := ιK0.toAlgebra
  haveI : IsScalarTower F[X] K0 L := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hφ_inj p).symm
  have hφX : algebraMap F[X] L Polynomial.X = P.g := Polynomial.aeval_X _
  have hφC : ∀ c : F, algebraMap F[X] L (Polynomial.C c) = (c : L) := fun c =>
    Polynomial.aeval_C _ c
  haveI : FiniteDimensional K0 L := by
    have halgFX : ∀ y : L, IsAlgebraic F[X] y := by
      intro y
      let φK : F[X] →ₐ[K] L := φ.restrictScalars K
      have hle : Algebra.adjoin K (insert P.g P.T) ≤ φK.range := by
        refine Algebra.adjoin_le ?_
        rintro x (rfl | hx)
        · exact ⟨Polynomial.X, hφX⟩
        · exact ⟨Polynomial.C ⟨x, IntermediateField.subset_adjoin K P.T hx⟩, hφC _⟩
      have h2 : IsAlgebraic φK.range y := (halg y).tower_top_of_subalgebra_le hle
      exact IsAlgebraic.of_ringHom_of_comp_eq (f := φK.rangeRestrict) (g := RingHom.id L)
        (a := y) h2 φK.rangeRestrict_surjective Function.injective_id (by ext <;> rfl)
    have hint : ∀ y : L, IsIntegral K0 y := fun y =>
      isAlgebraic_iff_isIntegral.mp ((IsFractionRing.isAlgebraic_iff F[X] K0 L).mp (halgFX y))
    haveI : Finite S := hSfin.to_subtype
    haveI : FiniteDimensional K0 (IntermediateField.adjoin K0 S) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => hint y
    have hall : ∀ y ∈ IntermediateField.adjoin K S, y ∈ IntermediateField.adjoin K0 S := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
      | algebraMap c =>
        have hc : algebraMap K L c =
            algebraMap K0 L (algebraMap F[X] K0 (Polynomial.C (algebraMap K F c))) := by
          rw [← IsScalarTower.algebraMap_apply F[X] K0 L, hφC]
          rfl
        rw [hc]
        exact IntermediateField.algebraMap_mem _ _
      | add x y _ _ hx hy => exact add_mem hx hy
      | inv x _ hx => exact inv_mem hx
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have htop : IntermediateField.adjoin K0 S = ⊤ :=
      eq_top_iff.mpr fun y _ => hall y (hS ▸ IntermediateField.mem_top)
    haveI : FiniteDimensional K0 ↥(⊤ : IntermediateField K0 L) := htop ▸ inferInstance
    exact LinearEquiv.finiteDimensional
      (IntermediateField.topEquiv (F := K0) (E := L)).toLinearEquiv
  have hgX : algebraMap P.O L g₀ = algebraMap F[X] L Polynomial.X := hg₀g.trans hφX.symm
  -- residue field algebraic over `F`
  have hres : ∀ x : P.O, ∃ p : F[X], p.Monic ∧
      Polynomial.aeval x p ∈ IsLocalRing.maximalIdeal P.O := by
    intro x
    obtain ⟨p, hp, y, hy, hyp⟩ := P.hres_alg x
    refine ⟨p, hp, ?_⟩
    have : Polynomial.aeval x p = y := hinj (by
      rw [hyp]; exact (Polynomial.aeval_algebraMap_apply L x p).symm)
    rw [this]; exact hy
  -- (c) essential finiteness over `F`, then over `K`
  obtain ⟨S₀, -, hEFT_F⟩ := exists_essFinite_over_field (F := F) (L := L) hg₀ hgX
  have hτF : τ ∈ F := IntermediateField.subset_adjoin K P.T (hT ▸ Set.mem_singleton τ)
  let t₀ : P.O := algebraMap F P.O ⟨τ, hτF⟩
  have ht₀ : algebraMap P.O L t₀ = τ := hφO ⟨τ, hτF⟩
  have hιaeval : ∀ p : K[X], algebraMap P.O L (Polynomial.aeval t₀ p) = Polynomial.aeval τ p :=
    fun p => by rw [← Polynomial.aeval_algebraMap_apply, ht₀]
  have hF : ∀ c : F, ∃ d ∈ Algebra.adjoin K ({t₀} : Set P.O),
      d ∉ IsLocalRing.maximalIdeal P.O ∧
      d * algebraMap F P.O c ∈ Algebra.adjoin K ({t₀} : Set P.O) := by
    intro c
    have hc : (c : L) ∈ IntermediateField.adjoin K ({τ} : Set L) := hT ▸ c.2
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp hc
    by_cases hs0 : s = 0
    · have hc0 : c = 0 := Subtype.ext (by rw [hrs, hs0, div_zero]; rfl)
      refine ⟨1, Subalgebra.one_mem _, fun h => (IsLocalRing.maximalIdeal.isMaximal P.O).ne_top
        ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [hc0, map_zero, mul_zero]; exact Subalgebra.zero_mem _
    · rw [Algebra.adjoin_singleton_eq_range_aeval] at hr hs
      obtain ⟨pr, hpr⟩ := hr
      obtain ⟨ps, hps⟩ := hs
      have hsF : s ∈ IntermediateField.adjoin K P.T := by
        rw [hT, ← hps]
        exact IntermediateField.algebra_adjoin_le_adjoin K _
          (Polynomial.aeval_mem_adjoin_singleton K τ)
      obtain ⟨w', hw'u, hw'⟩ := P.hT_units s hsF hs0
      have hd : Polynomial.aeval t₀ ps = w' := hinj (by rw [hιaeval, hw']; exact hps)
      refine ⟨Polynomial.aeval t₀ ps, Polynomial.aeval_mem_adjoin_singleton K t₀,
        fun h => (IsLocalRing.mem_maximalIdeal _).mp h (hd ▸ hw'u), ?_⟩
      have : Polynomial.aeval t₀ ps * algebraMap F P.O c = Polynomial.aeval t₀ pr := hinj (by
        rw [map_mul, hιaeval, hιaeval, hφO, hrs]
        rw [show (Polynomial.aeval τ) ps = s from hps, show (Polynomial.aeval τ) pr = r from hpr,
          mul_div_cancel₀ _ hs0])
      rw [this]; exact Polynomial.aeval_mem_adjoin_singleton K t₀
  have hEFT_K := essFinite_descent (K := K) (F := F) t₀ hF (S₀ : Set P.O) hEFT_F
  rw [← Finset.coe_insert] at hEFT_K
  -- (b) transverse derivation
  obtain ⟨E, hEX⟩ := exists_derivation_X_eq_one (F := F) (L := L)
  let EK : Derivation K L L := E.restrictScalars K
  have hEK : ∀ x : L, EK x = E x := fun x => rfl
  have hEKne : EK ≠ 0 := fun h => by
    have h1 := hEK (algebraMap F[X] L Polynomial.X)
    rw [h, hEX] at h1
    exact zero_ne_one h1
  have hEKF : ∀ c : F, EK (algebraMap P.O L (algebraMap F P.O c)) = 0 := fun c => by
    rw [hφO, hEK]
    exact E.map_algebraMap c
  have hTr : DimTwoDivisor.IsTransverse P.O EK :=
    (P.transverse_or_tangential hEKne).resolve_right (not_isTangential_of_vanish hres hEKF)
  obtain ⟨c', -, Y, -, hYunit⟩ := hTr.forall_irreducible
  -- (a) normalised tangential derivation
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  obtain ⟨G, w, a, m, u, hGw, hGm, hGϖ, hGX⟩ := exists_normalized_tangential hX hϖ
  obtain ⟨yu, hyu⟩ := hYunit ϖ hϖ
  -- (d) stable finitely generated subalgebra
  let S₂ : Finset P.O :=
    {ϖ, w, a, (u : P.O), ((u⁻¹ : P.Oˣ) : P.O), (yu : P.O), ((yu⁻¹ : P.Oˣ) : P.O)} ∪ S₃ ϖ
  obtain ⟨B, hBfg, hS₀B, hS₂B, hGB, hYB⟩ :=
    exists_stable_subalgebra (insert t₀ S₀) hEFT_K G Y S₂
  have hϖB : ϖ ∈ B := hS₂B (by simp [S₂])
  have hwB : w ∈ B := hS₂B (by simp [S₂])
  have haB : a ∈ B := hS₂B (by simp [S₂])
  have huB : (u : P.O) ∈ B := hS₂B (by simp [S₂])
  have huiB : ((u⁻¹ : P.Oˣ) : P.O) ∈ B := hS₂B (by simp [S₂])
  have hyuB : (yu : P.O) ∈ B := hS₂B (by simp [S₂])
  have hyuiB : ((yu⁻¹ : P.Oˣ) : P.O) ∈ B := hS₂B (by simp [S₂])
  let GB : Derivation K B B := restrictSubalgebra G B hGB
  let YB : Derivation K B B := restrictSubalgebra Y B hYB
  -- (e) point
  haveI : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType B).mp hBfg
  let I : Ideal B := Ideal.comap B.val (IsLocalRing.maximalIdeal P.O)
  have hI : I ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal P.O).ne_top
    ((Ideal.eq_top_iff_one _).mpr (show B.val 1 ∈ _ from (Ideal.eq_top_iff_one I).mp h))
  obtain ⟨ρ, hρ⟩ := exists_point_of_finiteType (K := K) I hI
  -- (f) Taylor injectivity
  have htrF : Algebra.trdeg K F ≤ 1 :=
    trdeg_adjoin_le_one (hT ▸ Set.subsingleton_singleton)
  have hrel := exists_residue_relation (K := K) (F := F) htrF hres G hGm hGw
  have hGBw : GB ⟨w, hwB⟩ = 1 := Subtype.ext hGw
  have hinjB : ∀ b : B, b ∉ I → ∃ n : ℕ, ρ (GB^[n] b) ≠ 0 := by
    refine exists_iterate_ne_zero GB ρ hGBw I hρ (fun b hb => hGm _ hb) fun b hb => ?_
    obtain ⟨d, q, hq0, hsum⟩ := hrel (b : P.O) hb
    refine ⟨d, q, hq0, ?_⟩
    change B.val _ ∈ IsLocalRing.maximalIdeal P.O
    simp only [map_sum, map_mul, map_pow, ← Polynomial.aeval_algHom_apply]
    exact hsum
  -- (g) assemble
  have hYBϖ : ρ (YB ⟨ϖ, hϖB⟩) ≠ 0 := by
    have h1 : YB ⟨ϖ, hϖB⟩ * ⟨((yu⁻¹ : P.Oˣ) : P.O), hyuiB⟩ = 1 :=
      Subtype.ext (by
        change Y ϖ * ((yu⁻¹ : P.Oˣ) : P.O) = 1
        rw [← hyu]; exact Units.mul_inv yu)
    have h2 := congrArg ρ h1
    rw [map_mul, map_one] at h2
    exact left_ne_zero_of_mul_eq_one h2
  exact ⟨{
    B := B, G := G, Y := Y, GB := GB, YB := YB
    hGB := fun b => rfl
    hYB := fun b => rfl
    ϖ := ⟨ϖ, hϖB⟩
    hϖ := hϖ
    a := ⟨a, haB⟩
    hGϖ := Subtype.ext hGϖ
    m := m
    u := ⟨u, huB⟩
    uinv := ⟨((u⁻¹ : P.Oˣ) : P.O), huiB⟩
    hu := Subtype.ext (Units.mul_inv u)
    hGX := hGX
    hGm := hGm
    ρ := ρ
    hρm := fun b hb => hρ b hb
    hYϖ := hYBϖ
    hEFT := fun x => by
      obtain ⟨b, hb, h, hh, hhm, hhx⟩ := hEFT_K x
      exact ⟨⟨b, Algebra.adjoin_le hS₀B hb⟩, ⟨h, Algebra.adjoin_le hS₀B hh⟩, hhm, hhx⟩
    hinj := fun b hb => hinjB b hb },
    fun s hs => hS₂B (Finset.mem_union_right _ hs)⟩


section Unif

open DimTwoTangent HahnSeries

variable {K : Type v} {L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]

/-- An element of `J(K⟦z⟧⟦ξ⟧)` of `z`-order at least `k` is `z^k` times such an element. -/
theorem J_dvd_of_le_orderTop (g : PowerSeries (PowerSeries K)) (k : ℕ)
    (h : ((k : ℤ) : WithTop ℤ) ≤ (J K g).orderTop) :
    ∃ g' : PowerSeries (PowerSeries K), g = PowerSeries.C (PowerSeries.X ^ k) * g' := by
  have h0 : ∀ n : ℕ, n < k → PowerSeries.coeff n (sw g) = 0 := by
    intro n hn
    have h1 : (J K g).coeff (n : ℤ) = 0 :=
      coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hn) h)
    rw [J_apply, ofPowerSeries_apply_coeff, PowerSeries.coeff_map] at h1
    exact ofPowerSeries_injective (by rw [h1, map_zero])
  have h1 : ∀ i : ℕ, PowerSeries.X ^ k ∣ PowerSeries.coeff i g := by
    intro i
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have := congrArg (PowerSeries.coeff i) (h0 n hn)
    rwa [coeff_sw, map_zero] at this
  choose c hc using h1
  refine ⟨PowerSeries.mk c, ?_⟩
  ext1 i
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hc i]

variable [IsAlgClosed K]

/-- **Tangential flow box with a uniformizer in normal form.** As `exists_tangentFlowBox_reg`,
with in addition `emb ϖ = z · J(g)` for a unit `g` of `K⟦z⟧⟦ξ⟧` and an irreducible `ϖ`; the
prescribed regular elements `S₃ ϖ` may depend on `ϖ`. -/
theorem exists_tangentFlowBox_unif (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) (S₃ : P.O → Finset P.O) :
    ∃ (ϖ : P.O) (FB : TangentFlowBox K (LaurentSeries K) X), Irreducible ϖ ∧
      FB.toFlowCoeff = laurentFlowCoeff K ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      (∃ g gi : PowerSeries (PowerSeries K), g * gi = 1 ∧
        FB.emb (algebraMap P.O L ϖ) = HahnSeries.single 1 1 * J K g) ∧
      ∀ s ∈ S₃ ϖ, ∃ g : PowerSeries (PowerSeries K), FB.emb (algebraMap P.O L s) = J K g := by
  obtain ⟨FD, hS⟩ := exists_flowBoxData_fun P hfg hT hX S₃
  have hc : ∀ c : K, FD.emb (algebraMap K L c) = HahnSeries.C (HahnSeries.C c) := by
    intro c
    have : algebraMap K P.O c = ((algebraMap K FD.B c : FD.B) : P.O) := rfl
    rw [IsScalarTower.algebraMap_apply K P.O L, this, FlowBoxData.emb_coe,
      FlowBoxData.embB_algebraMap]
  have hXe : ∀ (f : L) (n : ℤ),
      (FD.emb (X f)).coeff n = laurentDeriv K ((FD.emb f).coeff (n + FD.m)) := by
    intro f n
    have h := congrArg (fun x => x.coeff (n + FD.m)) (FD.coefDeriv_emb f)
    simp only [coefDeriv_coeff, HahnSeries.coeff_single_mul_add, one_mul] at h
    exact h.symm
  have hord : ∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
      (FD.emb (algebraMap P.O L f)).orderTop = ((k : ℤ) : WithTop ℤ) := by
    intro f hf
    obtain ⟨k, h, b, hh, hb, hk, heq⟩ := FD.exists_factor f hf
    refine ⟨k, hk, ?_⟩
    have h1 := congrArg (fun x => (FD.emb (algebraMap P.O L x)).orderTop) heq
    simp only [map_mul, map_pow, FlowBoxData.emb_coe, HahnSeries.orderTop_mul,
      FlowBoxData.embB_ϖ_pow_orderTop,
      FD.embB_orderTop_of_notMem _ hh, FD.embB_orderTop_of_notMem _ hb, zero_add, add_zero] at h1
    exact h1
  obtain ⟨U, hU1, hU⟩ := tay_eigen FD.D FD.σ FD.D_Cϖ
  have hUu : IsUnit (PowerSeries.C (FD.w : PowerSeries K) * U) :=
    (FD.w.isUnit.map (PowerSeries.C (R := PowerSeries K))).mul
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hU1]; exact isUnit_one))
  obtain ⟨y, hy⟩ := hUu
  refine ⟨(FD.ϖ : P.O), tangentFlowBoxOfEmb FD.m FD.emb hc hXe, FD.hϖ, rfl, hord,
    ⟨PowerSeries.C (FD.w : PowerSeries K) * U,
      ((y⁻¹ : (PowerSeries (PowerSeries K))ˣ) : PowerSeries (PowerSeries K)), ?_, ?_⟩,
    fun s hs => ⟨_, (FD.emb_coe ⟨s, hS s hs⟩).trans (FD.embB_apply _)⟩⟩
  · rw [← hy, Units.mul_inv]
  · change FD.emb (algebraMap P.O L (FD.ϖ : P.O)) = _
    rw [FlowBoxData.emb_coe, FlowBoxData.embB_apply, hU, FlowBoxData.σ_C, FlowBoxData.T_ϖ,
      map_mul PowerSeries.C, mul_assoc, map_mul, J_C_X]

end Unif

section Orders

open HahnSeries

variable {O L F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] [Field F]

/-- The `z`-order of an embedding which computes the valuation on `O` is the same for all such
embeddings. -/
theorem orderTop_eq_of_hord {F' : Type*} [Field F'] (φ : L →+* LaurentSeries F)
    (ψ : L →+* LaurentSeries F')
    (hφ : ∀ f : O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal O f = k ∧
      (φ (algebraMap O L f)).orderTop = ((k : ℤ) : WithTop ℤ))
    (hψ : ∀ f : O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal O f = k ∧
      (ψ (algebraMap O L f)).orderTop = ((k : ℤ) : WithTop ℤ)) (f : L) :
    (φ f).orderTop = (ψ f).orderTop := by
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero, orderTop_zero, orderTop_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : algebraMap O L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf (by rw [map_zero, zero_div])
  obtain ⟨ka, hka, hka'⟩ := hφ a ha0
  obtain ⟨kb, hkb, hkb'⟩ := hφ b hb0
  obtain ⟨ka2, hka2, hka2'⟩ := hψ a ha0
  obtain ⟨kb2, hkb2, hkb2'⟩ := hψ b hb0
  have e1 : ka2 = ka := by exact_mod_cast (hka2.symm.trans hka)
  have e2 : kb2 = kb := by exact_mod_cast (hkb2.symm.trans hkb)
  subst e1 e2
  have h1 : (φ (algebraMap O L a / algebraMap O L b)).orderTop + ((kb2 : ℤ) : WithTop ℤ) =
      ((ka2 : ℤ) : WithTop ℤ) := by
    rw [← hkb', ← orderTop_mul, ← map_mul, div_mul_cancel₀ _ hb1, hka']
  have h2 : (ψ (algebraMap O L a / algebraMap O L b)).orderTop + ((kb2 : ℤ) : WithTop ℤ) =
      ((ka2 : ℤ) : WithTop ℤ) := by
    rw [← hkb2', ← orderTop_mul, ← map_mul, div_mul_cancel₀ _ hb1, hka2']
  exact WithTop.add_right_cancel (WithTop.coe_ne_top (a := (kb2 : ℤ))) (h1.trans h2.symm)

/-- An element whose image is regular in `z` lies in the valuation ring. -/
theorem mem_of_orderTop_nonneg_of_hord (φ : L →+* LaurentSeries F)
    (hφ : ∀ f : O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal O f = k ∧
      (φ (algebraMap O L f)).orderTop = ((k : ℤ) : WithTop ℤ)) {f : L}
    (hf : 0 ≤ (φ f).orderTop) : ∃ y : O, algebraMap O L y = f := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [map_zero, hf0]⟩
  rcases ValuationRing.isInteger_or_isInteger O f with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, ha⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact inv_ne_zero hf0 ha.symm
    obtain ⟨k, hk, hk'⟩ := hφ a ha0
    have h1 : (φ f).orderTop + ((k : ℤ) : WithTop ℤ) = 0 := by
      rw [← hk', ← orderTop_mul, ← map_mul, ha, mul_inv_cancel₀ hf0, map_one, orderTop_one]
    have hk0 : k = 0 := by
      by_contra hne
      have hpos : (0 : WithTop ℤ) < ((k : ℤ) : WithTop ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero hne
      have : (0 : WithTop ℤ) < (φ f).orderTop + ((k : ℤ) : WithTop ℤ) :=
        lt_of_lt_of_le hpos (le_add_of_nonneg_left hf)
      rw [h1] at this
      exact lt_irrefl _ this
    subst hk0
    have hu : IsUnit a := IsDiscreteValuationRing.addVal_eq_zero_iff.mp (by simpa using hk)
    obtain ⟨u, rfl⟩ := hu
    refine ⟨((u⁻¹ : Oˣ) : O), ?_⟩
    have h2 : algebraMap O L (u : O) * algebraMap O L ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [ha] at h2
    exact (eq_inv_of_mul_eq_one_right h2).trans (inv_inv f)

end Orders

end DimTwoFlowBox

end Saari.EqualMass
