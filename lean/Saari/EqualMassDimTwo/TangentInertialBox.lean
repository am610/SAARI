import Saari.EqualMassDimTwo.FlowBox
import Saari.EqualMassDimTwo.TangentSeries

/-!
# Equal-Mass (`no_dim_two`): regular flow box and rotation gauge (`0 sorry`)

* `exists_flowBoxData_with`: flow-box data whose subalgebra `B` contains prescribed elements of the
  valuation ring (variant of `exists_flowBoxData`);
* `exists_tangentFlowBox_reg`: the tangential flow box `emb : L → K((ξ))((z))` re-instantiated so
  that finitely many prescribed regular elements have images in `K⟦z⟧⟦ξ⟧` (no pole in `ξ` at the
  base point);
* `odeSol`, `exists_gauge`: the formal solution of `∂_ξ E = q E` for `q ∈ K⟦z⟧⟦ξ⟧` (the rotation
  gauge of TeX Section 4.3, `sec:d2-tangent-binaries`), a unit of `K((ξ))((z))` of `z`-order zero.
-/

open scoped BigOperators Polynomial nonZeroDivisors

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Saari.EqualMass

namespace DimTwoFlowBox

universe u v

set_option maxHeartbeats 1600000 in
open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Flow-box data containing prescribed regular elements.** Variant of
`exists_flowBoxData` (same proof, the finite set `S₃ ⊆ O` is added to the generators of the
stable subalgebra): the subalgebra `B` of the flow-box data can be taken to contain any finitely
many elements of the valuation ring. -/
theorem exists_flowBoxData_with {K : Type v} {L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K L]
    (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) (S₃ : Finset P.O) :
    ∃ FD : FlowBoxData K (O := P.O) X, ∀ s ∈ S₃, s ∈ FD.B := by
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
    {ϖ, w, a, (u : P.O), ((u⁻¹ : P.Oˣ) : P.O), (yu : P.O), ((yu⁻¹ : P.Oˣ) : P.O)} ∪ S₃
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
    fun s hs => hS₂B (by simp [S₂, hs])⟩


/-! ## The linear ODE `y' = q y` in `S⟦ξ⟧` -/

section ODE

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- formal integral with zero constant term. -/
noncomputable def intS (α : PowerSeries S) : PowerSeries S :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((n : ℚ)⁻¹) • PowerSeries.coeff (n - 1) α

lemma coeff_zero_intS (α : PowerSeries S) : PowerSeries.coeff 0 (intS α) = 0 := by
  simp [intS]

lemma coeff_succ_intS (α : PowerSeries S) (n : ℕ) :
    PowerSeries.coeff (n + 1) (intS α) = (((n + 1 : ℕ) : ℚ)⁻¹) • PowerSeries.coeff n α := by
  simp [intS]

/-- Picard iterates of `y = 1 + ∫ q y`. -/
noncomputable def picard (q : PowerSeries S) : ℕ → PowerSeries S
  | 0 => 1
  | N + 1 => 1 + intS (q * picard q N)

lemma coeff_zero_picard (q : PowerSeries S) (N : ℕ) : PowerSeries.coeff 0 (picard q N) = 1 := by
  cases N with
  | zero => simp [picard]
  | succ N => rw [picard, map_add, coeff_zero_intS, PowerSeries.coeff_one]; simp

lemma coeff_succ_picard (q : PowerSeries S) (n N : ℕ) :
    PowerSeries.coeff (n + 1) (picard q (N + 1)) =
      (((n + 1 : ℕ) : ℚ)⁻¹) • PowerSeries.coeff n (q * picard q N) := by
  rw [picard, map_add, coeff_succ_intS, PowerSeries.coeff_one]; simp

lemma coeff_picard_stable (q : PowerSeries S) :
    ∀ n N : ℕ, n ≤ N → PowerSeries.coeff n (picard q N) = PowerSeries.coeff n (picard q n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    cases n with
    | zero => rw [coeff_zero_picard, coeff_zero_picard]
    | succ n =>
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [coeff_succ_picard, coeff_succ_picard, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hle : ij.2 ≤ n := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
      rw [ih ij.2 (by omega) N (by omega), ih ij.2 (by omega) n hle]

/-- the solution of `y' = q y`, `y(0) = 1`. -/
noncomputable def odeSol (q : PowerSeries S) : PowerSeries S :=
  PowerSeries.mk fun n => PowerSeries.coeff n (picard q n)

lemma constantCoeff_odeSol (q : PowerSeries S) : PowerSeries.constantCoeff (odeSol q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, odeSol, PowerSeries.coeff_mk,
    coeff_zero_picard]

lemma inv_smul_mul_cast (a : S) (n : ℕ) : ((((n + 1 : ℕ) : ℚ)⁻¹) • a) * ((n : S) + 1) = a := by
  have h : ((n : S) + 1) = algebraMap ℚ S ((n + 1 : ℕ) : ℚ) := by
    rw [map_natCast]; push_cast; rfl
  have hne : (((n + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [h, Algebra.smul_def, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]

theorem derivative_odeSol (q : PowerSeries S) :
    PowerSeries.derivative (R := S) (odeSol q) = q * odeSol q := by
  ext n
  rw [PowerSeries.coeff_derivative, odeSol, PowerSeries.coeff_mk, coeff_succ_picard,
    inv_smul_mul_cast, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hle : ij.2 ≤ n := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
  rw [PowerSeries.coeff_mk, coeff_picard_stable q ij.2 n hle]

end ODE

/-! ## The gauge in `K((ξ))((z))` -/

section Gauge

variable (K : Type*) [Field K] [CharZero K]

lemma J_orderTop_nonneg (g : PowerSeries (PowerSeries K)) : 0 ≤ (J K g).orderTop := by
  rw [J_apply]
  exact (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩

/-- **Rotation gauge.** For `q ∈ K⟦z⟧⟦ξ⟧` the equation `∂_ξ E = q E` has a solution which is a
unit of `K((ξ))((z))`, regular in `z` together with its inverse. -/
theorem exists_gauge (q : PowerSeries (PowerSeries K)) :
    ∃ E Ei : LaurentSeries (LaurentSeries K), E * Ei = 1 ∧ 0 ≤ E.orderTop ∧ 0 ≤ Ei.orderTop ∧
      coefDeriv K E = J K q * E := by
  have hu : IsUnit (odeSol q) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_odeSol]; exact isUnit_one)
  obtain ⟨y, hy⟩ := hu
  refine ⟨J K (odeSol q), J K ((y⁻¹ : (PowerSeries (PowerSeries K))ˣ) : PowerSeries (PowerSeries K)),
    ?_, J_orderTop_nonneg K _, J_orderTop_nonneg K _, ?_⟩
  · rw [← map_mul, ← hy, Units.mul_inv, map_one]
  · rw [coefDeriv_J, derivative_odeSol, map_mul]

end Gauge

/-! ## The regular flow box -/

section Reg

variable {K : Type v} {L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed K]

open DimTwoTangent in
/-- **Tangential flow box with prescribed regular elements.** As `exists_tangentFlowBox`, and in
addition the images of the finitely many given elements of the valuation ring lie in the image of
`J : K⟦z⟧⟦ξ⟧ → K((ξ))((z))` (all their `z`-coefficients are power series in `ξ`). -/
theorem exists_tangentFlowBox_reg (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) (S₃ : Finset P.O) :
    ∃ FB : TangentFlowBox K (LaurentSeries K) X,
      (∀ g, FB.d g = laurentDeriv K g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      ∀ s ∈ S₃, ∃ g : PowerSeries (PowerSeries K), FB.emb (algebraMap P.O L s) = J K g := by
  obtain ⟨FD, hS⟩ := exists_flowBoxData_with P hfg hT hX S₃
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
  refine ⟨tangentFlowBoxOfEmb FD.m FD.emb hc hXe, fun g => laurentFlowCoeff_d g, rfl, rfl, hord,
    fun s hs => ⟨_, (FD.emb_coe ⟨s, hS s hs⟩).trans (FD.embB_apply _)⟩⟩

end Reg

/-- the coefficientwise derivation of the flow box is `coefDeriv`. -/
lemma serD_eq_coefDeriv {K : Type*} [Field K] [CharZero K]
    (P : DimTwoTangent.FlowCoeff K (LaurentSeries K)) (hd : ∀ g, P.d g = laurentDeriv K g)
    (f : LaurentSeries (LaurentSeries K)) : DimTwoTangent.serD P.d f = coefDeriv K f := by
  ext n
  rw [DimTwoTangent.coeff_serD, coefDeriv_coeff, hd]

end DimTwoFlowBox

end Saari.EqualMass
