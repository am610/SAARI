import Saari.EqualMassDimOne.Interface.Field

/-!
# Equal-Mass (`no_dim_two`, D2.3): derivations at a discrete valuation ring

Generic algebra (no surface model here). `O` is a discrete valuation ring with fraction field `L`,
`K ⊆ O` a field of constants and `D : Derivation K L L`.

* `HasBoundedPoles O D`: some nonzero `d ∈ O` has `d • D (O) ⊆ O` (automatic for divisorial `O`,
  see `Saari.EqualMassDimTwo.DivisorExists`).
* `IsTransverse O D` / `IsTangential O D`: for the normalized derivation `D₀ = c • D`
  (`D₀ O ⊆ O`, `D₀ O ⊄ 𝔪`), either `D₀ ϖ` is a unit (transverse) or `D₀ 𝔪 ⊆ 𝔪` (tangential).
* `transverse_or_tangential`, `not_transverse_and_tangential`: the dichotomy.
* `taylorAlgHom`, `IsTransverse.exists_laurent_embedding`: in the transverse case the Taylor map
  along `Y = D₀ / D₀ ϖ` embeds `L` into `Frac κ⟦X⟧` with `ϖ ↦ X` and `D = ψ (D ϖ) • d/dX`
  (the form of `DimOneCurveModel.ψ`, `hψ_ϖ`, `hψ_chain`), for any residue map `ρ : O → κ`.
* `IsTangential.exists_normalized`: in the tangential case `D₀` preserves `O` and `𝔪`, induces a
  nonzero derivation of the residue field, and satisfies the twisted leading-coefficient rule
  `D₀ (ϖ ^ j * f) = ϖ ^ j * (D₀ f + j * a * f)`.
-/

open scoped BigOperators Polynomial nonZeroDivisors

set_option linter.unusedSectionVars false

namespace Saari.EqualMass

namespace DimTwoDivisor

section Generic

variable {K O L : Type*} [Field K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field L] [Algebra K O] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]

/-- Underlying function of `restrictDeriv`. -/
noncomputable def restrictFun (D : Derivation K L L) (c : L)
    (h : ∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g) (f : O) : O :=
  Classical.choose (h f)

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra K O] [IsScalarTower K O L]
  [IsFractionRing O L] in
lemma restrictFun_spec (D : Derivation K L L) (c : L)
    (h : ∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g) (f : O) :
    algebraMap O L (restrictFun D c h f) = c * D (algebraMap O L f) :=
  (Classical.choose_spec (h f)).symm

/-- `c • D` restricted to `O`, when it preserves `O`. -/
noncomputable def restrictDeriv (D : Derivation K L L) (c : L)
    (h : ∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g) : Derivation K O O :=
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  { toFun := restrictFun D c h
    map_add' := fun x y => hinj (by
      rw [map_add, restrictFun_spec, restrictFun_spec, restrictFun_spec, map_add, map_add,
        mul_add])
    map_smul' := fun a x => hinj (by
      dsimp only [RingHom.id_apply]
      have h1 : algebraMap O L (a • x) = a • algebraMap O L x := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def,
          IsScalarTower.algebraMap_apply K O L]
      rw [restrictFun_spec, h1, D.map_smul, Algebra.smul_def a (restrictFun D c h x), map_mul,
        restrictFun_spec, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K O L]
      ring)
    map_one_eq_zero' := hinj (by
      change algebraMap O L (restrictFun D c h 1) = algebraMap O L 0
      rw [restrictFun_spec, map_one, D.map_one_eq_zero, mul_zero, map_zero])
    leibniz' := fun x y => hinj (by
      change algebraMap O L (restrictFun D c h (x * y)) =
        algebraMap O L (x • restrictFun D c h y + y • restrictFun D c h x)
      simp only [smul_eq_mul, map_add, map_mul]
      rw [restrictFun_spec, restrictFun_spec, restrictFun_spec, map_mul, D.leibniz]
      simp only [smul_eq_mul]
      ring) }

lemma restrictDeriv_spec (D : Derivation K L L) (c : L)
    (h : ∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g) (f : O) :
    algebraMap O L (restrictDeriv D c h f) = c * D (algebraMap O L f) :=
  restrictFun_spec D c h f

variable (O)

/-- A nonzero element of `O` clears the poles of `D` on all of `O`. -/
def HasBoundedPoles (D : Derivation K L L) : Prop :=
  ∃ d : O, d ≠ 0 ∧ ∀ f : O, ∃ g : O, algebraMap O L d * D (algebraMap O L f) = algebraMap O L g

/-- `D` is transverse to the divisor of `O`: after normalization `D₀ = c • D` preserves `O` and
`D₀ ϖ` is a unit for a uniformizer `ϖ`. -/
def IsTransverse (D : Derivation K L L) : Prop :=
  ∃ c : L, c ≠ 0 ∧ (∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g) ∧
    ∃ ϖ u : O, Irreducible ϖ ∧ IsUnit u ∧ c * D (algebraMap O L ϖ) = algebraMap O L u

/-- `D` is tangential to the divisor of `O`: after normalization `D₀ = c • D` preserves `O` and
the maximal ideal, and is nonzero on the residue field. -/
def IsTangential (D : Derivation K L L) : Prop :=
  ∃ c : L, c ≠ 0 ∧ (∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g) ∧
    (∃ f u : O, IsUnit u ∧ c * D (algebraMap O L f) = algebraMap O L u) ∧
    ∀ f ∈ IsLocalRing.maximalIdeal O,
      ∃ g ∈ IsLocalRing.maximalIdeal O, c * D (algebraMap O L f) = algebraMap O L g

variable {O}

lemma eq_zero_of_forall_algebraMap_eq_zero (D : Derivation K L L)
    (h : ∀ f : O, D (algebraMap O L f) = 0) : D = 0 := by
  ext x
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors O) x
  dsimp only at hx
  have hs : algebraMap O L (s : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr (nonZeroDivisors.ne_zero s.2)
  have h1 := congrArg D hx
  rw [D.leibniz, h, h, smul_zero, zero_add, smul_eq_mul] at h1
  simpa [hs] using h1

/-- **Dichotomy.** A nonzero derivation with bounded poles along `O` is transverse or tangential. -/
theorem transverse_or_tangential {D : Derivation K L L} (hb : HasBoundedPoles O D) (hD : D ≠ 0) :
    IsTransverse O D ∨ IsTangential O D := by
  classical
  obtain ⟨d, hd, hmap⟩ := hb
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  set Dd : Derivation K O O := restrictDeriv D (algebraMap O L d) hmap with hDd
  have hDd_spec : ∀ f, algebraMap O L (Dd f) = algebraMap O L d * D (algebraMap O L f) :=
    restrictDeriv_spec D _ hmap
  have hιd : algebraMap O L d ≠ 0 := (map_ne_zero_iff _ hinj).mpr hd
  have hιϖ : algebraMap O L ϖ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
  have hex : ∃ n : ℕ, ∃ (f : O) (u : Oˣ), Dd f = ↑u * ϖ ^ n := by
    by_contra hcon
    apply hD
    apply eq_zero_of_forall_algebraMap_eq_zero (O := O)
    intro f
    by_cases hf : Dd f = 0
    · have := hDd_spec f
      rw [hf, map_zero] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hιd
      · exact h
    · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf hϖ
      exact absurd ⟨n, f, u, hu⟩ hcon
  let n := Nat.find hex
  obtain ⟨f₀, u₀, hf₀⟩ := Nat.find_spec hex
  have hdvd : ∀ f : O, ϖ ^ n ∣ Dd f := by
    intro f
    by_cases hf : Dd f = 0
    · rw [hf]; exact dvd_zero _
    · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf hϖ
      have hnk : n ≤ k := Nat.find_min' hex ⟨f, u, hu⟩
      rw [hu]
      exact Dvd.dvd.mul_left (pow_dvd_pow ϖ hnk) _
  choose q hq using hdvd
  let c : L := algebraMap O L d / algebraMap O L ϖ ^ n
  have hc : c ≠ 0 := div_ne_zero hιd (pow_ne_zero _ hιϖ)
  have hcD : ∀ f : O, c * D (algebraMap O L f) = algebraMap O L (q f) := by
    intro f
    have h1 := hDd_spec f
    rw [hq f, map_mul, map_pow] at h1
    dsimp only [c]
    rw [div_mul_eq_mul_div, ← h1]
    field_simp
  have hq₀ : q f₀ = ↑u₀ := by
    have h1 := hq f₀
    rw [hf₀, mul_comm] at h1
    exact (mul_left_cancel₀ (pow_ne_zero n hϖ.ne_zero) h1).symm
  have hpres : ∀ f : O, ∃ g : O, c * D (algebraMap O L f) = algebraMap O L g :=
    fun f => ⟨q f, hcD f⟩
  by_cases hu : IsUnit (q ϖ)
  · exact Or.inl ⟨c, hc, hpres, ϖ, q ϖ, hϖ, hu, hcD ϖ⟩
  · refine Or.inr ⟨c, hc, hpres, ⟨f₀, ↑u₀, u₀.isUnit, by rw [hcD f₀, hq₀]⟩, ?_⟩
    intro f hf
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hf
    obtain ⟨f', rfl⟩ := hf
    refine ⟨ϖ * q f' + f' * q ϖ, ?_, ?_⟩
    · refine Ideal.add_mem _ ?_ ?_
      · rw [hϖ.maximalIdeal_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
      · exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    · rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, map_add, map_mul, map_mul,
        ← hcD f', ← hcD ϖ]
      ring

/-- Transverse and tangential exclude each other. -/
theorem not_transverse_and_tangential {D : Derivation K L L}
    (h1 : IsTransverse O D) (h2 : IsTangential O D) : False := by
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨c₁, hc₁, hp₁, ϖ, u₁, hϖ, hu₁, hϖ₁⟩ := h1
  obtain ⟨c₂, hc₂, hp₂, ⟨f₀, u₂, hu₂, hf₂⟩, hm₂⟩ := h2
  obtain ⟨g, hg, hϖ₂⟩ := hm₂ ϖ (by
    rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  obtain ⟨h, hf₁⟩ := hp₁ f₀
  have key : algebraMap O L (u₁ * u₂) = algebraMap O L (g * h) := by
    rw [map_mul, map_mul, ← hϖ₁, ← hf₂, ← hϖ₂, ← hf₁]
    ring
  have := hinj key
  have hunit : IsUnit (g * h) := this ▸ hu₁.mul hu₂
  exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.mul_mem_right h _ hg) hunit

end Generic

/-! ## Taylor embedding along a derivation `Y` of `O` with `Y ϖ = 1` -/

section Taylor

variable {K O κ : Type*} [Field K] [CommRing O] [Algebra K O]
  [Field κ] [CharZero κ] [Algebra K κ]

/-- Taylor expansion `f ↦ ∑ ρ (Yⁿ f) / n! Xⁿ`. -/
noncomputable def taylorFun (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f : O) : PowerSeries κ :=
  PowerSeries.mk fun n => ((n.factorial : κ))⁻¹ * ρ (Y^[n] f)

lemma coeff_taylorFun (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f : O) (n : ℕ) :
    PowerSeries.coeff n (taylorFun Y ρ f) = ((n.factorial : κ))⁻¹ * ρ (Y^[n] f) :=
  PowerSeries.coeff_mk n _

lemma iterate_add (Y : Derivation K O O) (n : ℕ) (f g : O) :
    Y^[n] (f + g) = Y^[n] f + Y^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, map_add, ih]; rfl

lemma iterate_zero' (Y : Derivation K O O) (n : ℕ) : Y^[n] (0 : O) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, map_zero, ih]

lemma taylorFun_add (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f g : O) :
    taylorFun Y ρ (f + g) = taylorFun Y ρ f + taylorFun Y ρ g := by
  ext n
  rw [map_add, coeff_taylorFun, coeff_taylorFun, coeff_taylorFun, iterate_add, map_add, mul_add]

lemma derivPS_taylorFun (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f : O) :
    derivPS (taylorFun Y ρ f) = taylorFun Y ρ (Y f) := by
  ext n
  rw [coeff_derivPS, coeff_taylorFun, coeff_taylorFun, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]

lemma taylorFun_mul (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f g : O) :
    taylorFun Y ρ (f * g) = taylorFun Y ρ f * taylorFun Y ρ g := by
  ext n
  induction n generalizing f g with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_taylorFun, coeff_taylorFun, coeff_taylorFun]
    simp
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn
    rw [← coeff_derivPS, ← coeff_derivPS, derivPS_taylorFun, Derivation.leibniz, Derivation.leibniz,
      derivPS_taylorFun, derivPS_taylorFun, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      taylorFun_add, map_add, map_add, ih, ih]

lemma iterate_succ_eq_zero_of_eq_zero (Y : Derivation K O O) {f : O} (hf : Y f = 0) (n : ℕ) :
    Y^[n + 1] f = 0 := by
  rw [Function.iterate_succ_apply, hf, iterate_zero']

lemma taylorFun_algebraMap (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (c : K) :
    taylorFun Y ρ (algebraMap K O c) = PowerSeries.C (algebraMap K κ c) := by
  ext n
  rw [coeff_taylorFun, PowerSeries.coeff_C]
  cases n with
  | zero => simp
  | succ n =>
    rw [iterate_succ_eq_zero_of_eq_zero Y (Y.map_algebraMap c), map_zero, mul_zero]
    simp

/-- The Taylor map as a `K`-algebra homomorphism `O → κ⟦X⟧`. -/
noncomputable def taylorAlgHom (Y : Derivation K O O) (ρ : O →ₐ[K] κ) : O →ₐ[K] PowerSeries κ where
  toFun := taylorFun Y ρ
  map_one' := by
    have := taylorFun_algebraMap Y ρ (1 : K)
    simpa using this
  map_mul' := taylorFun_mul Y ρ
  map_zero' := by
    have := taylorFun_algebraMap Y ρ (0 : K)
    simpa using this
  map_add' := taylorFun_add Y ρ
  commutes' c := by
    rw [taylorFun_algebraMap]
    exact PowerSeries.algebraMap_apply.symm

lemma coeff_taylorAlgHom (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f : O) (n : ℕ) :
    PowerSeries.coeff n (taylorAlgHom Y ρ f) = ((n.factorial : κ))⁻¹ * ρ (Y^[n] f) :=
  coeff_taylorFun Y ρ f n

lemma constantCoeff_taylorAlgHom (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f : O) :
    PowerSeries.constantCoeff (taylorAlgHom Y ρ f) = ρ f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorAlgHom]
  simp

lemma derivPS_taylorAlgHom (Y : Derivation K O O) (ρ : O →ₐ[K] κ) (f : O) :
    derivPS (taylorAlgHom Y ρ f) = taylorAlgHom Y ρ (Y f) :=
  derivPS_taylorFun Y ρ f

lemma taylorAlgHom_uniformizer (Y : Derivation K O O) (ρ : O →ₐ[K] κ) {ϖ : O}
    (hY : Y ϖ = 1) (hρ : ρ ϖ = 0) : taylorAlgHom Y ρ ϖ = PowerSeries.X := by
  ext n
  rw [coeff_taylorAlgHom, PowerSeries.coeff_X]
  match n with
  | 0 => simp [hρ]
  | 1 => simp [hY]
  | n + 2 =>
    have h2 : Y^[n + 2] ϖ = 0 := by
      rw [Function.iterate_succ_apply, hY]
      exact iterate_succ_eq_zero_of_eq_zero Y Y.map_one_eq_zero n
    rw [h2, map_zero, mul_zero]
    simp

variable [IsDomain O] [IsDiscreteValuationRing O]

lemma taylorAlgHom_injective_and_order (Y : Derivation K O O) (ρ : O →ₐ[K] κ) {ϖ : O}
    (hϖ : Irreducible ϖ) (hY : Y ϖ = 1)
    (hρ : ∀ x : O, ρ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal O) :
    Function.Injective (taylorAlgHom Y ρ) ∧
      ∀ x : O, (taylorAlgHom Y ρ x).order = IsDiscreteValuationRing.addVal O x := by
  have hρϖ : ρ ϖ = 0 := (hρ ϖ).mpr (by
    rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  have hunit_ord0 : ∀ u : Oˣ, (taylorAlgHom Y ρ (u : O)).order = 0 := by
    intro u
    have hcc : PowerSeries.constantCoeff (taylorAlgHom Y ρ (u : O)) ≠ 0 := by
      rw [constantCoeff_taylorAlgHom]
      intro h0
      exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit ((hρ _).mp h0)
    exact not_ne_iff.mp fun hne => hcc (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne)
  have hord : ∀ x : O, (taylorAlgHom Y ρ x).order = IsDiscreteValuationRing.addVal O x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [map_zero, PowerSeries.order_zero, IsDiscreteValuationRing.addVal_zero]
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
      rw [IsDiscreteValuationRing.addVal_def' u hϖ n, map_mul, map_pow,
          taylorAlgHom_uniformizer Y ρ hY hρϖ,
          PowerSeries.order_mul, hunit_ord0 u, zero_add, PowerSeries.order_X_pow]
  refine ⟨?_, hord⟩
  intro x y hxy
  have hsub0 : taylorAlgHom Y ρ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  by_contra hne
  have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨n, u, hfac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne0 hϖ
  have ho := hord (x - y)
  rw [hsub0, PowerSeries.order_zero, hfac, IsDiscreteValuationRing.addVal_def' u hϖ n] at ho
  exact ENat.natCast_ne_top n ho.symm

end Taylor

/-! ## Transverse case: Laurent embedding with chain rule -/

section Transverse

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {K O L κ : Type*} [Field K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field L] [Algebra K O] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
  [Field κ] [CharZero κ] [Algebra K κ]

/-- In the transverse case the normalized derivative of every uniformizer is a unit. -/
theorem IsTransverse.forall_irreducible {D : Derivation K L L} (hT : IsTransverse O D) :
    ∃ c : L, c ≠ 0 ∧ ∃ D₀ : Derivation K O O,
      (∀ f : O, algebraMap O L (D₀ f) = c * D (algebraMap O L f)) ∧
      ∀ ϖ : O, Irreducible ϖ → IsUnit (D₀ ϖ) := by
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨c, hc, hp, ϖ, u, hϖ, hu, hϖu⟩ := hT
  refine ⟨c, hc, restrictDeriv D c hp, restrictDeriv_spec D c hp, ?_⟩
  set D₀ := restrictDeriv D c hp with hD₀
  have hD₀ϖ : D₀ ϖ = u := hinj (by rw [restrictDeriv_spec, hϖu])
  intro ϖ' hϖ'
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible O hϖ hϖ'
  by_contra hnu
  have hmem : D₀ ϖ' ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hnu
  rw [← hv, D₀.leibniz, smul_eq_mul, smul_eq_mul, hD₀ϖ] at hmem
  have hϖm : ϖ * D₀ (v : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [hϖ.maximalIdeal_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
  have h2 : (v : O) * u ∈ IsLocalRing.maximalIdeal O := by
    have := Ideal.sub_mem _ hmem hϖm
    simpa using this
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 (v.isUnit.mul hu)

/-- **Transverse Laurent embedding (`0 sorry`).** If `D` is transverse to the DVR `O`, then for
every uniformizer `ϖ` and every residue map `ρ : O → κ` (kernel `𝔪`, `κ` of characteristic zero,
e.g. `κ = AlgebraicClosure (ResidueField O)`), the Taylor expansion along `D / D ϖ` gives an
injective `ψ : L →ₐ[K] Frac κ⟦X⟧` with `ψ ϖ = X`, orders equal to valuations, leading coefficients
given by `ρ`, and `ψ (D f) = ψ (D ϖ) * d/dX (ψ f)`. -/
theorem IsTransverse.exists_laurent_embedding {D : Derivation K L L} (hT : IsTransverse O D)
    {ϖ : O} (hϖ : Irreducible ϖ)
    (ρ : O →ₐ[K] κ) (hρ : ∀ x : O, ρ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal O) :
    ∃ ψ : L →ₐ[K] FractionRing (PowerSeries κ),
      Function.Injective ψ ∧
      ψ (algebraMap O L ϖ) =
        algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ)) PowerSeries.X ∧
      (∀ f : O, ∃ g : PowerSeries κ,
        ψ (algebraMap O L f) = algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ)) g ∧
        PowerSeries.constantCoeff g = ρ f ∧
        g.order = IsDiscreteValuationRing.addVal O f) ∧
      ∀ f : L, ψ (D f) = ψ (D (algebraMap O L ϖ)) * derivFracPS (ψ f) := by
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨c, hc, D₀, hD₀, hunit⟩ := hT.forall_irreducible
  obtain ⟨u, hu⟩ := hunit ϖ hϖ
  let Y : Derivation K O O := ((u⁻¹ : Oˣ) : O) • D₀
  have hY_apply : ∀ f, Y f = ((u⁻¹ : Oˣ) : O) * D₀ f := fun f => rfl
  have hYϖ : Y ϖ = 1 := by rw [hY_apply, ← hu, Units.inv_mul]
  have hD₀Y : ∀ f, D₀ f = (u : O) * Y f := fun f => by
    rw [hY_apply, ← mul_assoc, Units.mul_inv, one_mul]
  let T := taylorAlgHom Y ρ
  obtain ⟨hTinj, hTord⟩ := taylorAlgHom_injective_and_order Y ρ hϖ hYϖ hρ
  have hρϖ : ρ ϖ = 0 := (hρ ϖ).mpr (by
    rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  let ιPS := algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ))
  have hιPS_inj : Function.Injective ιPS :=
    IsFractionRing.injective (PowerSeries κ) (FractionRing (PowerSeries κ))
  let g₀ : O →ₐ[K] FractionRing (PowerSeries κ) :=
    (IsScalarTower.toAlgHom K (PowerSeries κ) (FractionRing (PowerSeries κ))).comp T
  have hg₀ : Function.Injective g₀ := hιPS_inj.comp hTinj
  let ψ : L →ₐ[K] FractionRing (PowerSeries κ) := IsFractionRing.liftAlgHom hg₀
  have hψι : ∀ f : O, ψ (algebraMap O L f) = ιPS (T f) := fun f => by
    change IsFractionRing.lift hg₀ (algebraMap O L f) = _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hψ_inj : Function.Injective ψ := (ψ : L →+* FractionRing (PowerSeries κ)).injective
  have hψϖ : ψ (algebraMap O L ϖ) = ιPS PowerSeries.X := by
    rw [hψι, taylorAlgHom_uniformizer Y ρ hYϖ hρϖ]
  have hψc : ψ c ≠ 0 := (map_ne_zero_iff ψ hψ_inj).mpr hc
  -- chain rule on `O`
  have hchainO : ∀ f : O, ψ c * ψ (D (algebraMap O L f)) =
      ιPS (T u) * derivFracPS (ψ (algebraMap O L f)) := by
    intro f
    rw [← map_mul, ← hD₀, hD₀Y, map_mul, map_mul, hψι, hψι, hψι,
      fractionRingDerivation_algebraMap, derivPS_taylorAlgHom]
  have hτ : ψ c * ψ (D (algebraMap O L ϖ)) = ιPS (T u) := by
    rw [hchainO ϖ, hψϖ, fractionRingDerivation_algebraMap, derivPS_X, map_one, mul_one]
  have hchainO' : ∀ f : O, ψ (D (algebraMap O L f)) =
      ψ (D (algebraMap O L ϖ)) * derivFracPS (ψ (algebraMap O L f)) := by
    intro f
    apply mul_left_cancel₀ hψc
    rw [hchainO f, ← mul_assoc, hτ]
  refine ⟨ψ, hψ_inj, hψϖ, fun f => ⟨T f, hψι f, constantCoeff_taylorAlgHom Y ρ f, hTord f⟩, ?_⟩
  intro x
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors O) x
  dsimp only at hx
  have hs : algebraMap O L (s : O) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero s.2)
  have hψs : ψ (algebraMap O L (s : O)) ≠ 0 := (map_ne_zero_iff ψ hψ_inj).mpr hs
  have h1 := congrArg (fun y => ψ (D y)) hx
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hchainO' a,
    hchainO' (s : O)] at h1
  have h2 := congrArg (fun y => derivFracPS (ψ y)) hx
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  apply mul_left_cancel₀ hψs
  rw [← h2] at h1
  linear_combination h1

end Transverse

/-! ## Tangential case: normalized derivation, residue derivation, leading-coefficient rule -/

section Tangential

variable {K O L : Type*} [Field K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field L] [Algebra K O] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]

/-- **Tangential normal form (`0 sorry`).** If `D` is tangential to `O`, the normalized
derivation `D₀ = c • D` preserves `O` and `𝔪`, takes a unit value somewhere, hence induces a
nonzero derivation `δ` of the residue field `O ⧸ 𝔪`, and for every uniformizer `ϖ` there is
`a ∈ O` with `D₀ ϖ = ϖ a` and `D₀ (ϖ ^ j f) = ϖ ^ j (D₀ f + j a f)`: on the `j`-th graded piece
`D₀` acts as `δ + j ā`. -/
theorem IsTangential.exists_normalized {D : Derivation K L L} (hT : IsTangential O D) :
    ∃ (c : L) (D₀ : Derivation K O O), c ≠ 0 ∧
      (∀ f : O, algebraMap O L (D₀ f) = c * D (algebraMap O L f)) ∧
      (∀ f ∈ IsLocalRing.maximalIdeal O, D₀ f ∈ IsLocalRing.maximalIdeal O) ∧
      (∃ f : O, IsUnit (D₀ f)) ∧
      (∃ δ : Derivation K (O ⧸ IsLocalRing.maximalIdeal O) (O ⧸ IsLocalRing.maximalIdeal O),
        δ ≠ 0 ∧ ∀ f : O, δ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (D₀ f)) ∧
      ∀ ϖ : O, Irreducible ϖ → ∃ a : O, D₀ ϖ = ϖ * a ∧
        (∀ (j : ℕ) (f : O), D₀ (ϖ ^ j * f) = ϖ ^ j * (D₀ f + (j : O) * a * f)) ∧
        ∀ (j : ℤ) (x : L), c * D (algebraMap O L ϖ ^ j * x) =
          algebraMap O L ϖ ^ j * (c * D x + (j : L) * algebraMap O L a * x) := by
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨c, hc, hp, ⟨f₀, u, hu, hf₀⟩, hm⟩ := hT
  set D₀ := restrictDeriv D c hp with hD₀
  have hspec : ∀ f : O, algebraMap O L (D₀ f) = c * D (algebraMap O L f) :=
    restrictDeriv_spec D c hp
  have hmem : ∀ f ∈ IsLocalRing.maximalIdeal O, D₀ f ∈ IsLocalRing.maximalIdeal O := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := hm f hf
    have : D₀ f = g := hinj (by rw [hspec, hfg])
    rw [this]; exact hg
  have hunit : IsUnit (D₀ f₀) := by
    have : D₀ f₀ = u := hinj (by rw [hspec, hf₀])
    rw [this]; exact hu
  refine ⟨c, D₀, hc, hspec, hmem, ⟨f₀, hunit⟩,
    ⟨quotientDerivation D₀ _ hmem, ?_, fun f => rfl⟩, ?_⟩
  · intro h0
    have h1 : quotientDerivation D₀ _ hmem (Ideal.Quotient.mk _ f₀) = 0 := by rw [h0]; rfl
    rw [quotientDerivation_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact (IsLocalRing.mem_maximalIdeal _).mp h1 hunit
  · intro ϖ hϖ
    have hϖm : D₀ ϖ ∈ IsLocalRing.maximalIdeal O := hmem ϖ (by
      rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hϖm
    obtain ⟨a, ha⟩ := hϖm
    have hιϖ : algebraMap O L ϖ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
    refine ⟨a, ha, ?_, ?_⟩
    · intro j f
      rw [D₀.leibniz, D₀.leibniz_pow, ha, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel]
        push_cast
        ring
    · intro j x
      have hDϖ : c * D (algebraMap O L ϖ) = algebraMap O L ϖ * algebraMap O L a := by
        rw [← hspec, ha, map_mul]
      rw [D.leibniz, D.leibniz_zpow, smul_eq_mul, smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
      have hz : algebraMap O L ϖ ^ j = algebraMap O L ϖ ^ (j - 1) * algebraMap O L ϖ := by
        rw [← zpow_add_one₀ hιϖ, sub_add_cancel]
      rw [hz]
      linear_combination ((j : L) * algebraMap O L ϖ ^ (j - 1) * x) * hDϖ

end Tangential

end DimTwoDivisor

end Saari.EqualMass
