import Saari.EqualMassDimTwo.TrdegSpec
import Saari.EqualMassDimTwo.Indep
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Equal-Mass (`no_dim_two`): `trdeg ℂ(x) = 2` for a dimension-two surface model

* `shape_isAlgebraic_sqDistField`: the 11 shape coordinates (frame positions `x 0..4`, reciprocal
  distances `x 11..16`) are algebraic over the squared-distance field `ℂ(Z)`.
* `exists_transcendenceBasis_sqDistField`: Noether normalisation of `ℂ[Z]` (Krull dimension two)
  gives `y 0, y 1 ∈ ℂ(Z)` algebraically independent with every `Z e` algebraic over `ℂ(y)`.
* `trdeg_coreField_of_velocity`, `trdeg_core_of_velocity`: if the six velocity coordinates are
  algebraic over the shape field, then `ℂ(x)` has transcendence degree two over `ℂ`.
* `DivisorialPlace_T_singleton_of_trdeg`, `DivisorialPlace_residue_isAlgebraic`: for a field of
  transcendence degree two, the unit part `T` of a divisorial place is a single element `τ`, and
  every residue class is algebraic over `ℂ(τ̄)`.
-/

open scoped BigOperators
open Cardinal

namespace Saari.EqualMass
namespace DimTwoTrdeg

/-! ## 1. Generic algebra: algebraicity over a subalgebra -/

section Generic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- If the generators of a field `k(S)` are algebraic over a subalgebra `R`, so is `k(S)`. -/
theorem isAlgebraic_of_mem_adjoin (R : Subalgebra k L) {S : Set L}
    (hS : ∀ s ∈ S, IsAlgebraic R s) {z : L} (hz : z ∈ IntermediateField.adjoin k S) :
    IsAlgebraic R z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => exact isAlgebraic_algebraMap (algebraMap k R c)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ hx => exact hx.inv
  | mul x y _ _ hx hy => exact hx.mul hy

/-- Transitivity: algebraic over an intermediate field which is algebraic over `R`. -/
theorem isAlgebraic_trans_intermediateField (R : Subalgebra k L) (K : IntermediateField k L)
    (hK : ∀ z ∈ K, IsAlgebraic R z) {x : L} (hx : IsAlgebraic K x) : IsAlgebraic R x := by
  let A : Subalgebra R L := Subalgebra.algebraicClosure R L
  let f : K →+* A := (algebraMap K L).codRestrict A fun z => hK z.1 z.2
  have hf : Function.Injective f := f.injective
  have hxA : IsAlgebraic A x :=
    hx.ringHom_of_comp_eq f (RingHom.id L) hf (by ext z; rfl)
  exact hxA.restrictScalars R

end Generic

/-! ## 2. Shape coordinates are algebraic over `ℂ(Z)` -/

variable (M : DimTwoSurfaceModel)

lemma Z_mem_sqDistField (e : Fin 6) : M.Z e ∈ sqDistField M :=
  IntermediateField.subset_adjoin _ _ ⟨e, rfl⟩

/-- The shape coordinates are algebraic over the squared-distance field. -/
theorem shape_isAlgebraic_sqDistField (k : Fin 17) (hk : shapeIdx k) :
    IsAlgebraic (sqDistField M) (M.x k) := by
  let K := sqDistField M
  let A : IntermediateField K M.L := algebraicClosure K M.L
  have hmem : ∀ {u : M.L}, u ∈ A ↔ IsAlgebraic K u := mem_algebraicClosure_iff
  have hZ : ∀ e, M.Z e ∈ A := fun e =>
    hmem.mpr (isAlgebraic_algebraMap (⟨M.Z e, Z_mem_sqDistField M e⟩ : K))
  have hsq : ∀ {u : M.L}, u ^ 2 ∈ A → u ∈ A := fun h =>
    hmem.mpr (IsAlgebraic.of_pow two_pos (hmem.mp h))
  have hx0_ne : M.x 0 ≠ 0 := fun h0 => by
    have h1 := M.hx0_r13; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hZ2 : M.Z 2 = M.x 0 ^ 2 := by
    rw [M.hZ_def]; simp [jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
  have hZ4 : M.Z 4 = M.x 1 ^ 2 + M.x 2 ^ 2 := by
    rw [M.hZ_def]; simp [jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
  have hZ0 : M.Z 0 = (M.x 1 - M.x 0) ^ 2 + M.x 2 ^ 2 := by
    rw [M.hZ_def]; simp [jetSqDistC, sqDistPair, jetPos1C, jetPos2C, jetPos1, jetPos2]
  have hZ5 : M.Z 5 = M.x 3 ^ 2 + M.x 4 ^ 2 := by
    rw [M.hZ_def]; simp [jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
  have hZ1 : M.Z 1 = (M.x 3 - M.x 0) ^ 2 + M.x 4 ^ 2 := by
    rw [M.hZ_def]; simp [jetSqDistC, sqDistPair, jetPos1C, jetPos2C, jetPos1, jetPos2]
  have h2x0_ne : 2 * M.x 0 ≠ 0 := mul_ne_zero two_ne_zero hx0_ne
  have hx0 : M.x 0 ∈ A := hsq (hZ2 ▸ hZ 2)
  have h2x0 : 2 * M.x 0 ∈ A := A.mul_mem (A.natCast_mem 2) hx0
  have hx1 : M.x 1 ∈ A := by
    have h : M.x 1 = (M.Z 4 + M.Z 2 - M.Z 0) / (2 * M.x 0) := by
      rw [eq_div_iff h2x0_ne, hZ4, hZ2, hZ0]; ring
    rw [h]; exact A.div_mem (A.sub_mem (A.add_mem (hZ 4) (hZ 2)) (hZ 0)) h2x0
  have hx3 : M.x 3 ∈ A := by
    have h : M.x 3 = (M.Z 5 + M.Z 2 - M.Z 1) / (2 * M.x 0) := by
      rw [eq_div_iff h2x0_ne, hZ5, hZ2, hZ1]; ring
    rw [h]; exact A.div_mem (A.sub_mem (A.add_mem (hZ 5) (hZ 2)) (hZ 1)) h2x0
  have hx2 : M.x 2 ∈ A := by
    refine hsq ?_
    have h : M.x 2 ^ 2 = M.Z 4 - M.x 1 ^ 2 := by rw [hZ4]; ring
    rw [h]; exact A.sub_mem (hZ 4) (pow_mem hx1 2)
  have hx4 : M.x 4 ∈ A := by
    refine hsq ?_
    have h : M.x 4 ^ 2 = M.Z 5 - M.x 3 ^ 2 := by rw [hZ5]; ring
    rw [h]; exact A.sub_mem (hZ 5) (pow_mem hx3 2)
  have hr : ∀ e : Fin 6, M.x (jetEdgeRecipIdx e) ∈ A := by
    intro e
    refine hsq ?_
    have h : M.x (jetEdgeRecipIdx e) ^ 2 = (M.Z e)⁻¹ := by
      rw [← M.hr_def]; exact eq_inv_of_mul_eq_one_right (M.hZr_inv e)
    rw [h]; exact A.inv_mem (hZ e)
  refine hmem.mp ?_
  rcases hk with hk | hk
  · have h5 : ∀ j : Fin 5, M.x ⟨j.1, by omega⟩ ∈ A := by
      intro j; fin_cases j
      exacts [hx0, hx1, hx2, hx3, hx4]
    exact h5 ⟨k.1, hk⟩
  · have h6 : ∀ j : Fin 6, M.x ⟨11 + j.1, by omega⟩ ∈ A := by
      intro j; fin_cases j
      exacts [hr 0, hr 1, hr 2, hr 3, hr 4, hr 5]
    have hk' : k = ⟨11 + (k.1 - 11), by omega⟩ := Fin.ext (by simp; omega)
    rw [hk']
    exact h6 ⟨k.1 - 11, by omega⟩

/-! ## 3. Noether normalisation of `ℂ[Z]` -/

/-- Noether normalisation, integral form: two algebraically independent elements of `ℂ[Z]`
over whose polynomial algebra every `Z e` is integral. -/
theorem exists_integral_base_Z :
    ∃ y : Fin 2 → M.L, AlgebraicIndependent ℂ y ∧
      (∀ i, y i ∈ Algebra.adjoin ℂ (Set.range M.Z)) ∧
      ∀ e : Fin 6, IsIntegral (Algebra.adjoin ℂ (Set.range y)) (M.Z e) := by
  classical
  let f : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] M.L := MvPolynomial.aeval M.Z
  let I : Ideal (MvPolynomial (Fin 6) ℂ) := RingHom.ker f
  have hI : I ≠ ⊤ := RingHom.ker_ne_top _
  have hdim : ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ I) = 2 := by
    have h := M.hdimZ
    rw [← ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivRange (f : MvPolynomial (Fin 6) ℂ →+* M.L))] at h
    exact h
  obtain ⟨s, _, g0, hg0_inj, hg0_int⟩ := exists_integral_inj_algHom_of_quotient I hI
  have hs2 : s = 2 := by
    let : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin 6) ℂ ⧸ I) :=
      g0.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin 6) ℂ ⧸ I) :=
      ⟨hg0_int⟩
    have hdim_s : ringKrullDim (MvPolynomial (Fin s) ℂ) = 2 :=
      (ringKrullDim_eq_of_injective_isIntegral hg0_inj).trans hdim
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, zero_add, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hdim_s
    change (((s : ℕ) : ℕ∞) : WithBot ℕ∞) = (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) at hdim_s
    exact WithTop.coe_inj.mp (WithBot.coe_inj.mp hdim_s)
  subst hs2
  let kl : (MvPolynomial (Fin 6) ℂ ⧸ I) →ₐ[ℂ] M.L := Ideal.kerLiftAlg f
  have hkl : Function.Injective kl := Ideal.kerLiftAlg_injective f
  let h : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] M.L := kl.comp g0
  have hh : (MvPolynomial.aeval fun i => h (MvPolynomial.X i)) = h := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  refine ⟨fun i => h (MvPolynomial.X i), ?_, ?_, ?_⟩
  · unfold AlgebraicIndependent
    rw [hh]
    exact hkl.comp hg0_inj
  · intro i
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (g0 (MvPolynomial.X i))
    refine ⟨Q, ?_⟩
    change f Q = kl (g0 (MvPolynomial.X i))
    rw [← hQ]
    rfl
  · intro e
    set R₀ : Subalgebra ℂ M.L := Algebra.adjoin ℂ (Set.range fun i => h (MvPolynomial.X i))
    have hmem : ∀ q, (h : MvPolynomial (Fin 2) ℂ →+* M.L) q ∈ R₀ := by
      intro q
      change h q ∈ Algebra.adjoin ℂ (Set.range fun i => h (MvPolynomial.X i))
      rw [Algebra.adjoin_range_eq_range_aeval, hh]
      exact ⟨q, rfl⟩
    let φ : MvPolynomial (Fin 2) ℂ →+* R₀ :=
      (h : MvPolynomial (Fin 2) ℂ →+* M.L).codRestrict R₀ hmem
    obtain ⟨p, hp_mon, hp⟩ := hg0_int (Ideal.Quotient.mk I (MvPolynomial.X e))
    refine ⟨p.map φ, hp_mon.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hZe : M.Z e = kl (Ideal.Quotient.mk I (MvPolynomial.X e)) := by
      change M.Z e = f (MvPolynomial.X e)
      simp [f]
    have hcomp : (algebraMap R₀ M.L).comp φ = (kl : _ →+* M.L).comp g0.toRingHom := rfl
    rw [hcomp, hZe]
    have h3 := Polynomial.hom_eval₂ p g0.toRingHom (kl : _ →+* M.L)
      (Ideal.Quotient.mk I (MvPolynomial.X e))
    rw [hp, map_zero] at h3
    exact h3.symm

/-- A transcendence basis `y 0, y 1` of the squared-distance field: algebraically independent
elements of `ℂ(Z)` over which every `Z e` is algebraic. -/
theorem exists_transcendenceBasis_sqDistField :
    ∃ y : Fin 2 → M.L, AlgebraicIndependent ℂ y ∧
      (∀ i, y i ∈ sqDistField M) ∧
      ∀ e : Fin 6, IsAlgebraic (IntermediateField.adjoin ℂ (Set.range y)) (M.Z e) := by
  obtain ⟨y, hy, hyZ, hint⟩ := exists_integral_base_Z M
  refine ⟨y, hy, fun i => IntermediateField.algebra_adjoin_le_adjoin ℂ _ (hyZ i), fun e => ?_⟩
  exact IsAlgebraic.tower_top_of_subalgebra_le
    (B := (IntermediateField.adjoin ℂ (Set.range y)).toSubalgebra)
    (IntermediateField.algebra_adjoin_le_adjoin ℂ _) (hint e).isAlgebraic

/-! ## 4. Transcendence degree of `ℂ(x)` -/

/-- If the velocity coordinates are algebraic over the shape field, `trdeg ℂ(x) = 2`. -/
theorem trdeg_coreField_of_velocity
    (hvel : ∀ j : Fin 17, 5 ≤ j.val → j.val < 11 → IsAlgebraic (shapeField M) (M.x j)) :
    Algebra.trdeg ℂ M.coreField = 2 := by
  obtain ⟨y, hy, hyZ, hint⟩ := exists_integral_base_Z M
  set R₀ : Subalgebra ℂ M.L := Algebra.adjoin ℂ (Set.range y) with hR₀
  have hK : ∀ z ∈ sqDistField M, IsAlgebraic R₀ z := fun z hz =>
    isAlgebraic_of_mem_adjoin R₀ (by rintro _ ⟨e, rfl⟩; exact (hint e).isAlgebraic) hz
  have hshape : ∀ k, shapeIdx k → IsAlgebraic R₀ (M.x k) := fun k hk =>
    isAlgebraic_trans_intermediateField R₀ _ hK (shape_isAlgebraic_sqDistField M k hk)
  have hSF : ∀ z ∈ shapeField M, IsAlgebraic R₀ z := fun z hz =>
    isAlgebraic_of_mem_adjoin R₀ (by rintro _ ⟨k, hk, rfl⟩; exact hshape k hk) hz
  have hall : ∀ k, IsAlgebraic R₀ (M.x k) := by
    intro k
    by_cases hk : shapeIdx k
    · exact hshape k hk
    · refine isAlgebraic_trans_intermediateField R₀ _ hSF (hvel k ?_ ?_) <;>
        (unfold shapeIdx at hk; omega)
  have hcore : ∀ z ∈ M.coreField, IsAlgebraic R₀ z := fun z hz =>
    isAlgebraic_of_mem_adjoin R₀ (by rintro _ ⟨k, rfl⟩; exact hall k) hz
  have hyc : ∀ i, y i ∈ M.coreField := fun i =>
    (Algebra.adjoin_le (S := M.coreField.toSubalgebra)
      (by rintro _ ⟨e, rfl⟩; exact M.Z_mem_coreField e)) (hyZ i)
  let y' : Fin 2 → M.coreField := fun i => ⟨y i, hyc i⟩
  have hy' : AlgebraicIndependent ℂ y' :=
    AlgebraicIndependent.of_comp (M.coreField.val) (by exact hy)
  let R' : Subalgebra ℂ M.coreField := Algebra.adjoin ℂ (Set.range y')
  have hmap : R'.map M.coreField.val = R₀ := by
    rw [hR₀, AlgHom.map_adjoin, ← Set.range_comp]; rfl
  let f : R' →+* R₀ := (M.coreField.val : M.coreField →+* M.L).comp (algebraMap R' M.coreField)
    |>.codRestrict R₀ fun a => by rw [← hmap]; exact ⟨a.1, a.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [← hmap] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨⟨a, ha⟩, rfl⟩
  have hb : IsTranscendenceBasis ℂ y' := by
    refine hy'.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun z => ?_⟩
    exact IsAlgebraic.of_ringHom_of_comp_eq f (M.coreField.val : M.coreField →+* M.L)
      (hcore z.1 z.2) hf Subtype.val_injective (by ext a; rfl)
  rw [← hb.cardinalMk_eq_trdeg]
  simp

/-- The same for the core model: `M.core.L` is `ℂ(x)`. -/
theorem trdeg_core_of_velocity
    (hvel : ∀ j : Fin 17, 5 ≤ j.val → j.val < 11 → IsAlgebraic (shapeField M) (M.x j)) :
    Algebra.trdeg ℂ M.core.L = 2 :=
  trdeg_coreField_of_velocity M hvel

/-! ## 5. Divisorial places of a field of transcendence degree two -/

section Place
open Polynomial
variable {L : Type} [Field L] [Algebra ℂ L]

/-- In transcendence degree two, the unit part `T` of a divisorial place is one element. -/
theorem DivisorialPlace_T_singleton_of_trdeg (h2 : Algebra.trdeg ℂ L = 2)
    (P : DimTwoDivisor.DivisorialPlace ℂ L) : ∃ τ : L, P.T = {τ} := by
  have hfin : (insert P.g P.T).Finite := P.hT_fin.insert _
  have hcard : #(↥(insert P.g P.T)) = 2 := P.hbasis.cardinalMk_eq_trdeg.trans h2
  have hn : (insert P.g P.T).ncard = 2 := by
    have h3 : ((insert P.g P.T).ncard : Cardinal) = 2 := by
      rw [← hcard]; exact Set.cast_ncard hfin
    exact_mod_cast h3
  rw [Set.ncard_insert_of_notMem P.hg_notMem P.hT_fin] at hn
  exact Set.ncard_eq_one.mp (by omega)

/-- Elements of `ℂ(τ)` are quotients with nonvanishing denominator. -/
lemma exists_frac_of_mem_adjoin_simple {τ c : L} (hc : c ∈ IntermediateField.adjoin ℂ {τ}) :
    ∃ a b : ℂ[X], aeval τ b ≠ 0 ∧ c * aeval τ b = aeval τ a := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ c).mp hc
  by_cases hs : aeval τ s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

/-- **The residue field of a divisorial place with `T = {τ}` is algebraic over `ℂ(τ̄)`.**
`τ` is the image of a unit `t` of `O`, and every `x : O` satisfies, modulo the maximal ideal,
a polynomial relation `p(t, x) ∈ 𝔪` with `p ∈ ℂ[τ][X]` of positive degree in `X`. (Nonzero
elements of `ℂ[t]` are units of `O` by `hT_units`, so the relation is nontrivial in the residue
field.) -/
theorem DivisorialPlace_residue_isAlgebraic (P : DimTwoDivisor.DivisorialPlace ℂ L)
    {τ : L} (hT : P.T = {τ}) :
    ∃ t : P.O, algebraMap P.O L t = τ ∧ IsUnit t ∧
      ∀ x : P.O, ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧
        (∃ n, p.coeff n ≠ 0 ∧ 0 < n) ∧
        Polynomial.aeval x (p.map (Polynomial.aeval t).toRingHom) ∈
          IsLocalRing.maximalIdeal P.O := by
  classical
  have hinj : Function.Injective (algebraMap P.O L) := IsFractionRing.injective P.O L
  have hτT : τ ∈ P.T := by rw [hT]; rfl
  have hτ0 : τ ≠ 0 := fun h0 =>
    (P.hbasis.1.transcendental ⟨τ, Set.mem_insert_of_mem _ hτT⟩) (h0 ▸ isAlgebraic_zero)
  obtain ⟨t, ht_unit, ht⟩ :=
    P.hT_units τ (IntermediateField.subset_adjoin _ _ hτT) hτ0
  refine ⟨t, ht, ht_unit, fun x => ?_⟩
  have haev : ∀ q : ℂ[X], algebraMap P.O L (aeval t q) = aeval τ q := fun q => by
    rw [← ht, Polynomial.aeval_algebraMap_apply]
  obtain ⟨p, hp_mon, y, hy, hyp⟩ := P.hres_alg x
  set ξ : L := algebraMap P.O L x
  have hcoef : ∀ i, ∃ a b : ℂ[X], aeval τ b ≠ 0 ∧
      ((p.coeff i : IntermediateField.adjoin ℂ P.T) : L) * aeval τ b = aeval τ a := fun i =>
    exists_frac_of_mem_adjoin_simple (hT ▸ (p.coeff i).2)
  choose a b hb hab using hcoef
  set d := p.natDegree
  set s := Finset.range (d + 1)
  set B : ℂ[X] := ∏ j ∈ s, b j
  let cf : ℕ → ℂ[X] := fun i => a i * ∏ j ∈ s.erase i, b j
  let q : Polynomial (Polynomial ℂ) := ∑ i ∈ s, C (cf i) * X ^ i
  have hcf : ∀ i ∈ s, aeval τ (cf i) =
      ((p.coeff i : IntermediateField.adjoin ℂ P.T) : L) * aeval τ B := by
    intro i hi
    have hB : B = b i * ∏ j ∈ s.erase i, b j := (Finset.mul_prod_erase s b hi).symm
    simp only [cf]
    rw [hB, map_mul, map_mul, ← hab i]; ring
  have hd_pos : 0 < d := by
    by_contra h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon (by omega)
    rw [hp1, map_one] at hyp
    have : y = 1 := hinj (by rw [hyp, map_one])
    exact (IsLocalRing.mem_maximalIdeal _).mp hy (this ▸ isUnit_one)
  have hqd : q.coeff d = cf d := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [s]
  have hbne : ∀ j, b j ≠ 0 := fun j h0 => hb j (by rw [h0, map_zero])
  have hcfd : cf d ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hbne j)
    have h1 := hab d
    rw [h0, map_zero, show p.coeff d = 1 from hp_mon] at h1
    simp at h1
    exact hb d h1
  have hq0 : q ≠ 0 := fun h0 => hcfd (by rw [← hqd, h0, Polynomial.coeff_zero])
  refine ⟨q, hq0, ⟨d, hqd ▸ hcfd, hd_pos⟩, ?_⟩
  have hpe : aeval ξ p = ∑ i ∈ s, ((p.coeff i : IntermediateField.adjoin ℂ P.T) : L) * ξ ^ i := by
    rw [Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  have hqe : aeval x (q.map (aeval t).toRingHom) = ∑ i ∈ s, aeval t (cf i) * x ^ i := by
    simp [q, Polynomial.map_sum]
  have hval : aeval x (q.map (aeval t).toRingHom) = aeval t B * y := by
    apply hinj
    rw [map_mul, haev, hyp, hpe, hqe, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, haev, hcf i hi]
    ring
  rw [hval]
  exact Ideal.mul_mem_left _ _ hy

end Place

end DimTwoTrdeg
end Saari.EqualMass
