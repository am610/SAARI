import Saari.EqualMassDimTwo.Bridge
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Equal-Mass (`no_dim_two`, D2.2): not all complementary potentials are constant

For a `DimTwoSurfaceModel` the squared-distance algebra `ℂ[Z]` has Krull dimension two, hence
(Noether normalization) contains two algebraically independent elements. If all three
complementary potentials `C_j = r_a + r_b` were constant, every `Z e` would be algebraic over
`ℂ[s₁, s₂]` (`s_j = p_j + q_j`), so `s₁, s₂` would be algebraically independent, which is the
`hind` hypothesis of `DimTwoQuadric.quadric_obstruction`. The constants are positive reals on
the physical arc, hence nonzero. Conclusion (TeX 4.6): some `C_j` is not constant, i.e. is
transcendental over `ℂ`.
-/

open scoped BigOperators
open Cardinal

namespace Saari.EqualMass
namespace DimTwoIndep

open DimTwoBridge DimTwoSurface

/-! ## 1. Generic algebra -/

section Exchange
variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- Exchange: two algebraically independent elements, each algebraic over `k[x 0, x 1]`,
force `x 0, x 1` to be algebraically independent. -/
theorem algebraicIndependent_of_isAlgebraic_adjoin (x y : Fin 2 → L)
    (hy : AlgebraicIndependent k y)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin k (Set.range x)) (y i)) :
    AlgebraicIndependent k x := by
  classical
  let R₀ : Subalgebra k L := Algebra.adjoin k (Set.range x)
  let E : Subalgebra R₀ L := Algebra.adjoin R₀ (Set.range y)
  have hEalg : Algebra.IsAlgebraic R₀ E := by
    refine (Subalgebra.isAlgebraic_iff E).mp (Algebra.isAlgebraic_adjoin_iff.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact halg i
  have h0 : Algebra.trdeg R₀ E = 0 := trdeg_eq_zero
  have hadd : Algebra.trdeg k R₀ + Algebra.trdeg R₀ E = Algebra.trdeg k E :=
    trdeg_add_eq k R₀ (A := E)
  let y' : Fin 2 → E := fun i => ⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hy' : AlgebraicIndependent k y' := by
    refine AlgebraicIndependent.of_comp ((E.val).restrictScalars k) ?_
    exact hy
  have h2 : #(Fin 2) ≤ Algebra.trdeg k R₀ := by
    have := hy'.cardinalMk_le_trdeg
    rw [← hadd, h0, add_zero] at this
    exact this
  let x' : Fin 2 → R₀ := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hx'range : Set.range x' = ((↑) : R₀ → L) ⁻¹' (Set.range x) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have htop : Algebra.adjoin k (Set.range x') = ⊤ := by
    rw [hx'range]; exact Algebra.adjoin_adjoin_coe_preimage
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x')) R₀ :=
    ⟨fun a => isAlgebraic_algebraMap
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin k (Set.range x'))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := k) x' h2
  exact hb.1.map' (f := R₀.val) Subtype.val_injective

end Exchange

/-- A root of a monic quadratic with coefficients in `R` is algebraic over `R`. -/
theorem isAlgebraic_of_quadratic {R A : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] (z : A) (b c : R)
    (h : z ^ 2 - algebraMap R A b * z + algebraMap R A c = 0) : IsAlgebraic R z := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c, ?_, ?_⟩
  · intro h0
    have := congrArg (fun P : Polynomial R => P.coeff 2) h0
    simp at this
  · simpa using h

section K2
open Polynomial DimTwoQuadric
variable {L : Type*} [Field L] [Algebra ℂ L]

/-- `ℂ[U][V] → ℂ[X₀, X₁]`. -/
noncomputable def k2ToMv : K2 →+* MvPolynomial (Fin 2) ℂ :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

/-- `ℂ[X₀, X₁] → ℂ[U][V]`. -/
noncomputable def mvToK2 : MvPolynomial (Fin 2) ℂ →+* K2 :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X, X]

lemma mvToK2_comp_k2ToMv : mvToK2.comp k2ToMv = RingHom.id K2 := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro z
      simp [mvToK2, k2ToMv]
    · simp [mvToK2, k2ToMv]
  · simp [mvToK2, k2ToMv]

lemma k2ToMv_injective : Function.Injective k2ToMv := by
  apply Function.LeftInverse.injective (g := mvToK2)
  intro z
  have h := congrArg (fun f : K2 →+* K2 => f z) mvToK2_comp_k2ToMv
  simpa using h

lemma aeval_comp_k2ToMv (x y : L) :
    ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L) :
        MvPolynomial (Fin 2) ℂ →+* L).comp k2ToMv =
      eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro z
      simp [k2ToMv]
    · simp [k2ToMv]
  · simp [k2ToMv]

/-- Algebraic independence of `(x, y)` in the `MvPolynomial (Fin 2)` sense gives the
injectivity hypothesis `hind` of `quadric_obstruction` (before the constant shift). -/
theorem injective_eval₂RingHom_of_algebraicIndependent (x y : L)
    (h : AlgebraicIndependent ℂ ![x, y]) :
    Function.Injective (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y) := by
  rw [← aeval_comp_k2ToMv x y, RingHom.coe_comp]
  exact Function.Injective.comp h k2ToMv_injective

end K2

/-- An element of a field extension of `ℂ` which is algebraic over `ℂ` is a constant. -/
theorem exists_eq_algebraMap_of_isAlgebraic {L : Type*} [Field L] [Algebra ℂ L] {a : L}
    (ha : IsAlgebraic ℂ a) : ∃ d : ℂ, a = algebraMap ℂ L d := by
  have hint : IsIntegral ℂ a := ha.isIntegral
  have hdeg : (minpoly ℂ a).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
  obtain ⟨d, hd⟩ := minpoly.mem_range_of_degree_eq_one ℂ a hdeg
  exact ⟨d, hd.symm⟩

/-! ## 2. The surface model -/

variable (M : DimTwoSurfaceModel)

/-- The complementary potentials `C_j = 1/r_j + 1/b_j` (in reciprocal coordinates
`M.r`), for the pairs `{0,5}`, `{1,4}`, `{2,3}`. -/
def compPot (j : Fin 3) : M.L := M.r (pairEdgeA j) + M.r (pairEdgeB j)

lemma compPot_eq_inv (j : Fin 3) : compPot M j = (compP M j)⁻¹ + (compQ M j)⁻¹ := by
  simp [compPot, compP, compQ]

/-- The pair sums `s_j = p_j + q_j`. -/
def compS (j : Fin 3) : M.L := compP M j + compQ M j

/-- On the physical arc the reciprocal coordinate of an edge is the inverse distance. -/
lemma jetCurveCC_recip (t : ℝ) (e : Fin 6) :
    jetCurveCC M.z_s M.w_s t (jetEdgeRecipIdx e) =
      (((distEdge (M.z_s t) e)⁻¹ : ℝ) : ℂ) := by
  have h1 := aeval_jetRecip' (M.z_s t) (M.w_s t) (sqDistPair_fst_ne_snd e)
  unfold jetRecip at h1
  rw [MvPolynomial.aeval_X] at h1
  unfold jetCurveCC jetCurveC jetEdgeRecipIdx
  rw [h1]
  rfl

/-- **Positivity of a constant complementary potential.** If `C_j` is a constant `d`,
then `d` is a positive real (evaluate on the physical arc). -/
theorem compPot_const_pos (j : Fin 3) (d : ℂ)
    (h : compPot M j = algebraMap ℂ M.L d) : ∃ ρ : ℝ, 0 < ρ ∧ d = (ρ : ℂ) := by
  have h0 : MvPolynomial.aeval M.x
      (MvPolynomial.X (jetEdgeRecipIdx (pairEdgeA j)) +
        MvPolynomial.X (jetEdgeRecipIdx (pairEdgeB j)) - MvPolynomial.C d :
          MvPolynomial (Fin 17) ℂ) = 0 := by
    rw [map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      ← M.hr_def, ← M.hr_def]
    exact sub_eq_zero.mpr h
  let t := (M.a_s + M.b_s) / 2
  have ht : t ∈ Set.Ioo M.a_s M.b_s := by
    have := M.hab_s
    constructor <;> dsimp only [t] <;> linarith
  have h1 := (M.haeval_zero_iff _).mp h0 t ht
  rw [map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    jetCurveCC_recip, jetCurveCC_recip] at h1
  have hpos : ∀ e : Fin 6, 0 < (distEdge (M.z_s t) e)⁻¹ := by
    intro e
    have hne : M.z_s t (sqDistPair e).1 ≠ M.z_s t (sqDistPair e).2 :=
      (M.hSol_s.collisionFree t ht).ne (sqDistPair_fst_ne_snd e)
    exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  refine ⟨(distEdge (M.z_s t) (pairEdgeA j))⁻¹ + (distEdge (M.z_s t) (pairEdgeB j))⁻¹,
    add_pos (hpos _) (hpos _), ?_⟩
  have h2 := sub_eq_zero.mp h1
  rw [Complex.ofReal_add]
  simpa using h2.symm

theorem compPot_const_ne_zero (j : Fin 3) (d : ℂ)
    (h : compPot M j = algebraMap ℂ M.L d) : d ≠ 0 := by
  obtain ⟨ρ, hρ, rfl⟩ := compPot_const_pos M j d h
  exact Complex.ofReal_ne_zero.mpr hρ.ne'

set_option linter.style.haveILetI false in
/-- **Transcendence degree two.** The squared-distance algebra `ℂ[Z]` of a dimension-two
surface model contains two algebraically independent elements (Noether normalization and
`hdimZ`). -/
theorem exists_algebraicIndependent_Z :
    ∃ y : Fin 2 → M.L, AlgebraicIndependent ℂ y ∧
      ∀ i, y i ∈ Algebra.adjoin ℂ (Set.range M.Z) := by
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
    letI : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin 6) ℂ ⧸ I) :=
      g0.toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin 6) ℂ ⧸ I) :=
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
  refine ⟨fun i => h (MvPolynomial.X i), ?_, ?_⟩
  · have hh : (MvPolynomial.aeval fun i => h (MvPolynomial.X i)) = h := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    unfold AlgebraicIndependent
    rw [hh]
    exact hkl.comp hg0_inj
  · intro i
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (g0 (MvPolynomial.X i))
    refine ⟨Q, ?_⟩
    change f Q = kl (g0 (MvPolynomial.X i))
    rw [← hQ]
    rfl

section Const

variable (c : Fin 3 → ℂ)

/-- With all `C_j` constant, every element of `ℂ[Z]` is algebraic over `ℂ[s₁, s₂]`. -/
theorem isAlgebraic_adjoin_compS_of_const
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j))
    {a : M.L} (ha : a ∈ Algebra.adjoin ℂ (Set.range M.Z)) :
    IsAlgebraic (Algebra.adjoin ℂ (Set.range ![compS M 1, compS M 2])) a := by
  classical
  set T : Set M.L := Set.range ![compS M 1, compS M 2] with hT
  set S3 : Set M.L := Set.range (compS M) with hS3
  set PQ : Set M.L := Set.range (compP M) ∪ Set.range (compQ M) with hPQ
  -- (i) `s₀` is quadratic over `ℂ[s₁, s₂]`.
  have hsum := sum_comp_sq M
  rw [Fin.sum_univ_three] at hsum
  have h1T : compS M 1 ∈ Algebra.adjoin ℂ T :=
    Algebra.subset_adjoin ⟨0, rfl⟩
  have h2T : compS M 2 ∈ Algebra.adjoin ℂ T :=
    Algebra.subset_adjoin ⟨1, rfl⟩
  have hs0 : IsAlgebraic (Algebra.adjoin ℂ T) (compS M 0) := by
    let s1 : Algebra.adjoin ℂ T := ⟨compS M 1, h1T⟩
    let s2 : Algebra.adjoin ℂ T := ⟨compS M 2, h2T⟩
    refine isAlgebraic_of_quadratic (compS M 0)
      (algebraMap ℂ (Algebra.adjoin ℂ T) (2 * c 0))
      (s1 ^ 2 - algebraMap ℂ (Algebra.adjoin ℂ T) (2 * c 1) * s1 +
        (s2 ^ 2 - algebraMap ℂ (Algebra.adjoin ℂ T) (2 * c 2) * s2) - 4) ?_
    have e1 : algebraMap (Algebra.adjoin ℂ T) M.L s1 = compS M 1 := rfl
    have e2 : algebraMap (Algebra.adjoin ℂ T) M.L s2 = compS M 2 := rfl
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, e1, e2,
      ← IsScalarTower.algebraMap_apply ℂ (Algebra.adjoin ℂ T) M.L]
    unfold compS
    linear_combination hsum + 2 * hconst 0 + 2 * hconst 1 + 2 * hconst 2
  -- (ii) every `s_j` is algebraic over `ℂ[s₁, s₂]`.
  have hS3T : ∀ z ∈ S3 \ T, IsAlgebraic (Algebra.adjoin ℂ T) z := by
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    fin_cases j
    · exact hs0
    · exact absurd (⟨0, rfl⟩ : compS M 1 ∈ T) hj
    · exact absurd (⟨1, rfl⟩ : compS M 2 ∈ T) hj
  -- (iii) every `p_j`, `q_j` is quadratic over `ℂ[s₀, s₁, s₂]`.
  have hPQS3 : ∀ z ∈ PQ \ S3, IsAlgebraic (Algebra.adjoin ℂ S3) z := by
    rintro z ⟨hz, -⟩
    have key : ∀ j, ∀ w : M.L, (w = compP M j ∨ w = compQ M j) →
        IsAlgebraic (Algebra.adjoin ℂ S3) w := by
      intro j w hw
      have hjS : compS M j ∈ Algebra.adjoin ℂ S3 := Algebra.subset_adjoin ⟨j, rfl⟩
      let sj : Algebra.adjoin ℂ S3 := ⟨compS M j, hjS⟩
      refine isAlgebraic_of_quadratic w sj
        (algebraMap ℂ (Algebra.adjoin ℂ S3) (c j) * sj) ?_
      have e1 : algebraMap (Algebra.adjoin ℂ S3) M.L sj = compS M j := rfl
      simp only [map_mul, e1, ← IsScalarTower.algebraMap_apply ℂ (Algebra.adjoin ℂ S3) M.L]
      unfold compS
      rcases hw with rfl | rfl
      · linear_combination -hconst j
      · linear_combination -hconst j
    rcases hz with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact key j _ (Or.inl rfl)
    · exact key j _ (Or.inr rfl)
  -- (iv) `ℂ[Z] ⊆ ℂ[p, q]`.
  have hZPQ : Algebra.adjoin ℂ (Set.range M.Z) ≤ Algebra.adjoin ℂ PQ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨e, rfl⟩
    have hP : ∀ j, M.Z (pairEdgeA j) ∈ Algebra.adjoin ℂ PQ := fun j => by
      rw [← compP_sq M j]
      exact pow_mem (Algebra.subset_adjoin (show compP M j ∈ PQ from Or.inl ⟨j, rfl⟩)) 2
    have hQ : ∀ j, M.Z (pairEdgeB j) ∈ Algebra.adjoin ℂ PQ := fun j => by
      rw [← compQ_sq M j]
      exact pow_mem (Algebra.subset_adjoin (show compQ M j ∈ PQ from Or.inr ⟨j, rfl⟩)) 2
    fin_cases e
    · exact hP 0
    · exact hP 1
    · exact hP 2
    · exact hQ 2
    · exact hQ 1
    · exact hQ 0
  have haPQ : IsAlgebraic (Algebra.adjoin ℂ PQ) a :=
    isAlgebraic_algebraMap (⟨a, hZPQ ha⟩ : Algebra.adjoin ℂ PQ)
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hS3T
    (IsAlgebraic.adjoin_of_forall_isAlgebraic hPQS3 haPQ)

/-- With all `C_j` constant, the pair sums `s₁, s₂` are algebraically independent. -/
theorem algebraicIndependent_compS_of_const
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j)) :
    AlgebraicIndependent ℂ ![compS M 1, compS M 2] := by
  obtain ⟨y, hy, hyZ⟩ := exists_algebraicIndependent_Z M
  exact algebraicIndependent_of_isAlgebraic_adjoin _ y hy
    fun i => isAlgebraic_adjoin_compS_of_const M c hconst (hyZ i)

/-- The `hind` hypothesis of `DimTwoQuadric.quadric_obstruction`, from `hdimZ`. -/
theorem hind_of_const
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j)) :
    Function.Injective
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (algebraMap ℂ M.L)
          (compP M 1 + compQ M 1 - algebraMap ℂ M.L (c 1)))
        (compP M 2 + compQ M 2 - algebraMap ℂ M.L (c 2))) :=
  injective_eval₂RingHom_sub _ _ _ _
    (injective_eval₂RingHom_of_algebraicIndependent _ _
      (algebraicIndependent_compS_of_const M c hconst))

/-- **Forced tangency, pair form.** The three complementary pairs of a dimension-two
surface model cannot all satisfy `p_j q_j = c_j (p_j + q_j)` with `c₀ ≠ 0`. -/
theorem false_of_const_comp (hc0 : c 0 ≠ 0)
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j)) : False :=
  false_of_const_comp_of_indep M c hc0 hconst (hind_of_const M c hconst)

end Const

/-- **Forced tangency (TeX 4.6), constant form.** In a dimension-two surface model the
three complementary potentials `C_j = M.r a_j + M.r b_j` are not all constants. -/
theorem not_forall_compPot_const :
    ¬ ∀ j : Fin 3, ∃ d : ℂ, compPot M j = algebraMap ℂ M.L d := by
  intro hall
  choose d hd using hall
  have hd0 : ∀ j, d j ≠ 0 := fun j => compPot_const_ne_zero M j (d j) (hd j)
  refine false_of_const_comp M (fun j => (d j)⁻¹) (inv_ne_zero (hd0 0)) ?_
  intro j
  have hc : algebraMap ℂ M.L ((d j)⁻¹) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ M.L).injective).mpr (inv_ne_zero (hd0 j))
  refine (pair_mul_eq_iff_inv_add (compP_ne_zero M j) (compQ_ne_zero M j) hc).mpr ?_
  rw [← compPot_eq_inv, hd j]
  simp

/-- Some complementary potential differs from every constant. -/
theorem exists_compPot_nonconst :
    ∃ j : Fin 3, ∀ d : ℂ, compPot M j ≠ algebraMap ℂ M.L d := by
  by_contra h
  refine not_forall_compPot_const M fun j => ?_
  by_contra hj
  exact h ⟨j, fun d hd => hj ⟨d, hd⟩⟩

/-- **Forced tangency (TeX 4.6), transcendental form.** Some complementary potential
`C_j` of a dimension-two surface model is transcendental over `ℂ`; this is the function
whose divisorial pole the divisor argument selects. -/
theorem exists_compPot_transcendental :
    ∃ j : Fin 3, Transcendental ℂ (compPot M j) := by
  obtain ⟨j, hj⟩ := exists_compPot_nonconst M
  refine ⟨j, fun halg => ?_⟩
  obtain ⟨d, hd⟩ := exists_eq_algebraMap_of_isAlgebraic halg
  exact hj d hd

end DimTwoIndep
end Saari.EqualMass
