import Saari.EqualMassDimTwo.TangentCountPlace
import Saari.EqualMassDimTwo.TangentSeriesVar

/-!
# Equal-Mass (`no_dim_two`, D2.7): closure of dimension two (`0 sorry`)

`no_dim_two_of_hyps` proves the exact statement `NoDimTwoStatement` of `Saari.EqualMassTheorem`
(restated here; that module is not imported) from four named hypotheses:

* `hno1` : the `no_dim_one` statement (input of `exists_dimTwoSurfaceModel`);
* `H3`   : `NoThreeOrMoreZeros κ` for every algebraically closed `κ ⊇ ℂ` (transverse places);
* `HFin` : `FiniteShapeLocalExclusions` (TeX 4.12-4.17 at the finite-shape tangential pole place);
* `HInf` : `InfiniteShapeLocalExclusions` (TeX 4.8-4.10 at the infinite-shape tangential pole place).

Everything else is discharged here: surface model, forced tangential pole place centred on a
curve of the distance image, the finite/infinite shape split, `hU`/`hzero`/`hP`/`hM`/`h5`,
`hAdjacent` (TeX 4.5, via `VarZ`), the census, `hmin`/`hcurve`/`hr0`/`hI`/`hgram` at infinite
shape, and the contradiction "pole of `C_j` at the place" versus "nonnegative `z`-order of
`emb C_j`" (`OrderClause`).

`HFin` and `HInf` are in PRODUCER form (the supplier may choose the flow box). The split
universal forms (`FinitePatternExclusion PatternA..D`, `InfiniteStarExclusion`,
`InfiniteFourAdjExclusion`: for EVERY flow box with the standard clauses) imply them, see
`finiteShapeLocalExclusions_of_patterns`, `infiniteShapeLocalExclusions_of_split`,
`no_dim_two_of_split`.

IMPORT NOTE (interface mismatch found here). `Saari.EqualMassDimTwo.TangentAdjacent` (finite stack) and
`Saari.EqualMassDimTwo.TangentInfiniteCompl/Adj` (infinite stack) both declare
`DimTwoTangent.adjacent_critical` and `DimTwoTangent.d_ofNat`, so `Saari.EqualMassDimTwo.TangentSeriesVar`
and `Saari.EqualMassDimTwo.TangentSeriesInfinite` cannot be imported together. This module imports the
finite stack and re-proves `no_complementary_pole_infinite'` (40 lines, same statement) as
`no_complementary_pole_infinite_adj` from `Saari.EqualMassDimTwo.TangentInfinite` alone.
-/

namespace Saari.EqualMass
namespace DimTwoClosure

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor DimTwoCount DimTwoIndep
  DimTwoBridge

universe u v

/-! ## Adapters -/

/-- The two complementary-edge conventions agree on the pair representatives
(`DimTwoTangent.compEdge` of the flow-box modules, `pairEdgeA/B` of the bridge). -/
lemma compEdge_pairEdgeA (j : Fin 3) : compEdge (pairEdgeA j) = pairEdgeB j := by
  fin_cases j <;> rfl

section Pole

variable {K : Type v} {L : Type u} {F : Type*} [Field K] [Field L] [Field F] [Algebra K L]
  [Algebra K F] {X : Derivation K L L}

/-- **Order = valuation at a pole.** If `P.g = f⁻¹` (so `f⁻¹` lies in the maximal ideal) and the
flow box computes the valuation of the place, then `emb f` has negative `z`-order. -/
theorem orderTop_neg_of_pole {P : DivisorialPlace K L} {FB : TangentFlowBox K F X}
    (hord : OrderClause P FB) {f : L} (hg : P.g = f⁻¹) (hf : f ≠ 0) :
    (FB.emb f).orderTop < 0 := by
  obtain ⟨y, hy, hyg⟩ := P.hg_mem
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, hg] at hyg
    exact inv_ne_zero hf hyg.symm
  obtain ⟨k, hk, hk'⟩ := hord y hy0
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hu : IsUnit y := IsDiscreteValuationRing.addVal_eq_zero_iff.mp (by simpa using hk)
    exact (IsLocalRing.mem_maximalIdeal y).mp hy hu
  have h1 : (FB.emb f).orderTop + ((k : ℤ) : WithTop ℤ) = 0 := by
    rw [← hk', ← HahnSeries.orderTop_mul, ← map_mul, hyg, hg, mul_inv_cancel₀ hf, map_one,
      HahnSeries.orderTop_one]
  by_contra hneg
  rw [not_lt] at hneg
  have hpos : (0 : WithTop ℤ) < ((k : ℤ) : WithTop ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero hk0
  have : (0 : WithTop ℤ) < (FB.emb f).orderTop + ((k : ℤ) : WithTop ℤ) :=
    lt_of_lt_of_le hpos (le_add_of_nonneg_left hneg)
  rw [h1] at this
  exact lt_irrefl _ this

end Pole

section InfiniteAdapter

variable {C L F : Type*} [Field C] [CharZero C] [Field L] [Field F] [Algebra C L] [Algebra C F]
  {X : Derivation C L L}

/-- Verbatim statement of `DimTwoTangent.no_complementary_pole_infinite'`
(`Saari.EqualMassDimTwo.TangentSeriesInfinite`), re-proved here because that module cannot be imported
together with the finite-shape series stack (duplicate names, see the header). -/
theorem no_complementary_pole_infinite_adj (FB : TangentFlowBox C F X) (r : Fin 6 → L)
    (hr0 : ∀ e, r e ≠ 0) (U : C) (hU : ∑ e, (r e)⁻¹ = algebraMap C L U)
    (I₀ : C) (hI : ∑ e, r e ^ 2 = algebraMap C L I₀)
    (hgram : gramExpr (fun e => r e ^ 2) = 0)
    (N : ℤ) (hN : N < 0) (hmin : ∀ e, N ≤ (FB.emb (r e)).order)
    (hcurve : ∃ e f, (FB.emb (r f)).coeff N ≠ 0 ∧
      FB.d ((FB.emb (r e)).coeff N / (FB.emb (r f)).coeff N) ≠ 0)
    (hStar' : (∃ v : Fin 4, ∀ e, (FB.emb (r e)).order = N ↔
      (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) →
      (∃ f g : Fin 6, f ≠ g ∧ f ≠ compEdge g ∧ 0 < (FB.emb (r f)).order ∧
        0 < (FB.emb (r g)).order) → False)
    (hFourAdj : ∀ f g : Fin 6, f ≠ g → f ≠ compEdge g → 0 < (FB.emb (r f)).order →
      0 < (FB.emb (r g)).order → (∀ e, e ≠ f → e ≠ g → (FB.emb (r e)).order = N) → False)
    (e : Fin 6) : 0 ≤ (FB.emb ((r e)⁻¹ + (r (compEdge e))⁻¹)).orderTop := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨f, hfe, hfc, hfz⟩ : ∃ f, f ≠ e ∧ f ≠ compEdge e ∧ (FB.emb (r f)⁻¹).orderTop < 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd (no_pole_of_others_regular FB r U hU e fun f h1 h2 => hcon f h1 h2)
      (not_le.mpr hneg)
  obtain ⟨g, hg, hgz⟩ : ∃ g, (g = e ∨ g = compEdge e) ∧ (FB.emb (r g)⁻¹).orderTop < 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon e (Or.inl rfl)
    have h2 := hcon (compEdge e) (Or.inr rfl)
    rw [map_add] at hneg
    exact absurd (orderTop_add_nonneg h1 h2) (not_le.mpr hneg)
  have hfg : f ≠ g := by rcases hg with rfl | rfl <;> assumption
  have hfgc : f ≠ compEdge g := by
    rcases hg with rfl | rfl
    · exact hfc
    · rw [compEdge_compEdge]; exact hfe
  have hpos : ∀ x : Fin 6, (FB.emb (r x)⁻¹).orderTop < 0 → 0 < (FB.emb (r x)).order := by
    intro x hx
    have hne : FB.emb (r x) ≠ 0 := (_root_.map_ne_zero FB.emb).mpr (hr0 x)
    rw [map_inv₀, ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hne),
      (order_inv_laurent hne).1] at hx
    have : -(FB.emb (r x)).order < 0 := by exact_mod_cast hx
    omega
  have hf0 := hpos f hfz
  have hg0 := hpos g hgz
  rcases infinite_shape_cases FB r hr0 I₀ hI hgram N hN hmin hcurve with hs | h4
  · exact hStar' hs ⟨f, g, hfg, hfgc, hf0, hg0⟩
  · refine hFourAdj f g hfg hfgc hf0 hg0 fun x hxf hxg => ?_
    have := mask_four (m := fun e => decide ((FB.emb (r e)).order = N)) hfg
      (decide_eq_false (by omega)) (decide_eq_false (by omega)) h4 x hxf hxg
    exact of_decide_eq_true this

end InfiniteAdapter

/-! ## The two shapes, for an arbitrary surface model -/

section Shapes

variable {N : DimTwoSurfaceModel} {F : Type*} [Field F] [Algebra ℂ F]

/-- **Finite shape** (TeX 4.6 + 4.11 + 4.5): at a place whose distance image is a curve, an
inertial flow-box model with the four census exclusions makes every complementary potential
regular. `hU`, `hzero`, `hP`, `hM`, `h5`, `hAdjacent` of `no_complementary_pole` are discharged. -/
theorem compPot_regular_finite [DecidableEq F] {P : DivisorialPlace ℂ N.L}
    (hcurve : HasDistanceCurve N P) (FB : TangentFlowBox ℂ F N.D) (hord : OrderClause P FB)
    (T : TangentInertialModel FB.toFlowCoeff FB.m) (hT : ∀ e, T.rr e = FB.emb (N.r e))
    (hA : PatternA (eqMask T.Pc) (eqMask T.Mc) → False)
    (hB : PatternB (eqMask T.Pc) (eqMask T.Mc) → False)
    (hC : PatternC (eqMask T.Pc) (eqMask T.Mc) → False)
    (hD : PatternD (eqMask T.Pc) (eqMask T.Mc) → False) (j : Fin 3) :
    0 ≤ (FB.emb (compPot N j)).orderTop := by
  have hU : ∑ e, ((N.r e)⁻¹)⁻¹ = algebraMap ℂ N.L (N.U0 : ℂ) := by
    simp only [inv_inv]; exact N.hr_sum
  have hzero : ∀ e, (FB.emb ((N.r e)⁻¹)⁻¹).orderTop < 0 ↔
      (eqMask T.Pc e || eqMask T.Mc e) = true := by
    intro e
    rw [inv_inv, ← hT]
    exact T.pole_iff e
  have h := no_complementary_pole FB (fun e => (N.r e)⁻¹) (N.U0 : ℂ) hU T.Pc T.Mc hzero
    T.two_le_card_image_Pc T.two_le_card_image_Mc (five_le_blocks hcurve FB hord T hT)
    (T.hAdjacent_of_varZ (varZ_of_distanceCurve hcurve FB hord T hT)) hA hB hC hD (pairEdgeA j)
  have e1 : compPot N j =
      ((N.r (pairEdgeA j))⁻¹)⁻¹ + ((N.r (compEdge (pairEdgeA j)))⁻¹)⁻¹ := by
    rw [inv_inv, inv_inv, compEdge_pairEdgeA]; rfl
  rw [e1]
  exact h

/-- **Infinite shape** (TeX 4.6-4.10): at a place whose distance image is a curve and where some
squared distance has a pole, the two exclusions `hStar'` (4.9-4.10) and `hFourAdj` (4.8) make every
complementary potential regular. `hr0`, `hU`, `hI`, `hgram`, `hmin`, `hcurve` of
`no_complementary_pole_infinite'` are discharged. -/
theorem compPot_regular_infinite {P : DivisorialPlace ℂ N.L}
    (hcurve : HasDistanceCurve N P)
    (hinf : ∃ e, ∀ y : P.O, algebraMap P.O N.L y ≠ N.Z e)
    (FB : TangentFlowBox ℂ F N.D) (hord : OrderClause P FB)
    (hloc : ∀ Nn : ℤ, Nn < 0 → (∀ e, Nn ≤ (FB.emb (N.r e)⁻¹).order) →
      (∃ e f, (FB.emb (N.r f)⁻¹).coeff Nn ≠ 0 ∧
        FB.d ((FB.emb (N.r e)⁻¹).coeff Nn / (FB.emb (N.r f)⁻¹).coeff Nn) ≠ 0) →
      ((∃ v : Fin 4, ∀ e, (FB.emb (N.r e)⁻¹).order = Nn ↔
          (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) →
        (∃ f g : Fin 6, f ≠ g ∧ f ≠ compEdge g ∧ 0 < (FB.emb (N.r f)⁻¹).order ∧
          0 < (FB.emb (N.r g)⁻¹).order) → False) ∧
      (∀ f g : Fin 6, f ≠ g → f ≠ compEdge g → 0 < (FB.emb (N.r f)⁻¹).order →
        0 < (FB.emb (N.r g)⁻¹).order →
        (∀ e, e ≠ f → e ≠ g → (FB.emb (N.r e)⁻¹).order = Nn) → False))
    (j : Fin 3) : 0 ≤ (FB.emb (compPot N j)).orderTop := by
  obtain ⟨hr0, hU, hI, hgram⟩ := infinite_model_hyps N
  obtain ⟨Nn, hN, hmin, hcv⟩ := infinite_curve hcurve hinf FB hord
  obtain ⟨hStar', hFourAdj⟩ := hloc Nn hN hmin hcv
  have h := no_complementary_pole_infinite_adj FB (fun e => (N.r e)⁻¹) hr0 (N.U0 : ℂ) hU 4 hI
    hgram Nn hN hmin hcv hStar' hFourAdj (pairEdgeA j)
  have e1 : compPot N j =
      ((N.r (pairEdgeA j))⁻¹)⁻¹ + ((N.r (compEdge (pairEdgeA j)))⁻¹)⁻¹ := by
    rw [inv_inv, inv_inv, compEdge_pairEdgeA]; rfl
  rw [e1]
  exact h

end Shapes

/-! ## The named hypotheses (interfaces for the local exclusions) -/

open scoped Classical in
/-- **`HFin` (producer form).** At every finite-shape tangential place of the core model whose
distance image is a curve there are a flow box computing the valuation (`OrderClause`) and an
inertial model on it (`rr = emb r`) whose limiting circular coordinates realise none of the four
census patterns `A` (TeX 4.12), `B` (4.13), `C` (4.16-4.17), `D` (4.14-4.15).
(`hAdjacent`, `h5`, `hzero`, `hP`, `hM` are NOT part of the hypothesis: they are proved.) -/
def FiniteShapeLocalExclusions : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (FB : TangentFlowBox ℂ F M.core.D)
      (T : TangentInertialModel FB.toFlowCoeff FB.m),
      OrderClause P FB ∧ (∀ e, T.rr e = FB.emb (M.core.r e)) ∧
      (PatternA (eqMask T.Pc) (eqMask T.Mc) → False) ∧
      (PatternB (eqMask T.Pc) (eqMask T.Mc) → False) ∧
      (PatternC (eqMask T.Pc) (eqMask T.Mc) → False) ∧
      (PatternD (eqMask T.Pc) (eqMask T.Mc) → False)

/-- **`HInf` (producer form).** At every infinite-shape tangential place of the core model whose
distance image is a curve there is a flow box computing the valuation for which, at the maximal
pole order `Nn` of the signed distances `d_e = (M.core.r e)⁻¹` (with `hmin`, `hcurve` given), the
star of three maximal poles with two adjacent zeros (`hStar'`, TeX 4.9-4.10) and four maximal poles
with two adjacent zeros (`hFourAdj`, TeX 4.8) are impossible. -/
def InfiniteShapeLocalExclusions : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∃ e, ∀ y : P.O, algebraMap P.O M.core.L y ≠ M.core.Z e) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (FB : TangentFlowBox ℂ F M.core.D),
      OrderClause P FB ∧
      ∀ Nn : ℤ, Nn < 0 → (∀ e, Nn ≤ (FB.emb (M.core.r e)⁻¹).order) →
        (∃ e f, (FB.emb (M.core.r f)⁻¹).coeff Nn ≠ 0 ∧
          FB.d ((FB.emb (M.core.r e)⁻¹).coeff Nn / (FB.emb (M.core.r f)⁻¹).coeff Nn) ≠ 0) →
        ((∃ v : Fin 4, ∀ e, (FB.emb (M.core.r e)⁻¹).order = Nn ↔
            (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) →
          (∃ f g : Fin 6, f ≠ g ∧ f ≠ compEdge g ∧ 0 < (FB.emb (M.core.r f)⁻¹).order ∧
            0 < (FB.emb (M.core.r g)⁻¹).order) → False) ∧
        (∀ f g : Fin 6, f ≠ g → f ≠ compEdge g → 0 < (FB.emb (M.core.r f)⁻¹).order →
          0 < (FB.emb (M.core.r g)⁻¹).order →
          (∀ e, e ≠ f → e ≠ g → (FB.emb (M.core.r e)⁻¹).order = Nn) → False)

/-! ### Split universal forms -/

open scoped Classical in
/-- **Universal form of one finite-shape pattern exclusion** (`Pat = PatternA .. PatternD`): for
EVERY flow box over `ℂ((ξ))` with the clauses of `exists_tangentInertialModel_count` and EVERY
inertial model on it. The facts `T.VarZ` and `h5` (proved for the real model) are supplied. -/
def FinitePatternExclusion (Pat : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop) : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) →
    ∀ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) → FB.ξ = HahnSeries.single 1 1 →
      OrderClause P FB → 0 ≤ FB.m →
      ∀ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) → T.U = (M.U0 : ℂ) → T.VarZ →
        5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card →
        Pat (eqMask T.Pc) (eqMask T.Mc) → False

open scoped Classical in
/-- A pattern exclusion valid for every abstract inertial model over `ℂ`, `ℂ((ξ))` with `VarZ`
gives the universal form. -/
theorem finitePatternExclusion_of_abstract
    {Pat : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop}
    (h : ∀ (P : FlowCoeff ℂ (LaurentSeries ℂ)) (m : ℤ) (T : TangentInertialModel P m),
      T.VarZ → Pat (eqMask T.Pc) (eqMask T.Mc) → False) :
    FinitePatternExclusion Pat :=
  fun _ _ _ _ _ FB _ _ _ _ T _ _ hvar _ hpat => h FB.toFlowCoeff FB.m T hvar hpat

/-- The four universal pattern exclusions give `HFin` (flow box of
`exists_tangentInertialModel_count`). -/
theorem finiteShapeLocalExclusions_of_patterns
    (hA : FinitePatternExclusion PatternA) (hB : FinitePatternExclusion PatternB)
    (hC : FinitePatternExclusion PatternC) (hD : FinitePatternExclusion PatternD) :
    FiniteShapeLocalExclusions := by
  classical
  intro M P hX hcurve hfin
  obtain ⟨FB, hd, hξ, -, hord, hm, T, hT, hTU, h5⟩ :=
    exists_tangentInertialModel_count M P hX hfin hcurve
  have hvar : T.VarZ := varZ_of_distanceCurve hcurve FB hord T hT
  have h5' : 5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card := by convert h5
  exact ⟨LaurentSeries ℂ, inferInstance, inferInstance, FB, T, hord, hT,
    hA M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5',
    hB M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5',
    hC M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5',
    hD M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5'⟩

/-- Common context of the universal infinite-shape exclusions: a flow box over `ℂ((ξ))` with the
clauses of `DimTwoSurfaceModel.exists_tangentFlowBox` at an infinite-shape tangential place on the
distance curve, and the maximal pole order `Nn` with `hmin`, `hcurve`. -/
def InfiniteContext (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L)
    (FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D) (Nn : ℤ) : Prop :=
  IsTangential P.O M.core.D ∧ HasDistanceCurve M.core P ∧
  (∃ e, ∀ y : P.O, algebraMap P.O M.core.L y ≠ M.core.Z e) ∧
  (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧
  OrderClause P FB ∧ Nn < 0 ∧ (∀ e, Nn ≤ (FB.emb (M.core.r e)⁻¹).order) ∧
  ∃ e f, (FB.emb (M.core.r f)⁻¹).coeff Nn ≠ 0 ∧
    FB.d ((FB.emb (M.core.r e)⁻¹).coeff Nn / (FB.emb (M.core.r f)⁻¹).coeff Nn) ≠ 0

/-- **Universal `hStar'`** (TeX 4.9-4.10) for every flow box in an `InfiniteContext`. -/
def InfiniteStarExclusion : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L)
    (FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D) (Nn : ℤ), InfiniteContext M P FB Nn →
    (∃ v : Fin 4, ∀ e, (FB.emb (M.core.r e)⁻¹).order = Nn ↔
      (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) →
    (∃ f g : Fin 6, f ≠ g ∧ f ≠ compEdge g ∧ 0 < (FB.emb (M.core.r f)⁻¹).order ∧
      0 < (FB.emb (M.core.r g)⁻¹).order) → False

/-- **Universal `hFourAdj`** (TeX 4.8) for every flow box in an `InfiniteContext`. -/
def InfiniteFourAdjExclusion : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L)
    (FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D) (Nn : ℤ), InfiniteContext M P FB Nn →
    ∀ f g : Fin 6, f ≠ g → f ≠ compEdge g → 0 < (FB.emb (M.core.r f)⁻¹).order →
      0 < (FB.emb (M.core.r g)⁻¹).order →
      (∀ e, e ≠ f → e ≠ g → (FB.emb (M.core.r e)⁻¹).order = Nn) → False

/-- The two universal infinite-shape exclusions give `HInf` (flow box of
`DimTwoSurfaceModel.exists_tangentFlowBox`, which exists at every tangential place). -/
theorem infiniteShapeLocalExclusions_of_split
    (hS : InfiniteStarExclusion) (hF : InfiniteFourAdjExclusion) :
    InfiniteShapeLocalExclusions := by
  intro M P hX hcurve hinf
  obtain ⟨FB, hd, hξ, -, hord⟩ := M.exists_tangentFlowBox P hX
  refine ⟨LaurentSeries ℂ, inferInstance, inferInstance, FB, hord, fun Nn hN hmin hcv => ?_⟩
  have hctx : InfiniteContext M P FB Nn := ⟨hX, hcurve, hinf, hd, hξ, hord, hN, hmin, hcv⟩
  exact ⟨hS M P FB Nn hctx, hF M P FB Nn hctx⟩

/-! ## The closure -/

/-- **Forced tangency contradicted, for one surface model**: given `H3` and the two local
hypotheses, no `DimTwoSurfaceModel` exists. -/
theorem false_of_surfaceModel (M : DimTwoSurfaceModel)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (HFin : FiniteShapeLocalExclusions) (HInf : InfiniteShapeLocalExclusions) : False := by
  classical
  obtain ⟨j, P, -, hPg, hpole, -, hT, hcurve⟩ := exists_tangential_pole_curve_place M H3
  have hC0 : compPot M.core j ≠ 0 := fun h0 => hpole 0 (by rw [map_zero, h0])
  by_cases hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e
  · obtain ⟨F, _, _, FB, T, hord, hTr, hA, hB, hC, hD⟩ := HFin M P hT hcurve hfin
    exact absurd (compPot_regular_finite hcurve FB hord T hTr hA hB hC hD j)
      (not_le.mpr (orderTop_neg_of_pole hord hPg hC0))
  · have hinf : ∃ e, ∀ y : P.O, algebraMap P.O M.core.L y ≠ M.core.Z e := by
      by_contra hcon
      exact hfin fun e => by
        by_contra he
        exact hcon ⟨e, fun y hy => he ⟨y, hy⟩⟩
    obtain ⟨F, _, _, FB, hord, hloc⟩ := HInf M P hT hcurve hinf
    exact absurd (compPot_regular_infinite hcurve hinf FB hord hloc j)
      (not_le.mpr (orderTop_neg_of_pole hord hPg hC0))

/-- **Closure of dimension two (`0 sorry`).** The exact `NoDimTwoStatement` of
`Saari.EqualMassTheorem` from the four named hypotheses `hno1`, `H3`, `HFin`, `HInf`. -/
theorem no_dim_two_of_hyps
    (hno1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (HFin : FiniteShapeLocalExclusions) (HInf : InfiniteShapeLocalExclusions) :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 2 → False := by
  intro a b z w hSol hcent hI hU hdim
  obtain ⟨M⟩ := exists_dimTwoSurfaceModel hno1 hSol hcent hI hU hdim
  exact false_of_surfaceModel M H3 HFin HInf

/-- `no_dim_two_of_hyps` with the six split universal local exclusions. -/
theorem no_dim_two_of_split
    (hno1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (hA : FinitePatternExclusion PatternA) (hB : FinitePatternExclusion PatternB)
    (hC : FinitePatternExclusion PatternC) (hD : FinitePatternExclusion PatternD)
    (hS : InfiniteStarExclusion) (hF : InfiniteFourAdjExclusion) :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 2 → False :=
  no_dim_two_of_hyps hno1 H3 (finiteShapeLocalExclusions_of_patterns hA hB hC hD)
    (infiniteShapeLocalExclusions_of_split hS hF)

end DimTwoClosure
end Saari.EqualMass
