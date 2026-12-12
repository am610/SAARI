import Saari.EqualMassDimTwo.TangentFlowBox
import Saari.EqualMassDimTwo.Graphs

/-!
# Equal-Mass (`no_dim_two`): no complementary pole on a tangential divisor (`0 sorry`)

`saari_equal_mass.tex` Section 4.6 (`sec:d2-forced-tangency`) combined with the census of Section 4.11,
for a finite-shape tangential divisor in a flow box `FB : TangentFlowBox C F X`.

* `no_pole_of_others_regular`: if the four reciprocals outside a complementary pair are regular along
  the divisor, the partial potential `C = 1/r_e + 1/r_ē` is regular (constant total potential).
* `no_complementary_pole`: with limiting circular coordinates `P, M : Fin 4 → F` describing the
  vanishing edges, block counts `≥ 2` and `b₊ + b₋ ≥ 5` (curve image, Section 4.11), a pole of a
  complementary potential forces two adjacent zeros (Section 4.5) or one of the four census patterns
  `A`-`D` (Sections 4.12-4.17). The five local exclusions enter as the explicit hypotheses
  `hAdjacent`, `hA`, `hB`, `hC`, `hD`; they are NOT proved in this file.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section Order

variable {F : Type*} [Field F]

lemma orderTop_C_nonneg (c : F) : (0 : WithTop ℤ) ≤ (HahnSeries.C c : LaurentSeries F).orderTop := by
  rw [HahnSeries.C_apply]
  by_cases h : c = 0
  · rw [h, map_zero, HahnSeries.orderTop_zero]; exact le_top
  · rw [HahnSeries.orderTop_single h]; exact le_rfl

lemma orderTop_add_nonneg {x y : LaurentSeries F} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    0 ≤ (x + y).orderTop :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries F)
    (h : ∀ i ∈ s, 0 ≤ (f i).orderTop) : 0 ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact le_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderTop_add_nonneg (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

end Order

/-- The complementary edge (`{0,5}`, `{1,4}`, `{2,3}` in the `sqDistPair` numbering). -/
def compEdge (e : Fin 6) : Fin 6 := ⟨5 - e.1, by omega⟩

/-- `compEdge e` is the edge disjoint from `e`. -/
lemma compEdge_disjoint : ∀ e : Fin 6,
    (sqDistPair e).1 ≠ (sqDistPair (compEdge e)).1 ∧ (sqDistPair e).1 ≠ (sqDistPair (compEdge e)).2 ∧
    (sqDistPair e).2 ≠ (sqDistPair (compEdge e)).1 ∧ (sqDistPair e).2 ≠ (sqDistPair (compEdge e)).2 := by
  decide

lemma compEdge_ne : ∀ e : Fin 6, compEdge e ≠ e := by decide

lemma compEdge_compEdge : ∀ e : Fin 6, compEdge (compEdge e) = e := by decide

private lemma two_le_maskCount_code : ∀ (c : Fin 64) (e f : Fin 6), e ≠ f →
    maskOfCode c e = true → maskOfCode c f = true → 2 ≤ maskCount (maskOfCode c) := by
  decide +kernel

lemma two_le_maskCount {m : Fin 6 → Bool} {e f : Fin 6} (hef : e ≠ f) (he : m e = true)
    (hf : m f = true) : 2 ≤ maskCount m := by
  have heq : maskOfCode (codeOfMask m) = m := funext (maskOfCode_codeOfMask m)
  have h := two_le_maskCount_code (codeOfMask m) e f hef
  rw [heq] at h
  exact h he hf

/-- Section 4.12: an isolated nontrue triangle. -/
def PatternA (mP mM : Fin 6 → Bool) : Prop :=
  (maskCount mP = 3 ∧ IsTransMask mP ∧ maskCount mM = 0) ∨
  (maskCount mM = 3 ∧ IsTransMask mM ∧ maskCount mP = 0)

/-- Section 4.13: a triangle with one true coincidence. -/
def PatternB (mP mM : Fin 6 → Bool) : Prop :=
  (maskCount mP = 3 ∧ IsTransMask mP ∧ maskCount mM = 1 ∧ ∀ e, mM e = true → mP e = true) ∨
  (maskCount mM = 3 ∧ IsTransMask mM ∧ maskCount mP = 1 ∧ ∀ e, mP e = true → mM e = true)

/-- Sections 4.16-4.17: a nontrue triangle with an attached nontrue edge. -/
def PatternC (mP mM : Fin 6 → Bool) : Prop :=
  (maskCount mP = 3 ∧ IsTransMask mP ∧ maskCount mM = 1 ∧ ∀ e, mM e = true → mP e = false) ∨
  (maskCount mM = 3 ∧ IsTransMask mM ∧ maskCount mP = 1 ∧ ∀ e, mP e = true → mM e = false)

/-- Sections 4.14-4.15: a path of three nontrue zeros. -/
def PatternD (mP mM : Fin 6 → Bool) : Prop :=
  (maskCount mP = 2 ∧ IsTransMask mP ∧ maskCount mM = 1 ∧ ∀ e, mM e = true → mP e = false) ∨
  (maskCount mM = 2 ∧ IsTransMask mM ∧ maskCount mP = 1 ∧ ∀ e, mP e = true → mM e = false)

lemma censusPattern_imp (mP mM : Fin 6 → Bool) (h : CensusPattern mP mM) :
    PatternA mP mM ∨ PatternB mP mM ∨ PatternC mP mM ∨ PatternD mP mM := by
  unfold CensusPattern at h
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

section Main

variable {C L F : Type*} [Field C] [Field L] [Field F] [Algebra C L] [Algebra C F]
variable {X : Derivation C L L}

/-- **Regular partial potential** (Section 4.6, `sec:d2-forced-tangency`). If the potential is constant and the
four reciprocals outside the complementary pair `{e, ē}` are regular along the divisor, then
`1/r_e + 1/r_ē` is regular: one zero, or two complementary zeros, give no pole of any `C_j`. -/
theorem no_pole_of_others_regular (FB : TangentFlowBox C F X) (r : Fin 6 → L) (U : C)
    (hU : ∑ e, (r e)⁻¹ = algebraMap C L U) (e : Fin 6)
    (hreg : ∀ f, f ≠ e → f ≠ compEdge e → 0 ≤ (FB.emb (r f)⁻¹).orderTop) :
    0 ≤ (FB.emb ((r e)⁻¹ + (r (compEdge e))⁻¹)).orderTop := by
  have hmem : compEdge e ∈ (univ : Finset (Fin 6)).erase e :=
    mem_erase.mpr ⟨compEdge_ne e, mem_univ _⟩
  have hsplit : (r e)⁻¹ + (r (compEdge e))⁻¹ =
      algebraMap C L U - ∑ f ∈ ((univ : Finset (Fin 6)).erase e).erase (compEdge e), (r f)⁻¹ := by
    rw [← hU, ← Finset.add_sum_erase _ _ (mem_univ e), ← Finset.add_sum_erase _ _ hmem]
    ring
  rw [hsplit, map_sub, FB.emb_const, map_sum, sub_eq_add_neg]
  refine orderTop_add_nonneg (orderTop_C_nonneg _) ?_
  rw [HahnSeries.orderTop_neg]
  refine orderTop_sum_nonneg _ _ fun f hf => ?_
  have h1 : f ≠ compEdge e := (mem_erase.mp hf).1
  have h2 : f ≠ e := (mem_erase.mp (mem_erase.mp hf).2).1
  exact hreg f h2 h1

/-- **No tangential divisor of finite shape carries a pole of a complementary potential**
(Sections 4.6 and 4.11), conditional on the local exclusions.

`P, M` are the limiting circular coordinates of the four bodies in the flow box; edge `e` vanishes
(its reciprocal has a pole) iff `P` or `M` agree at its endpoints (`hzero`). `hP`, `hM`, `h5` are the
block-count conditions of Section 4.11 (nonzero inertia columns; curve as distance image).
Hypotheses `hAdjacent` (Section 4.5), `hA` (4.12), `hB` (4.13), `hC` (4.16-4.17), `hD` (4.14-4.15)
are the local exclusions for this divisor. -/
theorem no_complementary_pole [DecidableEq F] (FB : TangentFlowBox C F X) (r : Fin 6 → L) (U : C)
    (hU : ∑ e, (r e)⁻¹ = algebraMap C L U)
    (P M : Fin 4 → F)
    (hzero : ∀ e, (FB.emb (r e)⁻¹).orderTop < 0 ↔ (eqMask P e || eqMask M e) = true)
    (hP : 2 ≤ (univ.image P).card) (hM : 2 ≤ (univ.image M).card)
    (h5 : 5 ≤ (univ.image P).card + (univ.image M).card)
    (hAdjacent : maskCount (fun e => eqMask P e || eqMask M e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask P e || eqMask M e) = true ∧
        (eqMask P f || eqMask M f) = true) → False)
    (hA : PatternA (eqMask P) (eqMask M) → False)
    (hB : PatternB (eqMask P) (eqMask M) → False)
    (hC : PatternC (eqMask P) (eqMask M) → False)
    (hD : PatternD (eqMask P) (eqMask M) → False)
    (e : Fin 6) : 0 ≤ (FB.emb ((r e)⁻¹ + (r (compEdge e))⁻¹)).orderTop := by
  by_contra hneg
  rw [not_le] at hneg
  -- a zero outside the pair
  obtain ⟨f, hfe, hfc, hfz⟩ : ∃ f, f ≠ e ∧ f ≠ compEdge e ∧ (FB.emb (r f)⁻¹).orderTop < 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd (no_pole_of_others_regular FB r U hU e fun f h1 h2 => hcon f h1 h2)
      (not_le.mpr hneg)
  -- a zero inside the pair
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
  have zg := (hzero g).mp hgz
  have zf := (hzero f).mp hfz
  have h2 : 2 ≤ maskCount (fun e => eqMask P e || eqMask M e) :=
    two_le_maskCount (m := fun e => eqMask P e || eqMask M e) hfg.symm zg zf
  rcases Nat.lt_or_ge (maskCount (fun e => eqMask P e || eqMask M e)) 3 with h3 | h3
  · exact hAdjacent (by omega) ⟨g, f, hfg, hfgc, zg, zf⟩
  · rcases censusPattern_imp _ _ (census P M hP hM h5 h3) with h | h | h | h
    · exact hA h
    · exact hB h
    · exact hC h
    · exact hD h

end Main

end DimTwoTangent
end Saari.EqualMass
