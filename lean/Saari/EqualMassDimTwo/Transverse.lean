import Saari.EqualMassDimOne.Normalize

/-!
# Equal-Mass (`d = 2`), D2.4: complementary potentials are regular at transverse divisors

Source: `saari_equal_mass.tex` Sections 4.1 and 4.6 (transverse part).

Input interface: a `LaurentPhaseArc κ` (the formal arc a transverse height-one divisor produces,
`κ` the coefficient field of the divisor) and the explicit hypothesis `NoThreeOrMoreZeros κ`
(exactly the conclusion of `FiniteInertialLaurentModel.no_three_or_more_zeros_of_links`).

Exports (namespace `Saari.EqualMass`):
- `NoThreeOrMoreZeros κ`: the named hypothesis.
- `complEdge`: complementary edge `e ↦ 5 - e` of `K₄`.
- `LaurentPhaseArc.finite_time_of_finite_shape`: finite shape forces `m ≥ 0` (the `m < 0` virial
  exclusion; it is the content of `LaurentPhaseArc.exists_finiteInertialModel`).
- `LaurentPhaseArc.lt_three_zeros_of_finite_shape`.
- `LaurentPhaseArc.transverse_complementary_potentials_regular` (main theorem) and its
  `complEdge` form `transverse_complEdge_potential_regular`.
- `LaurentPhaseArc.transverse_zero_pattern` (`[IsAlgClosed κ]`): either no distance vanishes, or
  exactly one complementary pair vanishes, to equal order `k ≥ 1`, with time order `m + 1 = 2 k`
  and limit `-16 / (3 β ^ 4)` of the pair potential.
- `transverse_potential_regular_of_embedding`: transport along a ring hom into the Laurent field.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-- The explicit hypothesis of D2.4: no finite inertial Laurent model over `κ` has three or more
vanishing distances. This is the conclusion of
`FiniteInertialLaurentModel.no_three_or_more_zeros_of_links` (`Saari.EqualMassDimOne.TriangleNoDimOneCondCore`). -/
def NoThreeOrMoreZeros (κ : Type*) [Field κ] [CharZero κ] [Algebra ℂ κ] : Prop :=
  ∀ M : FiniteInertialLaurentModel κ, (∀ e, 0 ≤ (M.d e).order) →
    3 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order)) → False

/-- Complementary edge of `K₄` in the `sqDistPair` enumeration: `{0,5}`, `{1,4}`, `{2,3}`. -/
def complEdge (e : Fin 6) : Fin 6 := ⟨5 - e.1, by omega⟩

lemma complEdge_complEdge (e : Fin 6) : complEdge (complEdge e) = e := by
  revert e; decide

/-- Combinatorics of the `S₄` action on edges: complementary pairs go to complementary pairs and
the other four edges cover the rest. -/
private lemma perm_edge_cover_aux : ∀ a b c d : Fin 4, ∀ f : Fin 6,
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
    (edgeOfPair c d = complEdge (edgeOfPair a b) ∧
    ((f ≠ edgeOfPair a b ∧ f ≠ complEdge (edgeOfPair a b)) →
      (f = edgeOfPair a c ∨ f = edgeOfPair a d ∨ f = edgeOfPair b c ∨ f = edgeOfPair b d))) := by
  decide

private lemma perm_edge_cover (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    edgeOfPair c d = complEdge (edgeOfPair a b) ∧
    ∀ f : Fin 6, f ≠ edgeOfPair a b → f ≠ complEdge (edgeOfPair a b) →
      f = edgeOfPair a c ∨ f = edgeOfPair a d ∨ f = edgeOfPair b c ∨ f = edgeOfPair b d :=
  ⟨(perm_edge_cover_aux a b c d 0 ⟨hab, hac, had, hbc, hbd, hcd⟩).1, fun f h1 h2 =>
    (perm_edge_cover_aux a b c d f ⟨hab, hac, had, hbc, hbd, hcd⟩).2 ⟨h1, h2⟩⟩

namespace LaurentPhaseArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (A : LaurentPhaseArc κ)

/-- Shape dichotomy on an arc: finite shape or shape infinity. -/
lemma finite_shape_or_infinite :
    (∀ e : Fin 6, 0 ≤ (A.d e).order) ∨ ∃ e : Fin 6, (A.d e).order < 0 := by
  by_cases hfin : ∀ e : Fin 6, 0 ≤ (A.d e).order
  · exact Or.inl hfin
  · right
    by_contra hall
    exact hfin fun e => by
      by_contra hlt
      exact hall ⟨e, by omega⟩

/-- **The `m < 0` virial exclusion** (`saari_equal_mass.tex` Section `sec:d2-forced-tangency`): at finite shape the time
differential `dt/dz = τ_inv⁻¹` is a nonzero power series, so `m = ord (dt/dz) ≥ 0`. -/
theorem finite_time_of_finite_shape (hfin : ∀ e : Fin 6, 0 ≤ (A.d e).order) :
    (∃ g : PowerSeries κ, g ≠ 0 ∧ HahnSeries.ofPowerSeries ℤ κ g = A.τ_inv⁻¹) ∧
    0 ≤ (A.τ_inv⁻¹).order ∧ A.τ_inv.order ≤ 0 := by
  have hfinZ : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop := A.finite_shape_iff_order_d_nonneg.mpr hfin
  obtain ⟨M, -, -, hdt, -, -, -⟩ := A.exists_finiteInertialModel hfinZ
  have hinv_ne : A.τ_inv⁻¹ ≠ 0 := inv_ne_zero A.hτ_ne
  have hnn : 0 ≤ (A.τ_inv⁻¹).order := by
    have h : ((0 : ℤ) : WithTop ℤ) ≤ (A.τ_inv⁻¹).orderTop :=
      (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨M.dt_dz, hdt.symm⟩
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne, WithTop.coe_le_coe] at h
  refine ⟨⟨M.dt_dz, M.hdt_ne, hdt⟩, hnn, ?_⟩
  have h := (order_inv_laurent A.hτ_ne).1
  omega

/-- At finite shape fewer than three distances vanish, given `NoThreeOrMoreZeros κ`. -/
theorem lt_three_zeros_of_finite_shape (H3 : NoThreeOrMoreZeros κ)
    (hfin : ∀ e : Fin 6, 0 ≤ (A.d e).order) :
    maskCount (fun e : Fin 6 => decide (1 ≤ (A.d e).order)) < 3 := by
  by_contra hge
  have hfinZ : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop := A.finite_shape_iff_order_d_nonneg.mpr hfin
  obtain ⟨M, -, -, -, -, -, hd⟩ := A.exists_finiteInertialModel hfinZ
  exact H3 M (by rw [hd]; exact hfin) (by rw [hd]; omega)

/-- **D2.4 main theorem** (`saari_equal_mass.tex` Section `sec:d2-forced-tangency`): on the Laurent arc of a transverse
divisor, every complementary potential `C_j = 1/r_j + 1/b_j` (here `A.r e + A.r (5 - e)`, `A.r`
being the reciprocal distances) is regular. Finite shape: fewer than three zeros, then no zero or
one complementary pair. Shape infinity: no distance vanishes. -/
theorem transverse_complementary_potentials_regular (H3 : NoThreeOrMoreZeros κ) :
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 0 + A.r 5).orderTop) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 1 + A.r 4).orderTop) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 2 + A.r 3).orderTop) := by
  rcases A.finite_shape_or_infinite with hfin | hinf
  · exact A.complementary_potentials_holomorphic_of_lt_three_zeros hfin
      (A.lt_three_zeros_of_finite_shape H3 hfin)
  · obtain ⟨-, hr_nn⟩ := A.no_distance_zeros_at_shape_infinity hinf
    exact ⟨orderTop_add_ge (hr_nn 0) (hr_nn 5), orderTop_add_ge (hr_nn 1) (hr_nn 4),
      orderTop_add_ge (hr_nn 2) (hr_nn 3)⟩

/-- `complEdge` form of the main theorem. -/
theorem transverse_complEdge_potential_regular (H3 : NoThreeOrMoreZeros κ) (e : Fin 6) :
    ((0 : ℤ) : WithTop ℤ) ≤ (A.r e + A.r (complEdge e)).orderTop := by
  obtain ⟨h0, h1, h2⟩ := A.transverse_complementary_potentials_regular H3
  fin_cases e
  · exact h0
  · exact h1
  · exact h2
  · change ((0 : ℤ) : WithTop ℤ) ≤ (A.r 3 + A.r 2).orderTop; rwa [add_comm]
  · change ((0 : ℤ) : WithTop ℤ) ≤ (A.r 4 + A.r 1).orderTop; rwa [add_comm]
  · change ((0 : ℤ) : WithTop ℤ) ≤ (A.r 5 + A.r 0).orderTop; rwa [add_comm]

/-- **Transverse zero pattern** (`saari_equal_mass.tex` Sections `sec:d2-transverse-divisor`, `sec:d2-forced-tangency`): on the arc of a
transverse divisor either no distance vanishes, or the shape is finite and exactly one
complementary pair `{e, complEdge e}` vanishes, both to the same order `k ≥ 1`, the time order
satisfies `m + 1 = 2 k` (`m = ord (dt/dz)`, so `m` is odd), and the pair potential has the limit
`-16 / (3 β ^ 4)` for some `β ≠ 0`. -/
theorem transverse_zero_pattern [IsAlgClosed κ] (H3 : NoThreeOrMoreZeros κ) :
    (∀ e : Fin 6, (A.d e).order ≤ 0) ∨
    ((∀ e : Fin 6, 0 ≤ (A.d e).order) ∧
      ∃ (e : Fin 6) (k : ℤ) (β : κ), 1 ≤ k ∧ β ≠ 0 ∧
        (A.d e).order = k ∧ (A.d (complEdge e)).order = k ∧
        (∀ f : Fin 6, f ≠ e → f ≠ complEdge e → (A.d f).order = 0) ∧
        (A.τ_inv⁻¹).order + 1 = 2 * k ∧
        ((0 : ℤ) : WithTop ℤ) ≤ (A.r e + A.r (complEdge e)).orderTop ∧
        (A.r e + A.r (complEdge e)).coeff 0 = -(16 : κ) * ((3 : κ) * β ^ 4)⁻¹) := by
  by_cases hnz : ∀ e : Fin 6, (A.d e).order ≤ 0
  · exact Or.inl hnz
  right
  have hex : ∃ e0 : Fin 6, 1 ≤ (A.d e0).order := by
    by_contra hno
    exact hnz fun e => by
      by_contra hpos
      exact hno ⟨e, by omega⟩
  obtain ⟨e0, he0⟩ := hex
  have hfin : ∀ e : Fin 6, 0 ≤ (A.d e).order := by
    rcases A.finite_shape_or_infinite with hfin | hinf
    · exact hfin
    · have := (A.no_distance_zeros_at_shape_infinity hinf).1 e0
      omega
  refine ⟨hfin, ?_⟩
  have hfinZ : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop := A.finite_shape_iff_order_d_nonneg.mpr hfin
  obtain ⟨M, -, -, hdt, -, hr, hd⟩ := A.exists_finiteInertialModel hfinZ
  have hlt3 := A.lt_three_zeros_of_finite_shape H3 hfin
  have hMfin : ∀ e : Fin 6, 0 ≤ (M.d e).order := by rw [hd]; exact hfin
  have hpos : 1 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order)) := by
    rw [hd]
    exact Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ e0, decide_eq_true he0⟩⟩
  have hle2 : maskCount (fun e => decide (1 ≤ (M.d e).order)) ≤ 2 := by
    rw [hd]; omega
  obtain ⟨-, σ, M', Φ, -, -, -, hmt, hΦ_ord, -, hΦ_Zrd, hz0, hd5, hrest, hmt2k, hr05_nn,
    hr05_c0, -, -⟩ := M.two_zeros_complementary_half_order hMfin hpos hle2
  -- Edge images under `σ`:
  have hσ : ∀ i j : Fin 4, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
  obtain ⟨hcompl, hcover⟩ := perm_edge_cover (σ 0) (σ 1) (σ 2) (σ 3)
    (hσ 0 1 (by decide)) (hσ 0 2 (by decide)) (hσ 0 3 (by decide))
    (hσ 1 2 (by decide)) (hσ 1 3 (by decide)) (hσ 2 3 (by decide))
  have hord : ∀ e : Fin 6, (M'.d e).order =
      (A.d (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2))).order := by
    intro e
    rw [(hΦ_Zrd e).2.2, hΦ_ord, M.perm_d, hd]
  have hpr : ∀ e : Fin 6, (M.perm σ).r e =
      A.r (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)) := by
    intro e
    rw [← hr]
    rfl
  have h0 := hord 0
  have h5 := hord 5
  have h1 := hord 1
  have h2 := hord 2
  have h3 := hord 3
  have h4 := hord 4
  have hr0 := hpr 0
  have hr5 := hpr 5
  simp only [sqDistPair, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 hr0 hr5
  rw [hcompl] at h5 hr5
  have hβ : (M'.d 0).coeff (M'.d 0).order ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr (M'.d_ne_zero 0)
  refine ⟨edgeOfPair (σ 0) (σ 1), (M'.d 0).order, (M'.d 0).coeff (M'.d 0).order, hz0, hβ,
    h0.symm, by rw [← h5, hd5], ?_, ?_, ?_, ?_⟩
  · intro f hf1 hf2
    rcases hcover f hf1 hf2 with rfl | rfl | rfl | rfl
    · rw [← h1]; exact hrest 1 (by decide)
    · rw [← h2]; exact hrest 2 (by decide)
    · rw [← h3]; exact hrest 3 (by decide)
    · rw [← h4]; exact hrest 4 (by decide)
  · rw [← hmt2k, hmt, ← hdt]
    rfl
  · rw [← hr0, ← hr5]; exact hr05_nn
  · rw [← hr0, ← hr5]; exact hr05_c0

end LaurentPhaseArc

/-- **Transport form for the divisor producer.** If a field `L` maps to the Laurent field of the
arc by a ring hom `φ` sending the reciprocal distances `rL e` to `A.r e`, then the image of every
complementary potential `rL e + rL (complEdge e)` has nonnegative order. -/
theorem transverse_potential_regular_of_embedding
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (H3 : NoThreeOrMoreZeros κ)
    {L : Type*} [Ring L] (φ : L →+* LaurentSeries κ) (rL : Fin 6 → L)
    (A : LaurentPhaseArc κ) (hr : ∀ e, φ (rL e) = A.r e) (e : Fin 6) :
    ((0 : ℤ) : WithTop ℤ) ≤ (φ (rL e + rL (complEdge e))).orderTop := by
  rw [map_add, hr, hr]
  exact A.transverse_complEdge_potential_regular H3 e

end Saari.EqualMass
