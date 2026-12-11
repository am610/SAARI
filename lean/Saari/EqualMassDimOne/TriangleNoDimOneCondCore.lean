import Saari.EqualMassDimOne.TriangleCoprimeGolden
import Saari.EqualMassDimOne.TriangleCoprimeIndep
import Saari.EqualMassDimOne.TriangleIndepGauge
import Saari.EqualMassDimOne.TrianglesCore

/-!
# Equal-Mass: conditional `no_dim_one` export (`0 sorry`)

Everything between a nontrue triangle and the split-prime coprimality is wired here:
profile split (`golden_or_indep_profile`), initial determinant, exterior boundary,
`toTriJet`, gauge `dilate`, and the concretizations `golden_gauge` / `indep_gauge`.

What remains open is isolated in two named hypotheses:
* `GoldenElimLink K`: every golden-gauge `TriJet` yields a common root of two
  polynomials `F, G ∈ ℤ[α][u]` (the char-0 quotients `Q_34`, `Q_35`) whose
  reductions at both roots of `α² - α - 1` modulo 89 are `goldenCopF`, `goldenCopG`;
* `IndepElimLink K`: the same for the independent profile at the 12 roots modulo 389
  (`u = 9 q`).
These are exactly what the march link (`hpot ⇒ F_j = 0`) and the `w`/`h`
elimination identities (`A·G_3 + B·G_j = D·Q_3j`, boundary factors nonzero) give.
A weaker interface (`TriJet` exclusion per profile) is exported as well.
-/

open Polynomial Set
open scoped Polynomial

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

section Wiring

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

/-- The model's inverse conic ratio is the inverse of the chart ratio of `triInitOf`. -/
lemma inverseConicRatio_eq_inv_cRatio (N : FiniteInertialLaurentModel K) :
    N.inverseConicRatio = (cRatio (triInitOf N).X0)⁻¹ := by
  have h20 : (triInitOf N).X0 2 - (triInitOf N).X0 0 = (N.qP 2 - N.qP 0).coeff 0 := by
    have h := qP_int_diff (N := N) 0 2 0
    rw [HahnSeries.coeff_sub]
    show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 0 0 =
      (N.qP 2).coeff 0 - (N.qP 0).coeff 0
    rw [← h]
    rfl
  have h21 : (triInitOf N).X0 2 - (triInitOf N).X0 1 = (N.qP 2 - N.qP 1).coeff 0 := by
    have h := qP_int_diff (N := N) 1 2 0
    rw [HahnSeries.coeff_sub]
    show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 1 0 =
      (N.qP 2).coeff 0 - (N.qP 1).coeff 0
    rw [← h]
    rfl
  rw [inverseConicRatio, cRatio, h20, h21, inv_div]

lemma IsNontrueTriangle.bound_cRatio {N : FiniteInertialLaurentModel K}
    (hN : N.IsNontrueTriangle) :
    triangleBoundary 1 ((cRatio (triInitOf N).X0)⁻¹)
      (4*(1+(cRatio (triInitOf N).X0)⁻¹)/3) N.exteriorSlope ≠ 0 := by
  have h := hN.boundary_ne_zero
  rwa [inverseConicRatio_eq_inv_cRatio] at h

/-- A golden nontrue triangle produces a `TriJet` with `I = goldenInit α`. -/
theorem IsNontrueTriangle.exists_triJet_golden {N : FiniteInertialLaurentModel K}
    (hN : N.IsNontrueTriangle) {α : K} (hP : α^2 - α - 1 = 0)
    (hz1 : N.ntZ1 = (-1-α) * N.ntZ3) (hz2 : N.ntZ2 = α * N.ntZ3)
    (hW : N.ntY1 * N.ntX2 - N.ntX1 * N.ntY2 = 0) :
    ∃ T : TriJet K, T.I = goldenInit α := by
  obtain ⟨hx1, -, -, -, -, -, -, -, hzn3⟩ := hN.leading_nonzero
  let T := hN.toTriJet (hN.initialDet_golden hP hz1 hz2 hW) hN.bound_cRatio
  exact ⟨T.dilate N.ntX1 N.ntZ3 hx1 hzn3, hN.golden_gauge hP hz1 hz2 hW⟩

/-- An independent nontrue triangle produces a `TriJet` with `I = indepInit a`. -/
theorem IsNontrueTriangle.exists_triJet_indep {N : FiniteInertialLaurentModel K}
    (hN : N.IsNontrueTriangle) {a cy : K}
    (ha : ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0)
    (hz2 : N.ntZ2 = a * N.ntZ1) (hz3 : N.ntZ3 = (-1-a) * N.ntZ1)
    (h12 : N.ntZ1^3 - N.ntZ2^3 ≠ 0) (h31 : N.ntZ3^3 - N.ntZ1^3 ≠ 0)
    (h23 : N.ntZ2^3 - N.ntZ3^3 ≠ 0) (hc : cy ≠ 0)
    (hy1 : N.ntY1 = cy * N.ntZ1 ^ 3 * (N.ntZ2 ^ 3 - N.ntZ3 ^ 3))
    (hy2 : N.ntY2 = cy * N.ntZ2 ^ 3 * (N.ntZ3 ^ 3 - N.ntZ1 ^ 3))
    (hy3 : N.ntY3 = cy * N.ntZ3 ^ 3 * (N.ntZ1 ^ 3 - N.ntZ2 ^ 3)) :
    ∃ T : TriJet K, T.I = indepInit a := by
  obtain ⟨hx1, -, -, -, -, -, hzn1, -, -⟩ := hN.leading_nonzero
  let T := hN.toTriJet (hN.initialDet_independent ha hz2 hz3 h12 h31 h23 hc hy1 hy2)
    hN.bound_cRatio
  exact ⟨T.dilate N.ntX1 N.ntZ1 hx1 hzn1, hN.indep_gauge hz2 hz3 hy1 hy2 hy3⟩

/-- **Nontrue triangles from per-profile `TriJet` exclusions.** -/
theorem IsNontrueTriangle.false_of_triJet_exclusions [IsAlgClosed K]
    (Hg : ∀ (T : TriJet K) (α : K), α^2 - α - 1 = 0 → T.I = goldenInit α → False)
    (Hi : ∀ (T : TriJet K) (a : K),
      ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0 → T.I = indepInit a → False)
    {M : FiniteInertialLaurentModel K} (hM : M.IsNontrueTriangle) : False := by
  rcases hM.golden_or_indep_profile with ⟨N, α, hN, -, -, hP, hz1, hz2, hW⟩ |
    ⟨a, ha, hz2, hz3, -, h23, h31, h12, cy, hc, hy1, hy2, hy3⟩
  · obtain ⟨T, hT⟩ := hN.exists_triJet_golden hP hz1 hz2 hW
    exact Hg T α hP hT
  · obtain ⟨T, hT⟩ := hM.exists_triJet_indep ha hz2 hz3 h12 h31 h23 hc hy1 hy2 hy3
    exact Hi T a ha hT

end Wiring

section Links

variable (K : Type*) [Field K] [CharZero K]

/-- **Open hypothesis (golden).** March + `w`/`h` elimination: a golden-gauge jet gives a
common root `u` of `F, G ∈ ℤ[α][u]` with the packed reductions modulo 89. -/
def GoldenElimLink : Prop :=
  ∀ (T : TriJet K) (α : K), α^2 - α - 1 = 0 → T.I = goldenInit α →
    ∃ (F G : ℤ[X][X]) (u : K), F.natDegree ≤ 2304 ∧ G.natDegree ≤ 2480 ∧
      (∀ i, F.map (eval₂RingHom (Int.castRingHom (ZMod 89)) (goldenTriangleRoots i)) =
        (listToPolyInt (goldenCopF i)).map (Int.castRingHom (ZMod 89))) ∧
      (∀ i, G.map (eval₂RingHom (Int.castRingHom (ZMod 89)) (goldenTriangleRoots i)) =
        (listToPolyInt (goldenCopG i)).map (Int.castRingHom (ZMod 89))) ∧
      F.eval₂ (eval₂RingHom (Int.castRingHom K) α) u = 0 ∧
      G.eval₂ (eval₂RingHom (Int.castRingHom K) α) u = 0

/-- **Open hypothesis (independent).** Same with the 12 roots modulo 389. -/
def IndepElimLink : Prop :=
  ∀ (T : TriJet K) (a : K),
    ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0 → T.I = indepInit a →
    ∃ (F G : ℤ[X][X]) (u : K), F.natDegree ≤ 2304 ∧ G.natDegree ≤ 2496 ∧
      (∀ i, F.map (eval₂RingHom (Int.castRingHom (ZMod 389)) (independentTriangleRoots i)) =
        (listToPolyInt (indepCopF i)).map (Int.castRingHom (ZMod 389))) ∧
      (∀ i, G.map (eval₂RingHom (Int.castRingHom (ZMod 389)) (independentTriangleRoots i)) =
        (listToPolyInt (indepCopG i)).map (Int.castRingHom (ZMod 389))) ∧
      F.eval₂ (eval₂RingHom (Int.castRingHom K) a) u = 0 ∧
      G.eval₂ (eval₂RingHom (Int.castRingHom K) a) u = 0

variable {K}

theorem golden_triJet_false_of_link (H : GoldenElimLink K) (T : TriJet K) (α : K)
    (hP : α^2 - α - 1 = 0) (hT : T.I = goldenInit α) : False := by
  obtain ⟨F, G, u, hf, hg, hF, hG, hFu, hGu⟩ := H T α hP hT
  refine golden_no_common_root F G hf hg hF hG α u ?_ hFu hGu
  simp only [goldenTrianglePolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
  exact hP

theorem indep_triJet_false_of_link (H : IndepElimLink K) (T : TriJet K) (a : K)
    (ha : ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0) (hT : T.I = indepInit a) :
    False := by
  obtain ⟨F, G, u, hf, hg, hF, hG, hFu, hGu⟩ := H T a ha hT
  refine indep_no_common_root F G hf hg hF hG a u ?_ hFu hGu
  simp only [independentTrianglePolynomial, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_add,
    eval₂_X, eval₂_one, eval₂_ofNat]
  linear_combination ha

end Links

section Exports

/-- Conditional polymorphic export: no finite place with three or more zeros. -/
theorem no_three_or_more_zeros_of_triJet_exclusions
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℂ K]
    (Hg : ∀ (T : TriJet K) (α : K), α^2 - α - 1 = 0 → T.I = goldenInit α → False)
    (Hi : ∀ (T : TriJet K) (a : K),
      ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0 → T.I = indepInit a → False)
    (M : FiniteInertialLaurentModel K) (hfin : ∀ e, 0 ≤ (M.d e).order)
    (hc : 3 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order))) : False := by
  obtain ⟨N, hN, -⟩ := M.exists_nontrue_triangle_of_three_zeros hfin hc
  exact hN.false_of_triJet_exclusions Hg Hi

/-- Conditional polymorphic export from the two elimination links. -/
theorem no_three_or_more_zeros_of_links
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℂ K]
    (Hg : GoldenElimLink K) (Hi : IndepElimLink K)
    (M : FiniteInertialLaurentModel K) (hfin : ∀ e, 0 ≤ (M.d e).order)
    (hc : 3 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order))) : False :=
  no_three_or_more_zeros_of_triJet_exclusions (golden_triJet_false_of_link Hg)
    (indep_triJet_false_of_link Hi) M hfin hc

end Exports

end FiniteInertialLaurentModel

end Saari.EqualMass
