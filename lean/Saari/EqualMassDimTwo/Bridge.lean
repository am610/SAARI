import Saari.EqualMassDimTwo.Surface

/-!
# Equal-Mass (`no_dim_two`, D2.2 bridge): surface model -> quadric obstruction

Small unit lemmas feeding `DimTwoQuadric.quadric_obstruction` (TeX 4.6) from a
`DimTwoSurfaceModel`. The signed lengths of a complementary pair are the inverses of the
edge reciprocals: pairs are edges `{0,5}`, `{1,4}`, `{2,3}`, and `Z e = (r e)⁻¹ ^ 2`
(from `Z e * (r e) ^ 2 = 1`). This module supplies the sum and Gram hypotheses and the
constant-potential reformulation; the algebraic-independence hypothesis `hind` (from
`hdimZ`, trdeg 2) and `c 0 ≠ 0` (positivity of the physical potential) remain explicit
hypotheses of the final conditional theorem.
-/

open scoped BigOperators

namespace Saari.EqualMass
namespace DimTwoBridge

open DimTwoSurface

/-- First edge of each complementary pair, in pair order `0, 1, 2`. -/
def pairEdgeA : Fin 3 → Fin 6 := ![0, 1, 2]

/-- Second edge of each complementary pair, in pair order `0, 1, 2`. -/
def pairEdgeB : Fin 3 → Fin 6 := ![5, 4, 3]

variable (M : DimTwoSurfaceModel)

/-- First signed lengths of the complementary pairs. -/
def compP : Fin 3 → M.L := fun j => (M.r (pairEdgeA j))⁻¹

/-- Second signed lengths of the complementary pairs. -/
def compQ : Fin 3 → M.L := fun j => (M.r (pairEdgeB j))⁻¹

lemma r_ne_zero (e : Fin 6) : M.r e ≠ 0 := by
  intro h
  have h1 := M.hZr_inv e
  rw [h] at h1
  simp at h1

lemma compP_ne_zero (j : Fin 3) : compP M j ≠ 0 :=
  inv_ne_zero (r_ne_zero M _)

lemma compQ_ne_zero (j : Fin 3) : compQ M j ≠ 0 :=
  inv_ne_zero (r_ne_zero M _)

/-- `Z e = (r e)⁻¹ ^ 2` on every edge, from `Z e * (r e) ^ 2 = 1`. -/
lemma Z_eq_inv_sq (e : Fin 6) : M.Z e = (M.r e)⁻¹ ^ 2 := by
  have hr := r_ne_zero M e
  have h1 := M.hZr_inv e
  field_simp
  linear_combination h1

lemma compP_sq (j : Fin 3) : compP M j ^ 2 = M.Z (pairEdgeA j) := by
  rw [compP, Z_eq_inv_sq M]

lemma compQ_sq (j : Fin 3) : compQ M j ^ 2 = M.Z (pairEdgeB j) := by
  rw [compQ, Z_eq_inv_sq M]

/-- The squared-length vector of the pairs, in edge order `0, …, 5`, is `M.Z`. -/
lemma sqVec_eq_Z :
    ![compP M 0 ^ 2, compP M 1 ^ 2, compP M 2 ^ 2,
      compQ M 2 ^ 2, compQ M 1 ^ 2, compQ M 0 ^ 2] = M.Z := by
  funext e
  fin_cases e <;> simp [compP_sq M, compQ_sq M, pairEdgeA, pairEdgeB]

/-- Unit inertia in pair form: `∑ j, (p_j² + q_j²) = 4`. -/
lemma sum_comp_sq : ∑ j, (compP M j ^ 2 + compQ M j ^ 2) = 4 := by
  rw [Fin.sum_univ_three, compP_sq M, compQ_sq M, compP_sq M, compQ_sq M,
    compP_sq M, compQ_sq M]
  have h := M.hZ_sum
  rw [Fin.sum_univ_six] at h
  have eA0 : pairEdgeA 0 = 0 := rfl
  have eA1 : pairEdgeA 1 = 1 := rfl
  have eA2 : pairEdgeA 2 = 2 := rfl
  have eB0 : pairEdgeB 0 = 5 := rfl
  have eB1 : pairEdgeB 1 = 4 := rfl
  have eB2 : pairEdgeB 2 = 3 := rfl
  rw [eA0, eA1, eA2, eB0, eB1, eB2]
  linear_combination h

/-- The planar Gram relation in pair form. -/
lemma gram_comp :
    MvPolynomial.aeval ![compP M 0 ^ 2, compP M 1 ^ 2, compP M 2 ^ 2,
      compQ M 2 ^ 2, compQ M 1 ^ 2, compQ M 0 ^ 2] planarGramClearedMvPoly6 = 0 := by
  rw [sqVec_eq_Z M]
  exact M.hZ_gram

section PairConst

variable {L : Type*} [Field L] {p q c : L}

/-- Constant complementary potential, field form: `p * q = c * (p + q)` iff
`p⁻¹ + q⁻¹ = c⁻¹` (for `p q c ≠ 0`). -/
theorem pair_mul_eq_iff_inv_add (hp : p ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0) :
    p * q = c * (p + q) ↔ p⁻¹ + q⁻¹ = c⁻¹ := by
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    field_simp at h ⊢
    linear_combination -h

end PairConst

/-- **Conditional forced tangency** (TeX 4.6 bridge). If all three complementary
potentials of a dimension-two surface model are constant (in the `p_j q_j =
algebraMap (c j) * (p_j + q_j)` form), `c 0 ≠ 0`, and the shifted sums `s₁ - c₁`,
`s₂ - c₂` are algebraically independent over `ℂ`, then `False` — so some `C_j` has a
divisorial pole. The independence hypothesis is the remaining trdeg input from
`hdimZ = 2`. -/
theorem false_of_const_comp_of_indep (c : Fin 3 → ℂ) (hc0 : c 0 ≠ 0)
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j))
    (hind : Function.Injective
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (algebraMap ℂ M.L)
          (compP M 1 + compQ M 1 - algebraMap ℂ M.L (c 1)))
        (compP M 2 + compQ M 2 - algebraMap ℂ M.L (c 2)))) : False :=
  DimTwoQuadric.quadric_obstruction (compP M) (compQ M) c hconst
    (sum_comp_sq M) (gram_comp M) hc0 hind

/-- Reciprocal-constant form of the conditional forced tangency: if each complementary
potential `(compP j)⁻¹ + (compQ j)⁻¹ = algebraMap ℂ _L (d j)` is constant with `d 0 ≠ 0`,
and the shifted sums w.r.t. `c j = (d j)⁻¹` are algebraically independent, then `False`. -/
theorem false_of_recip_const_comp_of_indep (d : Fin 3 → ℂ) (hd : ∀ j, d j ≠ 0)
    (hconst : ∀ j, (compP M j)⁻¹ + (compQ M j)⁻¹ = algebraMap ℂ M.L (d j))
    (hind : Function.Injective
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (algebraMap ℂ M.L)
          (compP M 1 + compQ M 1 - algebraMap ℂ M.L ((d 1)⁻¹)))
        (compP M 2 + compQ M 2 - algebraMap ℂ M.L ((d 2)⁻¹)))) : False := by
  refine false_of_const_comp_of_indep M (fun j => (d j)⁻¹) (inv_ne_zero (hd 0)) ?_ hind
  intro j
  have hc : algebraMap ℂ M.L ((d j)⁻¹) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ M.L).injective).mpr (inv_ne_zero (hd j))
  have hiff := (pair_mul_eq_iff_inv_add (compP_ne_zero M j) (compQ_ne_zero M j) hc).mpr
  apply hiff
  rw [hconst j]
  simp

section PairIdentities

variable (c : Fin 3 → ℂ)

/-- Pair sum in terms of `s_j = p_j + q_j`: `Z_a + Z_b = s_j² - 2 c_j s_j`
(the `sig` of the quadric proof, at the surface level). -/
theorem Zpair_sum
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j))
    (j : Fin 3) :
    M.Z (pairEdgeA j) + M.Z (pairEdgeB j) =
      (compP M j + compQ M j) ^ 2 -
        2 * algebraMap ℂ M.L (c j) * (compP M j + compQ M j) := by
  rw [← compP_sq M j, ← compQ_sq M j]
  linear_combination -2 * hconst j

/-- Pair product in terms of `s_j`: `Z_a Z_b = (c_j s_j)²`. -/
theorem Zpair_prod
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j))
    (j : Fin 3) :
    M.Z (pairEdgeA j) * M.Z (pairEdgeB j) =
      (algebraMap ℂ M.L (c j) * (compP M j + compQ M j)) ^ 2 := by
  rw [← compP_sq M j, ← compQ_sq M j, ← mul_pow, hconst j]

/-- Pair difference square in terms of `s_j` (the `dsq` of the quadric proof). -/
theorem Zpair_diff_sq
    (hconst : ∀ j, compP M j * compQ M j =
      algebraMap ℂ M.L (c j) * (compP M j + compQ M j))
    (j : Fin 3) :
    (M.Z (pairEdgeA j) - M.Z (pairEdgeB j)) ^ 2 =
      DimTwoQuadric.dsq (algebraMap ℂ M.L (c j)) (compP M j + compQ M j) := by
  rw [← compP_sq M j, ← compQ_sq M j]
  unfold DimTwoQuadric.dsq
  linear_combination (-4 * (compP M j + compQ M j) ^ 2) * hconst j

end PairIdentities

open Polynomial DimTwoQuadric
/-- Variable-shift endomorphism of `K2 = ℂ[U][V]`: `U ↦ U - C a`, `V ↦ V - C b`. -/
noncomputable def shiftK2 (a b : ℂ) : K2 →+* K2 :=
  eval₂RingHom
    (eval₂RingHom (C.comp C) (C (X - C a)))
    (X - C (C b))

lemma shiftK2_comp_shiftK2_neg (a b : ℂ) :
    (shiftK2 (-a) (-b)).comp (shiftK2 a b) = RingHom.id K2 := by
  apply Polynomial.ringHom_ext
  · intro p
    have h1 : (shiftK2 a b) (C p) =
        eval₂ (C.comp C) (C (X - C a)) p := by
      simp [shiftK2]
    have h2 : (shiftK2 (-a) (-b)).comp (C.comp C) = C.comp C := by
      apply RingHom.ext
      intro z
      simp [shiftK2]
    have h3 : (shiftK2 (-a) (-b)) (C (X - C a)) = C X := by
      simp [shiftK2]
    have h4 : ∀ q : Polynomial ℂ, eval₂ (C.comp C) (C X) q = C q := by
      intro q
      have hhom : eval₂RingHom (C.comp C : ℂ →+* K2) (C X : K2) =
          (C : Polynomial ℂ →+* K2) := by
        apply Polynomial.ringHom_ext
        · intro z
          simp
        · simp
      have := congrFun (congrArg DFunLike.coe hhom) q
      simpa using this
    simp only [RingHom.comp_apply, RingHom.id_apply, h1]
    rw [show (shiftK2 (-a) (-b)) (eval₂ (C.comp C) (C (X - C a)) p) =
        eval₂ ((shiftK2 (-a) (-b)).comp (C.comp C))
          ((shiftK2 (-a) (-b)) (C (X - C a))) p from
      (hom_eval₂ p (C.comp C) (shiftK2 (-a) (-b)) ((C (X - C a)) : K2))]
    rw [h2, h3, h4]
  · simp [shiftK2]

lemma shiftK2_injective (a b : ℂ) : Function.Injective (shiftK2 a b) := by
  apply Function.LeftInverse.injective (g := shiftK2 (-a) (-b))
  intro z
  have h := congrArg (fun f : K2 →+* K2 => f z) (shiftK2_comp_shiftK2_neg a b)
  simpa using h

variable {L : Type*} [Field L] [Algebra ℂ L]

lemma eval₂RingHom_comp_shiftK2 (x y : L) (a b : ℂ) :
    (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y).comp (shiftK2 a b) =
      eval₂RingHom (eval₂RingHom (algebraMap ℂ L) (x - algebraMap ℂ L a))
        (y - algebraMap ℂ L b) := by
  apply Polynomial.ringHom_ext
  · intro p
    have h1 : (shiftK2 a b) (C p) = eval₂ (C.comp C) (C (X - C a)) p := by
      simp [shiftK2]
    have h2 : (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y).comp
          (C.comp C : ℂ →+* K2) = algebraMap ℂ L := by
      apply RingHom.ext
      intro z
      simp
    have h3 : (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y) (C (X - C a)) =
        x - algebraMap ℂ L a := by
      simp
    simp only [RingHom.comp_apply, h1]
    rw [show (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y)
          (eval₂ (C.comp C : ℂ →+* K2) (C (X - C a)) p) =
        eval₂ ((eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y).comp
            (C.comp C : ℂ →+* K2))
          ((eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y) (C (X - C a))) p from
      hom_eval₂ p (C.comp C : ℂ →+* K2)
        (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y) ((C (X - C a)) : K2)]
    rw [h2, h3]
    simp [coe_eval₂RingHom]
  · simp [shiftK2]

/-- Algebraic independence of `(x, y)` over `ℂ` is unchanged by constant shifts:
injectivity of the evaluation map transfers to `(x - ι a, y - ι b)`. -/
theorem injective_eval₂RingHom_sub (x y : L) (a b : ℂ)
    (h : Function.Injective
      (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y)) :
    Function.Injective
      (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) (x - algebraMap ℂ L a))
        (y - algebraMap ℂ L b)) := by
  rw [← eval₂RingHom_comp_shiftK2 x y a b]
  exact h.comp (shiftK2_injective a b)

/-- The iff form: independence of `(x, y)` iff independence of any constant shift. -/
theorem injective_eval₂RingHom_sub_iff (x y : L) (a b : ℂ) :
    Function.Injective
        (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) (x - algebraMap ℂ L a))
          (y - algebraMap ℂ L b)) ↔
      Function.Injective
        (eval₂RingHom (eval₂RingHom (algebraMap ℂ L) x) y) := by
  constructor
  · intro h
    have h' := injective_eval₂RingHom_sub (x - algebraMap ℂ L a)
      (y - algebraMap ℂ L b) (-a) (-b) h
    simp only [map_neg, sub_neg_eq_add] at h'
    have e1 : x - algebraMap ℂ L a + algebraMap ℂ L a = x := by ring
    have e2 : y - algebraMap ℂ L b + algebraMap ℂ L b = y := by ring
    rw [e1, e2] at h'
    exact h'
  · intro h
    exact injective_eval₂RingHom_sub x y a b h

end DimTwoBridge
end Saari.EqualMass
