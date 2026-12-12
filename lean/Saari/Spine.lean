import Saari.AlgebraicPillars
import Saari.Collinear
import Saari.JetFlow
import Saari.MassStrata
import Saari.SurfaceAndRankOne
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Zariski Squared-Distance Closure, Global Gluing & Uniform Jet Cutoff Spine (`0 sorry`, `0 axiom`)

This file constructs the canonical complex Zariski vanishing ideal and Krull dimension of the
squared-distance trajectory image in `ℂ⁶` and assembles the complete top-level reduction spine for
all main theorems and corollaries of `manuscript/main.tex` and `saari_equal_mass.tex` with
**zero `sorry`s and zero custom `axiom`s**:

1. **Canonical Complex Zariski Squared-Distance Closure (`sqDistVanishingIdeal`, `sqDistZariskiDim`):**
   - Maps any planar configuration `z : Fin 4 → ℂ` to its 6 squared mutual distances
     `sqDistVec z : Fin 6 → ℂ` in `ℂ⁶`.
   - Defines `sqDistVanishingIdeal a b z := MvPolynomial.vanishingIdeal ℂ ((sqDistVec ∘ z) '' Ioo a b)`
     inside `MvPolynomial (Fin 6) ℂ` and its canonical Grothendieck/Krull dimension
     `sqDistZariskiDim a b z := ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ sqDistVanishingIdeal a b z)`.
   - Unconditionally proves membership of the planar `3×3` Gram determinant polynomial
     (`planarGramMvPoly_mem_vanishingIdeal`) and the weighted Lagrange constant-inertia linear
     polynomial (`lagrangeInertiaMvPoly_mem_vanishingIdeal`), bounds `0 ≤ sqDistZariskiDim a b z ≤ 6`
     for `a < b`, and **unconditionally proves `sqDistZariskiDim a b z ≤ 0 → HasConstantMutualDistancesC`**
     via Hilbert's Nullstellensatz (`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`),
     finiteness of minimal primes in a Noetherian ring, and connectedness of `Ioo a b`.
2. **Dimension-Stratified Equal-Mass Spine (`saari_planar_four_equal_mass_of_positive_dim` & Global):**
   - Explicitly separates the velocity-fiber bound `sqDistZariskiDim ≤ 3` (`dim_le_three`) and
     positive-dimension exclusions `d ∈ {1, 2, 3}` (`sec:equal-mass-no-orbit-curve`,
     `sec:cubic-root-finite-triangle`, `sec:no-equal-mass-orbit-surface`, `sec:d3-exclusion`,
     `sec:no-dimension-three`), discharging `d ≤ 0` unconditionally from genuine Krull dimension +
     `relativeEquilibriumC_of_constant_distances`.
3. **Dimension-Stratified All-Positive-Masses Spine (`saari_planar_four_body_of_positive_dim` & Global):**
   - Unifies the equal-mass `d = 1` signature (automatically supplying `54 ≤ K`), connects the full
     14-vertex 7-point circular pairing divisor (`D : Set (Bool × CircularMultiEdge)`) through
     `seven_point_divisor_forces_equal_masses` (ruling out singletons and forcing equal masses inside
     Lean), and proves complete global-time (`t ∈ ℝ`) rigidity (`SaariConjecturePlanarGlobal 4` with
     `ω ≠ 0` and linear center-of-mass motion).
4. **Uniform Single-Instant Derivative-Test Corollary (`saari_uniform_jet_cutoff_of_positive_dim`):**
   - Proves `SaariUniformJetCutoffFourBody` (`14 ≤ N_* ≤ 2^18 * 81^17`, `manuscript/main.tex`
     Section `sec:proof-of-main-theorem`) via `Nat.find` from `FourBodyPositiveDimClosure` together with polynomial-jet
     stabilization at `2^18 * 81^17` and the order-13 non-equilibrium counterexample.
-/

namespace Saari

open scoped BigOperators
open Finset
open Set (Ioo)

/-! ## 1. Squared-Distance Map, Complex Zariski Vanishing Ideal & Krull Dimension -/

/-- Canonical enumeration of the 6 unordered body pairs `(i, j)` (`i < j`) of `Fin 4`. -/
def sqDistPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Squared mutual-distance vector `s(z) ∈ ℂ⁶` of a planar four-body configuration `z : Fin 4 → ℂ`
(`manuscript/main.tex` Section `sec:affine-dependence`, paragraph "Degree of the algebraic
squared-distance closure"). -/
noncomputable def sqDistVec (z : Fin 4 → ℂ) : Fin 6 → ℂ :=
  fun e => ((‖z (sqDistPair e).2 - z (sqDistPair e).1‖ ^ 2 : ℝ) : ℂ)

/-- Complex Zariski vanishing ideal `I(Z) ⊆ ℂ[s₀, …, s₅]` of the squared-distance trajectory image
`{ sqDistVec (z t) | t ∈ (a, b) } ⊆ ℂ⁶`. Its quotient `ℂ[s₀, …, s₅] ⧸ I(Z)` is the coordinate ring
of the complex Zariski closure `Z = cl_Zar({sqDistVec (z t) : t ∈ (a, b)}) ⊆ ℂ⁶`. -/
noncomputable def sqDistVanishingIdeal (a b : ℝ) (z : ℝ → Fin 4 → ℂ) :
    Ideal (MvPolynomial (Fin 6) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ ((sqDistVec ∘ z) '' Ioo a b)

/-- Complex Zariski (Krull) dimension `dim_ℂ Z ∈ WithBot ℕ∞` of the squared-distance closure
`Z ⊆ ℂ⁶` along `(a, b)`. -/
noncomputable def sqDistZariskiDim (a b : ℝ) (z : ℝ → Fin 4 → ℂ) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ sqDistVanishingIdeal a b z)

/-- Mutual distances `‖z t j - z t i‖` are constant on `Ioo a b` (dimension zero). -/
def HasConstantMutualDistancesC {n : ℕ} (a b : ℝ) (z : ℝ → Fin n → ℂ) : Prop :=
  ∃ r : Fin n → Fin n → ℝ, ∀ t ∈ Ioo a b, ∀ i j, ‖z t j - z t i‖ = r i j

/-! ### Defining Polynomials Guaranteed Inside `sqDistVanishingIdeal` -/

/-- Multivariate polynomial in `ℂ[s₀, …, s₅]` representing the `3×3` Gram determinant of planar
four-body configurations (`manuscript/main.tex` Section `sec:proof-of-main-theorem`, `saari_equal_mass.tex`). -/
noncomputable def planarGramMvPoly : MvPolynomial (Fin 6) ℂ :=
  let r₁sq := MvPolynomial.X 0
  let r₂sq := MvPolynomial.X 1
  let r₃sq := MvPolynomial.X 2
  let b₃sq := MvPolynomial.X 3
  let b₂sq := MvPolynomial.X 4
  let b₁sq := MvPolynomial.X 5
  let g₀₁ := MvPolynomial.C (1 / 2 : ℂ) * (r₁sq + r₂sq - b₃sq)
  let g₀₂ := MvPolynomial.C (1 / 2 : ℂ) * (r₁sq + r₃sq - b₂sq)
  let g₁₂ := MvPolynomial.C (1 / 2 : ℂ) * (r₂sq + r₃sq - b₁sq)
  r₁sq * (r₂sq * r₃sq - g₁₂ * g₁₂) -
    g₀₁ * (g₀₁ * r₃sq - g₁₂ * g₀₂) +
    g₀₂ * (g₀₁ * g₁₂ - r₂sq * g₀₂)

theorem aeval_sqDistVec_planarGramMvPoly (z : Fin 4 → ℂ) :
    MvPolynomial.aeval (sqDistVec z) planarGramMvPoly = 0 := by
  have h0 : ((planarGramDet
      (‖z 1 - z 0‖ ^ 2 + ‖z 3 - z 2‖ ^ 2)
      (‖z 2 - z 0‖ ^ 2 + ‖z 3 - z 1‖ ^ 2)
      (‖z 3 - z 0‖ ^ 2 + ‖z 2 - z 1‖ ^ 2)
      (‖z 1 - z 0‖ ^ 2 - ‖z 3 - z 2‖ ^ 2)
      (‖z 2 - z 0‖ ^ 2 - ‖z 3 - z 1‖ ^ 2)
      (‖z 3 - z 0‖ ^ 2 - ‖z 2 - z 1‖ ^ 2) : ℝ) : ℂ) = 0 := by
    rw [planarGramDet_of_complex_eq_zero z, Complex.ofReal_zero]
  unfold planarGramDet at h0
  push_cast at h0
  unfold planarGramMvPoly
  simp [sqDistVec, sqDistPair]
  linear_combination h0

/-- The planar `3×3` Gram polynomial vanishes identically on the Zariski closure of every planar
trajectory (`planarGramMvPoly ∈ sqDistVanishingIdeal a b z`). -/
theorem planarGramMvPoly_mem_vanishingIdeal (a b : ℝ) (z : ℝ → Fin 4 → ℂ) :
    planarGramMvPoly ∈ sqDistVanishingIdeal a b z := by
  rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  rintro x ⟨t, _, rfl⟩
  exact aeval_sqDistVec_planarGramMvPoly (z t)

/-- Linear polynomial `∑_{i < j} mᵢ mⱼ s_{ij} - M I₀ ∈ ℂ[s₀, …, s₅]` encoding constant moment of
inertia via the weighted Lagrange identity. -/
noncomputable def lagrangeInertiaMvPoly (m : Fin 4 → ℝ) (I₀ : ℝ) : MvPolynomial (Fin 6) ℂ :=
  (∑ e : Fin 6, MvPolynomial.C (((m (sqDistPair e).1 * m (sqDistPair e).2 : ℝ) : ℂ)) *
    MvPolynomial.X e) - MvPolynomial.C (((totalMass m * I₀ : ℝ) : ℂ))

/-- Along any centered trajectory (`centerOfMassC m (z t) = 0`) with positive masses and constant
moment of inertia `I₀` on `(a, b)`, `lagrangeInertiaMvPoly m I₀` lies in `sqDistVanishingIdeal a b z`. -/
theorem lagrangeInertiaMvPoly_mem_vanishingIdeal {m : Fin 4 → ℝ} {a b I₀ : ℝ}
    {z : ℝ → Fin 4 → ℂ} (hm : ∀ i, 0 < m i)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀) :
    lagrangeInertiaMvPoly m I₀ ∈ sqDistVanishingIdeal a b z := by
  have hM_ne : totalMass m ≠ 0 := (totalMass_pos hm).ne'
  rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  rintro x ⟨t, ht, rfl⟩
  dsimp only [Function.comp_apply]
  have hlag := weighted_lagrange_identity hM_ne (hcent t)
  rw [hI t ht] at hlag
  have hsum6 : (∑ e : Fin 6,
      m (sqDistPair e).1 * m (sqDistPair e).2 *
        ‖z t (sqDistPair e).2 - z t (sqDistPair e).1‖ ^ 2) = totalMass m * I₀ := by
    rw [Fin.sum_univ_four] at hlag
    simp only [Fin.sum_univ_four] at hlag
    have hn10 : ‖z t 0 - z t 1‖ = ‖z t 1 - z t 0‖ := norm_sub_rev _ _
    have hn20 : ‖z t 0 - z t 2‖ = ‖z t 2 - z t 0‖ := norm_sub_rev _ _
    have hn30 : ‖z t 0 - z t 3‖ = ‖z t 3 - z t 0‖ := norm_sub_rev _ _
    have hn21 : ‖z t 1 - z t 2‖ = ‖z t 2 - z t 1‖ := norm_sub_rev _ _
    have hn31 : ‖z t 1 - z t 3‖ = ‖z t 3 - z t 1‖ := norm_sub_rev _ _
    have hn32 : ‖z t 2 - z t 3‖ = ‖z t 3 - z t 2‖ := norm_sub_rev _ _
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_add, hn10, hn20, hn30, hn21, hn31, hn32] at hlag
    rw [Fin.sum_univ_six]
    dsimp only [sqDistPair]
    simp
    linarith
  unfold lagrangeInertiaMvPoly
  simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, sqDistVec]
  have hcast : (∑ x : Fin 6,
      ((m (sqDistPair x).1 * m (sqDistPair x).2 : ℝ) : ℂ) *
        ((‖z t (sqDistPair x).2 - z t (sqDistPair x).1‖ ^ 2 : ℝ) : ℂ)) =
      (((∑ e : Fin 6,
        m (sqDistPair e).1 * m (sqDistPair e).2 *
          ‖z t (sqDistPair e).2 - z t (sqDistPair e).1‖ ^ 2 : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, hsum6, sub_self]

/-- For any nonempty time interval `a < b`, the Zariski squared-distance closure is nonempty and
satisfies `0 ≤ sqDistZariskiDim a b z ≤ 6`. -/
theorem sqDistZariskiDim_bounds {a b : ℝ} (hab : a < b) (z : ℝ → Fin 4 → ℂ) :
    0 ≤ sqDistZariskiDim a b z ∧ sqDistZariskiDim a b z ≤ 6 := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h1_not_mem : (1 : MvPolynomial (Fin 6) ℂ) ∉ sqDistVanishingIdeal a b z := by
    intro h1
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff] at h1
    have hev := h1 (sqDistVec (z ((a + b) / 2))) ⟨(a + b) / 2, hmid, rfl⟩
    simp at hev
  have hnt : Nontrivial (MvPolynomial (Fin 6) ℂ ⧸ sqDistVanishingIdeal a b z) := by
    refine ⟨⟨0, 1, fun h01 => h1_not_mem ?_⟩⟩
    have hq : Ideal.Quotient.mk (sqDistVanishingIdeal a b z) 1 = 0 := by
      simpa using h01.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hC_zero : ringKrullDim ℂ = 0 := by
    have hle0 : Ring.KrullDimLE 0 ℂ := Ring.KrullDimLE.mk₀ fun P hP => by
      have hbot : P = ⊥ := by
        by_contra hne
        obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have h1 : (1 : ℂ) ∈ P := by
          have := P.mul_mem_left x⁻¹ hxP
          rwa [inv_mul_cancel₀ hx0] at this
        exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      rw [hbot]
      exact Ideal.bot_isMaximal
    exact (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := ℂ)).mp hle0
  refine ⟨@ringKrullDim_nonneg_of_nontrivial _ _ hnt, ?_⟩
  calc sqDistZariskiDim a b z
    _ ≤ ringKrullDim (MvPolynomial (Fin 6) ℂ) :=
        ringKrullDim_quotient_le (sqDistVanishingIdeal a b z)
    _ = 6 := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, hC_zero, zero_add]
        simp

/-! ### Similarity-Scaling Invariance of `sqDistZariskiDim` -/

private noncomputable def scaleSqDistAlgEquiv (c : ℂ) (hc : c ≠ 0) :
    MvPolynomial (Fin 6) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun e : Fin 6 => MvPolynomial.C c * MvPolynomial.X e))
    (MvPolynomial.aeval (fun e : Fin 6 => MvPolynomial.C c⁻¹ * MvPolynomial.X e))
    (MvPolynomial.algHom_ext fun e => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, ← mul_assoc,
          ← MvPolynomial.C_mul, inv_mul_cancel₀ hc, MvPolynomial.C_1, one_mul,
          AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun e => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, ← mul_assoc,
          ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul,
          AlgHom.id_apply])

private lemma aeval_scaleSqDistAlgEquiv (c : ℂ) (hc : c ≠ 0) (x : Fin 6 → ℂ)
    (f : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.aeval x (scaleSqDistAlgEquiv c hc f) =
      MvPolynomial.aeval (fun e => c * x e) f := by
  have hhom : (MvPolynomial.aeval x).comp (scaleSqDistAlgEquiv c hc).toAlgHom =
      MvPolynomial.aeval (fun e => c * x e) := by
    apply MvPolynomial.algHom_ext
    intro e
    change MvPolynomial.aeval x
        (MvPolynomial.aeval (fun e' : Fin 6 => MvPolynomial.C c * MvPolynomial.X e')
          (MvPolynomial.X e)) =
      MvPolynomial.aeval (fun e' : Fin 6 => c * x e') (MvPolynomial.X e)
    rw [MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp
  exact DFunLike.congr_fun hhom f

private lemma sqDistVec_scale {r : ℝ} (hr : 0 < r) (z : Fin 4 → ℂ) (e : Fin 6) :
    sqDistVec (fun i => (r : ℂ)⁻¹ * z i) e = (((r⁻¹ ^ 2 : ℝ)) : ℂ) * sqDistVec z e := by
  unfold sqDistVec
  have hdiff : (r : ℂ)⁻¹ * z (sqDistPair e).2 - (r : ℂ)⁻¹ * z (sqDistPair e).1 =
      (r : ℂ)⁻¹ * (z (sqDistPair e).2 - z (sqDistPair e).1) := by ring
  have hnorm : ‖(r : ℂ)⁻¹ * (z (sqDistPair e).2 - z (sqDistPair e).1)‖ =
      r⁻¹ * ‖z (sqDistPair e).2 - z (sqDistPair e).1‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [hdiff, hnorm]
  push_cast
  ring

/-- **Similarity Invariance of Squared-Distance Zariski Dimension (`0 sorry`):**
Homothetic rescaling of positions by `r⁻¹` (`r > 0`) and time by `α` (`α > 0`) induces a
`ℂ`-algebra automorphism of `ℂ[s₀, …, s₅]` identifying the squared-distance vanishing ideals,
and hence preserves `sqDistZariskiDim` identically. -/
theorem sqDistZariskiDim_similarity_eq {a b r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (z : ℝ → Fin 4 → ℂ) :
    sqDistZariskiDim (a * α) (b * α) (fun τ i => (r : ℂ)⁻¹ * z (τ / α) i) =
      sqDistZariskiDim a b z := by
  let Z : ℝ → Fin 4 → ℂ := fun τ i => (r : ℂ)⁻¹ * z (τ / α) i
  let c : ℂ := (((r⁻¹ ^ 2 : ℝ)) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hr.ne'))
  let φ := scaleSqDistAlgEquiv c hc
  have hmem : ∀ f : MvPolynomial (Fin 6) ℂ,
      f ∈ sqDistVanishingIdeal (a * α) (b * α) Z ↔ φ f ∈ sqDistVanishingIdeal a b z := by
    intro f
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff,
        sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · rintro hf x ⟨t, ht, rfl⟩
      dsimp only [Function.comp_apply]
      rw [aeval_scaleSqDistAlgEquiv]
      have htα : t * α ∈ Ioo (a * α) (b * α) :=
        ⟨mul_lt_mul_of_pos_right ht.1 hα, mul_lt_mul_of_pos_right ht.2 hα⟩
      have hvec : (fun e => c * sqDistVec (z t) e) = sqDistVec (Z (t * α)) := by
        ext e
        dsimp only [Z, c]
        rw [mul_div_cancel_right₀ t hα.ne', sqDistVec_scale hr]
      rw [hvec]
      exact hf (sqDistVec (Z (t * α))) ⟨t * α, htα, rfl⟩
    · rintro hf x ⟨τ, hτ, rfl⟩
      dsimp only [Function.comp_apply]
      have ht : τ / α ∈ Ioo a b :=
        ⟨(lt_div_iff₀ hα).mpr hτ.1, (div_lt_iff₀ hα).mpr hτ.2⟩
      have hvec : sqDistVec (Z τ) = fun e => c * sqDistVec (z (τ / α)) e := by
        ext e
        exact sqDistVec_scale hr (z (τ / α)) e
      rw [hvec, ← aeval_scaleSqDistAlgEquiv c hc]
      exact hf (sqDistVec (z (τ / α))) ⟨τ / α, ht, rfl⟩
  have hmap : sqDistVanishingIdeal a b z =
      (sqDistVanishingIdeal (a * α) (b * α) Z).map
        (φ.toRingEquiv : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 6) ℂ) := by
    ext g
    rw [Ideal.mem_map_iff_of_surjective
      (φ.toRingEquiv : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 6) ℂ)
      φ.toRingEquiv.surjective]
    constructor
    · intro hg
      refine ⟨φ.symm g, ?_, φ.apply_symm_apply g⟩
      rw [hmem]
      simpa using hg
    · rintro ⟨f, hf, rfl⟩
      exact (hmem f).mp hf
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv (sqDistVanishingIdeal (a * α) (b * α) Z)
      (sqDistVanishingIdeal a b z) φ.toRingEquiv hmap)

/-! ### Body-Label Permutation Invariance of `sqDistZariskiDim` (`0 sorry`) -/

/-- Symmetric edge-index lookup sending any pair `(i, j)` of distinct bodies in `Fin 4` to its
canonical edge index in `Fin 6`. -/
def sqDistEdgeIdx (i j : Fin 4) : Fin 6 :=
  match i, j with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

private lemma sqDistPair_fst_ne_snd (e : Fin 6) : (sqDistPair e).1 ≠ (sqDistPair e).2 := by
  fin_cases e <;> decide

private lemma sqDistEdgeIdx_sqDistPair (e : Fin 6) :
    sqDistEdgeIdx (sqDistPair e).1 (sqDistPair e).2 = e ∧
    sqDistEdgeIdx (sqDistPair e).2 (sqDistPair e).1 = e := by
  fin_cases e <;> decide

private lemma sqDistPair_sqDistEdgeIdx {i j : Fin 4} (hij : i ≠ j) :
    ((sqDistPair (sqDistEdgeIdx i j)).1 = i ∧ (sqDistPair (sqDistEdgeIdx i j)).2 = j) ∨
    ((sqDistPair (sqDistEdgeIdx i j)).1 = j ∧ (sqDistPair (sqDistEdgeIdx i j)).2 = i) := by
  fin_cases i <;> fin_cases j <;> simp_all [sqDistEdgeIdx, sqDistPair]

/-- Induced permutation of the 6 unordered edges `Fin 6` under relabeling the four bodies by
`σ : Equiv.Perm (Fin 4)`. -/
def sqDistEdgePerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun e := sqDistEdgeIdx (σ (sqDistPair e).1) (σ (sqDistPair e).2)
  invFun e := sqDistEdgeIdx (σ.symm (sqDistPair e).1) (σ.symm (sqDistPair e).2)
  left_inv e := by
    dsimp only
    have hne : σ (sqDistPair e).1 ≠ σ (sqDistPair e).2 :=
      σ.injective.ne (sqDistPair_fst_ne_snd e)
    rcases sqDistPair_sqDistEdgeIdx hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, σ.symm_apply_apply, σ.symm_apply_apply]
      exact (sqDistEdgeIdx_sqDistPair e).1
    · rw [h1, h2, σ.symm_apply_apply, σ.symm_apply_apply]
      exact (sqDistEdgeIdx_sqDistPair e).2
  right_inv e := by
    dsimp only
    have hne : σ.symm (sqDistPair e).1 ≠ σ.symm (sqDistPair e).2 :=
      σ.symm.injective.ne (sqDistPair_fst_ne_snd e)
    rcases sqDistPair_sqDistEdgeIdx hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, σ.apply_symm_apply, σ.apply_symm_apply]
      exact (sqDistEdgeIdx_sqDistPair e).1
    · rw [h1, h2, σ.apply_symm_apply, σ.apply_symm_apply]
      exact (sqDistEdgeIdx_sqDistPair e).2

private noncomputable def permSqDistAlgEquiv (π : Equiv.Perm (Fin 6)) :
    MvPolynomial (Fin 6) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun e : Fin 6 => MvPolynomial.X (π e)))
    (MvPolynomial.aeval (fun e : Fin 6 => MvPolynomial.X (π.symm e)))
    (MvPolynomial.algHom_ext fun e => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          π.apply_symm_apply, AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun e => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          π.symm_apply_apply, AlgHom.id_apply])

private lemma aeval_permSqDistAlgEquiv (π : Equiv.Perm (Fin 6)) (x : Fin 6 → ℂ)
    (f : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.aeval x (permSqDistAlgEquiv π f) =
      MvPolynomial.aeval (fun e => x (π e)) f := by
  have hhom : (MvPolynomial.aeval x).comp (permSqDistAlgEquiv π).toAlgHom =
      MvPolynomial.aeval (fun e => x (π e)) := by
    apply MvPolynomial.algHom_ext
    intro e
    change MvPolynomial.aeval x
        (MvPolynomial.aeval (fun e' : Fin 6 => MvPolynomial.X (π e')) (MvPolynomial.X e)) =
      MvPolynomial.aeval (fun e' : Fin 6 => x (π e')) (MvPolynomial.X e)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact DFunLike.congr_fun hhom f

private lemma sqDistVec_perm (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℂ) (e : Fin 6) :
    sqDistVec (fun i => z (σ i)) e = sqDistVec z (sqDistEdgePerm σ e) := by
  simp only [sqDistVec, sqDistEdgePerm, Equiv.coe_fn_mk]
  have hne : σ (sqDistPair e).1 ≠ σ (sqDistPair e).2 :=
    σ.injective.ne (sqDistPair_fst_ne_snd e)
  rcases sqDistPair_sqDistEdgeIdx hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, norm_sub_rev]

/-- **Body-Label Permutation Invariance of Squared-Distance Zariski Dimension (`0 sorry`):**
Relabeling the four bodies by any `σ : Equiv.Perm (Fin 4)` induces a coordinate permutation
`sqDistEdgePerm σ : Equiv.Perm (Fin 6)` on `ℂ[s₀, …, s₅]` identifying the squared-distance
vanishing ideals and preserving `sqDistZariskiDim` identically. -/
theorem sqDistZariskiDim_perm_eq (σ : Equiv.Perm (Fin 4)) (a b : ℝ)
    (z : ℝ → Fin 4 → ℂ) :
    sqDistZariskiDim a b (fun t i => z t (σ i)) = sqDistZariskiDim a b z := by
  let Z : ℝ → Fin 4 → ℂ := fun t i => z t (σ i)
  let π := sqDistEdgePerm σ
  let φ := permSqDistAlgEquiv π
  have hmem : ∀ f : MvPolynomial (Fin 6) ℂ,
      f ∈ sqDistVanishingIdeal a b Z ↔ φ f ∈ sqDistVanishingIdeal a b z := by
    intro f
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff,
        sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · rintro hf x ⟨t, ht, rfl⟩
      dsimp only [Function.comp_apply]
      rw [aeval_permSqDistAlgEquiv]
      have hvec : (fun e => sqDistVec (z t) (π e)) = sqDistVec (Z t) := by
        ext e; exact (sqDistVec_perm σ (z t) e).symm
      rw [hvec]
      exact hf (sqDistVec (Z t)) ⟨t, ht, rfl⟩
    · rintro hf x ⟨t, ht, rfl⟩
      dsimp only [Function.comp_apply]
      have hvec : sqDistVec (Z t) = fun e => sqDistVec (z t) (π e) := by
        ext e; exact sqDistVec_perm σ (z t) e
      rw [hvec, ← aeval_permSqDistAlgEquiv π]
      exact hf (sqDistVec (z t)) ⟨t, ht, rfl⟩
  have hmap : sqDistVanishingIdeal a b z =
      (sqDistVanishingIdeal a b Z).map
        (φ.toRingEquiv : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 6) ℂ) := by
    ext g
    rw [Ideal.mem_map_iff_of_surjective
      (φ.toRingEquiv : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 6) ℂ)
      φ.toRingEquiv.surjective]
    constructor
    · intro hg
      refine ⟨φ.symm g, ?_, φ.apply_symm_apply g⟩
      rw [hmem]
      simpa using hg
    · rintro ⟨f, hf, rfl⟩
      exact (hmem f).mp hf
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv (sqDistVanishingIdeal a b Z)
      (sqDistVanishingIdeal a b z) φ.toRingEquiv hmap)

/-! ### Unconditional Proof of Dimension Zero (`sqDistZariskiDim ≤ 0 → HasConstantMutualDistancesC`) -/

private lemma vanishingIdeal_singleton_inj {σ k : Type*} [Field k] {x y : σ → k}
    (h : MvPolynomial.vanishingIdeal k ({x} : Set (σ → k)) =
         MvPolynomial.vanishingIdeal k ({y} : Set (σ → k))) : x = y := by
  funext i
  have hmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈
      MvPolynomial.vanishingIdeal k ({x} : Set (σ → k)) := by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  rw [h, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem
  exact hmem.symm

private lemma zeroLocus_finite_of_krullDim_le_zero (I : Ideal (MvPolynomial (Fin 6) ℂ))
    (hdim : ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ I) ≤ 0) :
    (MvPolynomial.zeroLocus ℂ I).Finite := by
  have hK : Ring.KrullDimLE 0 (MvPolynomial (Fin 6) ℂ ⧸ I) :=
    Ring.krullDimLE_iff.mpr (by simpa using hdim)
  have hmax : ∀ P ∈ I.minimalPrimes, P.IsMaximal :=
    (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal (I := I)).mp hK
  have hfin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin 6) ℂ) I
  let ptOf : (P : Ideal (MvPolynomial (Fin 6) ℂ)) → P ∈ I.minimalPrimes → (Fin 6 → ℂ) :=
    fun P hP => Classical.choose
      ((MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (I := P)).mp (hmax P hP))
  have hptOf_spec : ∀ P (hP : P ∈ I.minimalPrimes),
      P = MvPolynomial.vanishingIdeal ℂ ({ptOf P hP} : Set (Fin 6 → ℂ)) :=
    fun P hP => Classical.choose_spec
      ((MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (I := P)).mp (hmax P hP))
  have hsub : MvPolynomial.zeroLocus ℂ I ⊆
      (fun q : I.minimalPrimes => ptOf q.1 q.2) '' Set.univ := by
    intro x hx
    have hx_le : I ≤ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Fin 6 → ℂ)) := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hx f hf
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hx_le
    have hPmax : P.IsMaximal := hmax P hPmin
    have hxmax : (MvPolynomial.vanishingIdeal ℂ ({x} : Set (Fin 6 → ℂ))).IsMaximal :=
      inferInstance
    have hPeq : P = MvPolynomial.vanishingIdeal ℂ ({x} : Set (Fin 6 → ℂ)) :=
      hPmax.eq_of_le hxmax.ne_top hPle
    have hx_eq : ptOf P hPmin = x :=
      vanishingIdeal_singleton_inj ((hptOf_spec P hPmin).symm.trans hPeq)
    exact ⟨⟨P, hPmin⟩, trivial, hx_eq⟩
  have : Finite I.minimalPrimes := hfin.to_subtype
  exact (Set.toFinite _).subset hsub

private lemma subsingleton_of_preconnected_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hconn : IsPreconnected S) (hfin : S.Finite) : S.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hu : IsOpen (S \ {x})ᶜ := isOpen_compl_iff.mpr ((hfin.subset Set.sdiff_subset).isClosed)
  have hv : IsOpen ({x} : Set X)ᶜ := isOpen_compl_iff.mpr isClosed_singleton
  have hcov : S ⊆ (S \ {x})ᶜ ∪ ({x} : Set X)ᶜ := by
    intro z hz
    by_cases hzx : z = x
    · left; simp [hzx]
    · right; exact hzx
  have hnu : (S ∩ (S \ {x})ᶜ).Nonempty := ⟨x, hx, by simp⟩
  have hnv : (S ∩ ({x} : Set X)ᶜ).Nonempty := ⟨y, hy, Ne.symm hxy⟩
  rcases hconn _ _ hu hv hcov hnu hnv with ⟨z, hzS, hzu, hzv⟩
  exact hzu ⟨hzS, hzv⟩

/-- **Unconditional Zariski Dimension-Zero Bridge (`manuscript/main.tex` Section 2):**
For any Newtonian four-body solution `z` on `(a, b)`, if the complex Zariski Krull dimension
`sqDistZariskiDim a b z` of the squared-distance closure in `ℂ⁶` is `≤ 0`, then all pairwise
mutual distances `‖z t j - z t i‖` are constant across `(a, b)`. -/
theorem sqDistZariskiDim_le_zero_imp_constant_distances
    {G : ℝ} {m : Fin 4 → ℝ} {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hdim : sqDistZariskiDim a b z ≤ 0) :
    HasConstantMutualDistancesC a b z := by
  let S : Set (Fin 6 → ℂ) := (sqDistVec ∘ z) '' Ioo a b
  have hcont_z : ContinuousOn z (Ioo a b) :=
    continuousOn_pi.mpr fun i t ht =>
      (hSol.hasDeriv_pos t ht i).continuousAt.continuousWithinAt
  have hcont_sq : Continuous sqDistVec :=
    continuous_pi fun e =>
      Complex.continuous_ofReal.comp
        (((continuous_apply (sqDistPair e).2).sub (continuous_apply (sqDistPair e).1)).norm.pow 2)
  have hconn : IsPreconnected S :=
    isPreconnected_Ioo.image (sqDistVec ∘ z) (hcont_sq.comp_continuousOn hcont_z)
  have hsub_zero : S ⊆ MvPolynomial.zeroLocus ℂ (sqDistVanishingIdeal a b z) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le S
  have hfin : S.Finite :=
    (zeroLocus_finite_of_krullDim_le_zero (sqDistVanishingIdeal a b z) hdim).subset hsub_zero
  have hsing : S.Subsingleton := subsingleton_of_preconnected_finite hconn hfin
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := by
    dsimp only [t₀]
    exact ⟨by linarith [hSol.hab], by linarith [hSol.hab]⟩
  refine ⟨fun i j => ‖z t₀ j - z t₀ i‖, fun t ht i j => ?_⟩
  have hvec_eq : sqDistVec (z t) = sqDistVec (z t₀) :=
    hsing ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩
  have hedge : ∀ e : Fin 6,
      ‖z t (sqDistPair e).2 - z t (sqDistPair e).1‖ =
      ‖z t₀ (sqDistPair e).2 - z t₀ (sqDistPair e).1‖ := by
    intro e
    have he := Complex.ofReal_injective (congrFun hvec_eq e)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have h01 := hedge 0; have h02 := hedge 1; have h03 := hedge 2
  have h12 := hedge 3; have h13 := hedge 4; have h23 := hedge 5
  dsimp only [sqDistPair] at h01 h02 h03 h12 h13 h23
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h02 h03 h12 h13 h23
  simp at h01 h02 h03 h12 h13 h23
  fin_cases i <;> fin_cases j <;> dsimp only
  · simp
  · exact h01
  · exact h02
  · exact h03
  · rw [norm_sub_rev (z t _) (z t _), norm_sub_rev (z t₀ _) (z t₀ _)]; exact h01
  · simp
  · exact h12
  · exact h13
  · rw [norm_sub_rev (z t _) (z t _), norm_sub_rev (z t₀ _) (z t₀ _)]; exact h02
  · rw [norm_sub_rev (z t _) (z t _), norm_sub_rev (z t₀ _) (z t₀ _)]; exact h12
  · simp
  · exact h23
  · rw [norm_sub_rev (z t _) (z t _), norm_sub_rev (z t₀ _) (z t₀ _)]; exact h03
  · rw [norm_sub_rev (z t _) (z t _), norm_sub_rev (z t₀ _) (z t₀ _)]; exact h13
  · rw [norm_sub_rev (z t _) (z t _), norm_sub_rev (z t₀ _) (z t₀ _)]; exact h23
  · simp

/-- Exhaustive integer/Krull-dimension stratification for `d ≤ 3` in `WithBot ℕ∞`. -/
lemma withBot_enat_le_three_cases {d : WithBot ℕ∞} (h3 : d ≤ 3) :
    d ≤ 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  cases d with
  | bot => exact Or.inl bot_le
  | coe x =>
    cases x with
    | top =>
      exfalso
      exact absurd h3 (by decide)
    | coe n =>
      match n with
      | 0 => exact Or.inl le_rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => exact Or.inr (Or.inr (Or.inr rfl))
      | m + 4 =>
        exfalso
        have hge : (((4 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((m + 4 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))
        have h43 : (4 : WithBot ℕ∞) ≤ 3 := hge.trans h3
        exact absurd h43 (by decide)

/-! ## 2. Equal-Mass Positive-Dimension Closure Interface & Main Reduction -/

/-- Explicit interface bundling the positive-dimension algebraic-geometric exclusions (`d ∈ {1, 2, 3}`)
and order-59 velocity-fiber bound (`d ≤ 3`) in terms of the genuine complex Zariski Krull dimension
`sqDistZariskiDim a b z` under the exact normalizations of `saari_equal_mass.tex`:
`G = 1`, unit masses `m = (1, 1, 1, 1)`, centered positions `c(z) = 0`, and unit moment of inertia
`I(z) = 1`.
Note that:
- Reduction from arbitrary `G > 0`, `m₀ > 0`, `I₀ > 0`, and arbitrary center-of-mass motion is
  proved unconditionally inside Lean via `center_of_mass_reduction`, `similarity_reduction`, and
  `sqDistZariskiDim_similarity_eq`!
- `d ≤ 0` is **not** assumed here: it is proved unconditionally by
  `sqDistZariskiDim_le_zero_imp_constant_distances` + `relativeEquilibriumC_of_constant_distances`!
- `54 ≤ U(z)²` for unit-inertia unit masses is supplied automatically by `equal_mass_K_ge_54`! -/
structure EqualMassPositiveDimClosure : Prop where
  /-- Velocity-fiber Zariski dimension bound `dim_ℂ Z ≤ 3` (`manuscript/main.tex` Section
  `sec:affine-dependence`, `saari_equal_mass.tex` Section `sec:d3-exclusion`) under `G = 1`,
  `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`. -/
  dim_le_three : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z ≤ 3
  /-- Exclusion of `d = 1` (`saari_equal_mass.tex` Section `sec:cubic-root-finite-triangle` /
  `sec:d1-exclusion-all-degrees` and `manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`)
  under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`, receiving `54 ≤ U(z)²` automatically. -/
  no_dim_one : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Exclusion of `d = 2` (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`,
  `saari_equal_mass.tex`) under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`. -/
  no_dim_two : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 2 → False
  /-- Exclusion of `d = 3` (`manuscript/main.tex` Section `sec:no-dimension-three`,
  `saari_equal_mass.tex` Section `sec:d3-exclusion`) under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`,
  `I(z) = 1`. -/
  no_dim_three : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 3 → False

/-- **Top-Level Equal-Mass Reduction Theorem (`0 sorry`):**
Given `EqualMassPositiveDimClosure` (stated purely for normalized `G = 1, m = (1, 1, 1, 1), I = 1`
orbits), `SaariPlanarFourEqualMass` holds in Euclidean `Plane = ℝ²` for all `G > 0`, `m₀ > 0`, and
`a < b`. -/
theorem saari_planar_four_equal_mass_of_positive_dim
    (H : EqualMassPositiveDimClosure) :
    SaariPlanarFourEqualMass := by
  intro G m₀ a b q v hSol hConst
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  let z : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (v t i)
  have hSolC : IsNewtonianSolutionC G (fun _ => m₀) a b z w := by
    refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact hSol.collisionFree t ht (planeEquivComplex.injective hij)
    · intro t ht i
      exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_pos t ht i)
    · intro t ht i
      have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_vel t ht i)
      have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G (fun _ => m₀) (q t) i) =
          newtonianAccelC G (fun _ => m₀) (z t) i :=
        planeEquivComplex_newtonianAccel G (fun _ => m₀) (q t) i
      rw [← hacc]
      exact hd
  rcases hConst with ⟨I₀, hI₀_plane⟩
  obtain ⟨hSol0, hcent0, _, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSolC
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC (fun _ => m₀) (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC (fun _ => m₀) (w t)
  have hI0 : ∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => m₀) (z₀ t) = I₀ := fun t ht => by
    rw [hI0_eq t]
    simpa [z, planeEquivComplex_momentOfInertia] using hI₀_plane t ht
  rcases constant_inertia_phase_bounds (by decide : 2 ≤ 4) hSol0 hcent0 hI0 with
    ⟨hI₀_pos, _, _, _, _, _⟩
  -- Normalize G = 1, m = (1, 1, 1, 1), I = 1 via similarity_reduction
  have hm₀_pos : 0 < m₀ := hSol0.hm 0
  let μ : ℝ := m₀⁻¹
  have hμ : 0 < μ := inv_pos.mpr hm₀_pos
  let r : ℝ := Real.sqrt (μ * I₀)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hμ hI₀_pos)
  have hr_sq : r ^ 2 = μ * I₀ := Real.sq_sqrt (mul_pos hμ hI₀_pos).le
  obtain ⟨hα_pos, hSolN, hcentN, hIN_scale, hRE_sim⟩ :=
    similarity_reduction hSol0 hcent0 hμ hr
  let α : ℝ := Real.sqrt (G / (μ * r ^ 3))
  let Z : ℝ → Fin 4 → ℂ := fun τ i => (r : ℂ)⁻¹ * z₀ (τ / α) i
  let W : ℝ → Fin 4 → ℂ := fun τ i => (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * w₀ (τ / α) i
  have hm_unit : (fun _ : Fin 4 => μ * m₀) = fun _ => (1 : ℝ) := by
    ext _; exact inv_mul_cancel₀ hm₀_pos.ne'
  have hSolN' : IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) (a * α) (b * α) Z W := by
    simpa [hm_unit] using hSolN
  have hcentN' : ∀ τ, centerOfMassC (fun _ => (1 : ℝ)) (Z τ) = 0 := by
    simpa [hm_unit] using hcentN
  have hIN1 : ∀ τ ∈ Ioo (a * α) (b * α), momentOfInertiaC (fun _ => (1 : ℝ)) (Z τ) = 1 := by
    intro τ hτ
    have hmem : τ / α ∈ Ioo a b :=
      ⟨(lt_div_iff₀ hα_pos).mpr hτ.1, (div_lt_iff₀ hα_pos).mpr hτ.2⟩
    have hsc := hIN_scale τ
    rw [hm_unit] at hsc
    rw [hsc, hI0 (τ / α) hmem, hr_sq]
    field_simp [hμ.ne', hI₀_pos.ne']
  have hU54 : ∀ τ ∈ Ioo (a * α) (b * α),
      54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (Z τ) ^ 2 := by
    intro τ hτ
    have hK := equal_mass_K_ge_54 (Z τ) (hSolN'.collisionFree τ hτ)
    rw [hIN1 τ hτ, one_mul] at hK
    exact hK
  have hREN : IsRelativeEquilibriumC (fun _ => (1 : ℝ)) (a * α) (b * α) Z := by
    have hd_le3 := H.dim_le_three (a * α) (b * α) Z W hSolN' hcentN' hIN1
    rcases withBot_enat_le_three_cases hd_le3 with hd0 | hd1 | hd2 | hd3
    · rcases sqDistZariskiDim_le_zero_imp_constant_distances hSolN' hd0 with ⟨dmat, hdmat⟩
      exact relativeEquilibriumC_of_constant_distances (by decide) hSolN' dmat hdmat
    · exact False.elim (H.no_dim_one (a * α) (b * α) Z W hSolN' hcentN' hIN1 hU54 hd1)
    · exact False.elim (H.no_dim_two (a * α) (b * α) Z W hSolN' hcentN' hIN1 hd2)
    · exact False.elim (H.no_dim_three (a * α) (b * α) Z W hSolN' hcentN' hIN1 hd3)
  have hREN_orig : IsRelativeEquilibriumC (fun _ => μ * m₀) (a * α) (b * α) Z := by
    rwa [hm_unit]
  have hREC : IsRelativeEquilibriumC (fun _ => m₀) a b z :=
    hRE_cm.mp (hRE_sim.mp hREN_orig)
  rcases hREC with ⟨t₀, ht₀, ω, hrot⟩
  refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
  apply planeEquivComplex.injective
  simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, z] using hrot t ht i

/-- **Global (`t ∈ ℝ`) Planar Four-Equal-Mass Saari Theorem (`saari_equal_mass.tex`):**
Given `EqualMassPositiveDimClosure`, every complete collision-free planar four-equal-mass solution
on `ℝ` with constant center-of-mass moment of inertia is a global `SO(2)` relative equilibrium with
`ω ≠ 0` and uniform linear center-of-mass motion across all `t ∈ ℝ`. -/
theorem saari_planar_four_equal_mass_global_of_positive_dim
    (H : EqualMassPositiveDimClosure) :
    SaariPlanarFourEqualMassGlobal :=
  saariPlanarFourEqualMass_imp_global (saari_planar_four_equal_mass_of_positive_dim H)

/-! ## 3. All-Positive-Masses Positive-Dimension Closure Interface & Main Reduction -/

/-- Explicit interface bundling the positive-dimension algebraic-geometric stages (`d ∈ {1, 2, 3}`)
and velocity-fiber dimension bound (`d ≤ 3`) of `manuscript/main.tex` in terms of the genuine
complex Zariski Krull dimension `sqDistZariskiDim a b z` under the exact normalizations of the
manuscript (`G = 1`, `totalMass m = 1`, `c(z) = 0`, `I(z) = 1`; and `m = (1, 1, 1, 1), I(z) = 1`
in the equal-mass subcases):
- Reduction from arbitrary `G > 0`, arbitrary total mass `M > 0`, arbitrary `I₀ > 0`, and arbitrary
  center-of-mass drift is discharged **unconditionally** inside Lean via `center_of_mass_reduction`,
  `similarity_reduction`, and `sqDistZariskiDim_similarity_eq`;
- `d ≤ 0` is discharged **unconditionally** inside Lean by
  `sqDistZariskiDim_le_zero_imp_constant_distances` + `relativeEquilibriumC_of_constant_distances`;
- `d = 1` at equal masses automatically receives the proved physical lower bound `54 ≤ U²`;
- `d = 2` on the full 14-vertex double cover `Bool × CircularMultiEdge` of all 7 multi-edge
  circular-plane points (4 singletons + 3 double-pairs) is reduced to equal unit masses inside Lean
  by `seven_point_divisor_forces_equal_masses` + `similarity_reduction`! -/
structure FourBodyPositiveDimClosure : Prop where
  /-- Velocity-fiber Zariski dimension bound `dim_ℂ Z ≤ 3` (`manuscript/main.tex` Section
  `sec:affine-dependence`) under `G = 1`,
  `totalMass m = 1`, `c(z) = 0`, `I(z) = 1`. -/
  dim_le_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z ≤ 3
  /-- Exclusion of `d = 1` for four equal unit masses (`sec:equal-mass-no-orbit-curve`) under
  `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`, receiving `54 ≤ U(z)²` automatically. -/
  no_dim_one_equal_mass : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Exclusion of `d = 1` across the unequal-mass strata (`manuscript/main.tex`) under `G = 1`,
  `totalMass m = 1`, `c(z) = 0`, `I(z) = 1`. -/
  no_dim_one_unequal_mass : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    ¬ (m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3) →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z = 1 → False
  /-- Existence of a nonempty conjugation-invariant `m`-orthogonally connected pairing divisor
  `D ⊆ Bool × CircularMultiEdge` on the 14-vertex double cover of all 7 multi-edge circular points
  (`sec:orbit-surface-circular-projections` + `sec:surface-forces-equal-masses`) under `G = 1`,
  `totalMass m = 1`, `c(z) = 0`, `I(z) = 1`. Note that singleton exclusion and equal-mass forcing
  are deduced inside Lean by `seven_point_divisor_forces_equal_masses`! -/
  dim_two_pairing_divisor : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z = 2 →
    ∃ D : Set (Bool × CircularMultiEdge), D.Nonempty ∧ (∀ x ∈ D, (!x.1, x.2) ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen
        (doubleCoverAdj (fun c₁ c₂ => c₁ ≠ c₂ ∧
          massInner m (massCenteredInd m (circularMultiEdgeSet c₁))
            (massCenteredInd m (circularMultiEdgeSet c₂)) = 0)) x y)
  /-- Exclusion of `d = 2` at equal unit masses (`sec:no-equal-mass-orbit-surface`) under
  `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`. -/
  no_dim_two_equal_mass : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 2 → False
  /-- Exclusion of `d = 3` for all positive masses (`sec:no-dimension-three`) under `G = 1`,
  `totalMass m = 1`, `c(z) = 0`, `I(z) = 1`. -/
  no_dim_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z = 3 → False

private lemma quarter_mass_of_unit_mass {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w)
    (hcent : ∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) :
    ∃ (a' b' : ℝ) (Z W : ℝ → Fin 4 → ℂ),
      totalMass (fun _ : Fin 4 => (1 / 4 : ℝ)) = 1 ∧
      IsNewtonianSolutionC 1 (fun _ => (1 / 4 : ℝ)) a' b' Z W ∧
      (∀ τ, centerOfMassC (fun _ => (1 / 4 : ℝ)) (Z τ) = 0) ∧
      (∀ τ ∈ Ioo a' b', momentOfInertiaC (fun _ => (1 / 4 : ℝ)) (Z τ) = 1) ∧
      sqDistZariskiDim a' b' Z = sqDistZariskiDim a b z := by
  let μ : ℝ := 1 / 4
  let r : ℝ := 1 / 2
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hr : 0 < r := by dsimp [r]; norm_num
  obtain ⟨hα, hSolQ, hcentQ, hIQ, _⟩ := similarity_reduction hSol hcent hμ hr
  let α : ℝ := Real.sqrt (1 / (μ * r ^ 3))
  let Z : ℝ → Fin 4 → ℂ := fun τ i => (r : ℂ)⁻¹ * z (τ / α) i
  let W : ℝ → Fin 4 → ℂ := fun τ i => (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * w (τ / α) i
  have hmQ : (fun _ : Fin 4 => μ * 1) = fun _ => (1 / 4 : ℝ) := by ext _; dsimp [μ]; ring
  have htotQ : totalMass (fun _ : Fin 4 => (1 / 4 : ℝ)) = 1 := by
    unfold totalMass; rw [Fin.sum_univ_four]; norm_num
  refine ⟨a * α, b * α, Z, W, htotQ, ?_, ?_, ?_, sqDistZariskiDim_similarity_eq hr hα z⟩
  · rwa [hmQ] at hSolQ
  · intro τ; have h := hcentQ τ; rwa [hmQ] at h
  · intro τ hτ
    have hmem : τ / α ∈ Ioo a b :=
      ⟨(lt_div_iff₀ hα).mpr hτ.1, (div_lt_iff₀ hα).mpr hτ.2⟩
    have hsc := hIQ τ
    rw [hmQ] at hsc
    rw [hsc, hI (τ / α) hmem]
    dsimp [μ, r]
    norm_num

private lemma unit_mass_of_quarter_mass {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 (fun _ => (1 / 4 : ℝ)) a b z w)
    (hcent : ∀ t, centerOfMassC (fun _ => (1 / 4 : ℝ)) (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 / 4 : ℝ)) (z t) = 1) :
    ∃ (a' b' : ℝ) (Z W : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a' b' Z W ∧
      (∀ τ, centerOfMassC (fun _ => (1 : ℝ)) (Z τ) = 0) ∧
      (∀ τ ∈ Ioo a' b', momentOfInertiaC (fun _ => (1 : ℝ)) (Z τ) = 1) ∧
      (∀ τ ∈ Ioo a' b', 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (Z τ) ^ 2) ∧
      sqDistZariskiDim a' b' Z = sqDistZariskiDim a b z := by
  let μ : ℝ := 4
  let r : ℝ := 2
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hr : 0 < r := by dsimp [r]; norm_num
  obtain ⟨hα, hSolU, hcentU, hIU, _⟩ := similarity_reduction hSol hcent hμ hr
  let α : ℝ := Real.sqrt (1 / (μ * r ^ 3))
  let Z : ℝ → Fin 4 → ℂ := fun τ i => (r : ℂ)⁻¹ * z (τ / α) i
  let W : ℝ → Fin 4 → ℂ := fun τ i => (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * w (τ / α) i
  have hmU : (fun _ : Fin 4 => μ * (1 / 4)) = fun _ => (1 : ℝ) := by ext _; dsimp [μ]; norm_num
  have hSolU' : IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) (a * α) (b * α) Z W := by
    rwa [hmU] at hSolU
  have hcentU' : ∀ τ, centerOfMassC (fun _ => (1 : ℝ)) (Z τ) = 0 := by
    intro τ; have h := hcentU τ; rwa [hmU] at h
  have hIU' : ∀ τ ∈ Ioo (a * α) (b * α), momentOfInertiaC (fun _ => (1 : ℝ)) (Z τ) = 1 := by
    intro τ hτ
    have hmem : τ / α ∈ Ioo a b :=
      ⟨(lt_div_iff₀ hα).mpr hτ.1, (div_lt_iff₀ hα).mpr hτ.2⟩
    have hsc := hIU τ
    rw [hmU] at hsc
    rw [hsc, hI (τ / α) hmem]
    dsimp [μ, r]
    norm_num
  have hU54 : ∀ τ ∈ Ioo (a * α) (b * α),
      54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (Z τ) ^ 2 := by
    intro τ hτ
    have hK := equal_mass_K_ge_54 (Z τ) (hSolU'.collisionFree τ hτ)
    rw [hIU' τ hτ, one_mul] at hK
    exact hK
  exact ⟨a * α, b * α, Z, W, hSolU', hcentU', hIU', hU54, sqDistZariskiDim_similarity_eq hr hα z⟩

/-- Canonical restriction from `FourBodyPositiveDimClosure` to `EqualMassPositiveDimClosure`
via similarity rescaling between `m = (1, 1, 1, 1), I = 1` and `m = (1/4, 1/4, 1/4, 1/4), I = 1`. -/
theorem FourBodyPositiveDimClosure.toEqualMassPositiveDimClosure
    (H : FourBodyPositiveDimClosure) : EqualMassPositiveDimClosure where
  dim_le_three a b z w hSol hcent hI := by
    rcases quarter_mass_of_unit_mass hSol hcent hI with
      ⟨a', b', Z, W, htotQ, hSolQ, hcentQ, hIQ, hdim⟩
    rw [← hdim]
    exact H.dim_le_three (fun _ => (1 / 4 : ℝ)) a' b' Z W htotQ hSolQ hcentQ hIQ
  no_dim_one := H.no_dim_one_equal_mass
  no_dim_two := H.no_dim_two_equal_mass
  no_dim_three a b z w hSol hcent hI hd3 := by
    rcases quarter_mass_of_unit_mass hSol hcent hI with
      ⟨a', b', Z, W, htotQ, hSolQ, hcentQ, hIQ, hdim⟩
    rw [hd3] at hdim
    exact H.no_dim_three (fun _ => (1 / 4 : ℝ)) a' b' Z W htotQ hSolQ hcentQ hIQ hdim

private lemma equal_masses_eq_quarter_of_totalMass_one {m : Fin 4 → ℝ}
    (htot : totalMass m = 1) (heq : m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3) :
    m = fun _ => (1 / 4 : ℝ) := by
  have hsum : m 0 + m 1 + m 2 + m 3 = 1 := by
    unfold totalMass at htot
    rwa [Fin.sum_univ_four] at htot
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> linarith [heq.1, heq.2.1, heq.2.2]

/-- **Top-Level Planar Four-Body Saari Reduction Theorem (`0 sorry`):**
Given `FourBodyPositiveDimClosure` (stated purely for normalized `G = 1, totalMass m = 1, I = 1`
orbits), `SaariPlanarFourBody` (`SaariConjecturePlanar 4`) holds in Euclidean `Plane = ℝ²` for all
`G > 0`, all positive mass vectors `m : Fin 4 → ℝ`, and all `a < b`. -/
theorem saari_planar_four_body_of_positive_dim
    (H : FourBodyPositiveDimClosure) :
    SaariPlanarFourBody := by
  rw [SaariPlanarFourBody, saariConjecturePlanar_iff_complex 4]
  intro G m a b z w hSol hConst
  rcases hConst with ⟨I₀, hI₀⟩
  obtain ⟨hSol0, hcent0, _, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSol
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC m (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC m (w t)
  have hI0 : ∀ t ∈ Ioo a b, momentOfInertiaC m (z₀ t) = I₀ := fun t ht => by
    rw [hI0_eq t, hI₀ t ht]
  rcases constant_inertia_phase_bounds (by decide : 2 ≤ 4) hSol0 hcent0 hI0 with
    ⟨hI₀_pos, _, _, _, _, _⟩
  have hM_pos : 0 < totalMass m := totalMass_pos hSol0.hm
  let μ : ℝ := (totalMass m)⁻¹
  have hμ : 0 < μ := inv_pos.mpr hM_pos
  let r : ℝ := Real.sqrt (μ * I₀)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hμ hI₀_pos)
  have hr_sq : r ^ 2 = μ * I₀ := Real.sq_sqrt (mul_pos hμ hI₀_pos).le
  obtain ⟨hα_pos, hSol1, hcent1, hI1_scale, hRE_sim⟩ :=
    similarity_reduction hSol0 hcent0 hμ hr
  let α : ℝ := Real.sqrt (G / (μ * r ^ 3))
  let m₁ : Fin 4 → ℝ := fun i => μ * m i
  let Z₁ : ℝ → Fin 4 → ℂ := fun τ i => (r : ℂ)⁻¹ * z₀ (τ / α) i
  let W₁ : ℝ → Fin 4 → ℂ := fun τ i => (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * w₀ (τ / α) i
  have htot1 : totalMass m₁ = 1 := by
    unfold totalMass m₁
    rw [← mul_sum]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hI1 : ∀ τ ∈ Ioo (a * α) (b * α), momentOfInertiaC m₁ (Z₁ τ) = 1 := by
    intro τ hτ
    have hmem : τ / α ∈ Ioo a b :=
      ⟨(lt_div_iff₀ hα_pos).mpr hτ.1, (div_lt_iff₀ hα_pos).mpr hτ.2⟩
    rw [hI1_scale τ, hI0 (τ / α) hmem, hr_sq]
    field_simp [hμ.ne', hI₀_pos.ne']
  have hRE1 : IsRelativeEquilibriumC m₁ (a * α) (b * α) Z₁ := by
    have hd_le3 := H.dim_le_three m₁ (a * α) (b * α) Z₁ W₁ htot1 hSol1 hcent1 hI1
    rcases withBot_enat_le_three_cases hd_le3 with hd0 | hd1 | hd2 | hd3
    · -- d ≤ 0: Discharged unconditionally via Nullstellensatz + constant-distance rigidity
      rcases sqDistZariskiDim_le_zero_imp_constant_distances hSol1 hd0 with ⟨dmat, hdmat⟩
      exact relativeEquilibriumC_of_constant_distances (by decide) hSol1 dmat hdmat
    · -- d = 1: Equal vs unequal positive masses
      by_cases heq : m₁ 0 = m₁ 1 ∧ m₁ 1 = m₁ 2 ∧ m₁ 2 = m₁ 3
      · have hm_q := equal_masses_eq_quarter_of_totalMass_one htot1 heq
        have hSolQ : IsNewtonianSolutionC 1 (fun _ => (1 / 4 : ℝ)) (a * α) (b * α) Z₁ W₁ := by
          rwa [← hm_q]
        have hcentQ : ∀ τ, centerOfMassC (fun _ => (1 / 4 : ℝ)) (Z₁ τ) = 0 := by
          rwa [← hm_q]
        have hIQ : ∀ τ ∈ Ioo (a * α) (b * α),
            momentOfInertiaC (fun _ => (1 / 4 : ℝ)) (Z₁ τ) = 1 := by
          rwa [← hm_q]
        rcases unit_mass_of_quarter_mass hSolQ hcentQ hIQ with
          ⟨a₂, b₂, Z₂, W₂, hSolU, hcentU, hIU, hU54, hdimU⟩
        rw [hd1] at hdimU
        exact False.elim (H.no_dim_one_equal_mass a₂ b₂ Z₂ W₂ hSolU hcentU hIU hU54 hdimU)
      · exact False.elim
          (H.no_dim_one_unequal_mass m₁ (a * α) (b * α) Z₁ W₁ htot1 heq hSol1 hcent1 hI1 hd1)
    · -- d = 2: 7-point double-cover divisor rules out singletons and forces equal masses!
      obtain ⟨D, hne, hconj, hconn⟩ :=
        H.dim_two_pairing_divisor m₁ (a * α) (b * α) Z₁ W₁ htot1 hSol1 hcent1 hI1 hd2
      have ⟨_, heq⟩ := seven_point_divisor_forces_equal_masses hSol1.hm hne hconj hconn
      have hm_q := equal_masses_eq_quarter_of_totalMass_one htot1 heq
      have hSolQ : IsNewtonianSolutionC 1 (fun _ => (1 / 4 : ℝ)) (a * α) (b * α) Z₁ W₁ := by
        rwa [← hm_q]
      have hcentQ : ∀ τ, centerOfMassC (fun _ => (1 / 4 : ℝ)) (Z₁ τ) = 0 := by
        rwa [← hm_q]
      have hIQ : ∀ τ ∈ Ioo (a * α) (b * α),
          momentOfInertiaC (fun _ => (1 / 4 : ℝ)) (Z₁ τ) = 1 := by
        rwa [← hm_q]
      rcases unit_mass_of_quarter_mass hSolQ hcentQ hIQ with
        ⟨a₂, b₂, Z₂, W₂, hSolU, hcentU, hIU, _, hdimU⟩
      rw [hd2] at hdimU
      exact False.elim (H.no_dim_two_equal_mass a₂ b₂ Z₂ W₂ hSolU hcentU hIU hdimU)
    · -- d = 3: Excluded for all positive masses
      exact False.elim (H.no_dim_three m₁ (a * α) (b * α) Z₁ W₁ htot1 hSol1 hcent1 hI1 hd3)
  exact hRE_cm.mp (hRE_sim.mp hRE1)

/-- **Global (`t ∈ ℝ`) Planar Four-Body Saari Theorem (`manuscript/main.tex` Section `sec:proof-of-main-theorem`):**
Given `FourBodyPositiveDimClosure`, every complete collision-free planar four-body solution on `ℝ`
with constant center-of-mass moment of inertia is a global `SO(2)` relative equilibrium with
`ω ≠ 0` and uniform linear center-of-mass motion across all `t ∈ ℝ`. -/
theorem saari_planar_four_body_global_of_positive_dim
    (H : FourBodyPositiveDimClosure) :
    SaariConjecturePlanarGlobal 4 :=
  saariConjecturePlanar_imp_global (by decide) (saari_planar_four_body_of_positive_dim H)

/-! ## 4. Uniform Single-Instant Derivative-Test Corollary (`14 ≤ N_* ≤ 2^18 * 81^17`) -/

/-- Vanishing of the first `N` inertia derivatives at `t₀` implies vanishing of the first `M`
inertia derivatives for every `M ≤ N`. -/
lemma hasVanishingInertiaJet_anti {n : ℕ} {m : Fin n → ℝ} {M N : ℕ} {t₀ : ℝ}
    {q : ℝ → Fin n → Plane} (hMN : M ≤ N) (hN : HasVanishingInertiaJet m N t₀ q) :
    HasVanishingInertiaJet m M t₀ q :=
  fun k hk1 hkM => hN k hk1 (hkM.trans hMN)

/-- Monotonicity of uniform derivative-test orders: if order `M` suffices to force relative
equilibrium, then every larger order `N ≥ M` also suffices. -/
theorem isUniformInertiaJetOrder_mono {n M N : ℕ} (hMN : M ≤ N)
    (hM : IsUniformInertiaJetOrder n M) :
    IsUniformInertiaJetOrder n N :=
  fun G m a b q v hSol ⟨t₀, ht₀, hJetN⟩ =>
    hM G m a b q v hSol ⟨t₀, ht₀, hasVanishingInertiaJet_anti hMN hJetN⟩

/-- Explicit interface for the two jet-level ingredients of the Uniform Derivative-Test Corollary
(`manuscript/main.tex` Section `sec:finite-inertia-order`):
1. Gabrielov–Vorobjov / polynomial-vector-field Noetherian jet stabilization at order
   `2 ^ 18 * 81 ^ 17` (`upper_jet_stabilization`), and
2. Existence of a collision-free positive-mass four-body initial state with
   `I'(t₀) = ⋯ = I⁽¹³⁾(t₀) = 0` that is not a relative equilibrium (`not_uniform_order_13`). -/
structure FourBodyJetClosure : Prop where
  /-- Vanishing of the first `2^18 * 81^17` inertia derivatives at one collision-free instant forces
  constant moment of inertia across `(a, b)` (`manuscript/main.tex` Section `sec:proof-of-main-theorem`). -/
  upper_jet_stabilization : ∀ (G : ℝ) (m : Fin 4 → ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane),
    IsNewtonianSolution G m a b q v →
    (∃ t₀ ∈ Ioo a b, HasVanishingInertiaJet m (2 ^ 18 * 81 ^ 17) t₀ q) →
    HasConstantMomentOfInertia m a b q
  /-- Order `13` does not suffice uniformly (`manuscript/main.tex` Section `sec:proof-of-main-theorem`: explicit state with
  `I'(t₀) = ⋯ = I⁽¹³⁾(t₀) = 0` and `I⁽¹⁴⁾(t₀) ≠ 0`). -/
  not_uniform_order_13 : ¬ IsUniformInertiaJetOrder 4 13

/-- **Uniform Derivative-Test Corollary (`manuscript/main.tex` Section `sec:proof-of-main-theorem`, `0 sorry`):**
Given `FourBodyPositiveDimClosure` and `FourBodyJetClosure`, there exists a least uniform
single-instant inertia-jet cutoff `N_*` for the planar four-body problem, and it satisfies
`14 ≤ N_* ≤ 2^18 * 81^17`. -/
theorem saari_uniform_jet_cutoff_of_positive_dim
    (H : FourBodyPositiveDimClosure) (HJ : FourBodyJetClosure) :
    SaariUniformJetCutoffFourBody := by
  classical
  have hSaari : SaariPlanarFourBody := saari_planar_four_body_of_positive_dim H
  have hUpper : IsUniformInertiaJetOrder 4 (2 ^ 18 * 81 ^ 17) := by
    intro G m a b q v hSol hJet
    exact hSaari G m a b q v hSol (HJ.upper_jet_stabilization G m a b q v hSol hJet)
  have hex : ∃ N : ℕ, IsUniformInertiaJetOrder 4 N := ⟨2 ^ 18 * 81 ^ 17, hUpper⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun M hM => Nat.find_min hex hM, ?_,
    Nat.find_min' hex hUpper⟩
  by_contra hlt
  have hle13 : Nat.find hex ≤ 13 := by omega
  exact HJ.not_uniform_order_13 (isUniformInertiaJetOrder_mono hle13 (Nat.find_spec hex))

/-- Constructs `FourBodyJetClosure` from Binyamini's general 17-variable polynomial-ODE
multiplicity bound (`BinyaminiPolyJetBound17`, `Saari.JetFlow`) and the order-13 non-equilibrium
witness. -/
theorem FourBodyJetClosure.of_binyamini17
    (hBin : BinyaminiPolyJetBound17)
    (hNot13 : ¬ IsUniformInertiaJetOrder 4 13) :
    FourBodyJetClosure :=
  ⟨upper_jet_stabilization_of_binyamini17 hBin, hNot13⟩

/-- **Uniform Derivative-Test Corollary Reduced to Binyamini's Multiplicity Bound (`0 sorry`):**
Combines `saari_planar_four_body_of_positive_dim`, the 17-variable rotating-frame polynomial ODE
lift (`newtonian_lifts_to_jetFlow17`, `upper_jet_stabilization_of_binyamini17`), and the order-13
lower bound to establish `SaariUniformJetCutoffFourBody` (`14 ≤ N_* ≤ 2^18 * 81^17`). -/
theorem saari_uniform_jet_cutoff_of_binyamini17
    (H : FourBodyPositiveDimClosure)
    (hBin : BinyaminiPolyJetBound17)
    (hNot13 : ¬ IsUniformInertiaJetOrder 4 13) :
    SaariUniformJetCutoffFourBody :=
  saari_uniform_jet_cutoff_of_positive_dim H (FourBodyJetClosure.of_binyamini17 hBin hNot13)

/-! ## 5. Mass-Stratified Positive-Dimension Closure & Non-Singular Jet Boundary (`0 sorry`)

In `manuscript/main.tex` Section `sec:proof-of-main-theorem`, the `d = 1` unequal-mass
exclusion is not proved uniformly over unordered mass tuples; instead, up to body-label
permutation (`Equiv.Perm (Fin 4)`), positive four-body masses decompose into **four canonical
ordered unequal-mass strata**:
1. Triple-equal (`(a, a, a, b)` with `a ≠ b`: `sec:triple-mass-saari`),
2. Doubled-pair (`(a, a, b, b)` with `a < b`: `sec:doubled-mass-saari`),
3. Single-repeated (`(a, a, b, c)` with `a ≠ b`, `a ≠ c`, `b < c`: `sec:single-repetition-completion`),
4. Strictly distinct (`a < b < c < d`: `sec:distinct-mass-exclusion`),
and on every stratum `weighted_jensen_K_lower_bound` supplies the physical lower bound
`(pairMassWeightSum m)^3 ≤ U(z(t))^2` at `G = 1, totalMass m = 1, I(z(t)) = 1`.

Below we formalize `StratifiedFourBodyPositiveDimClosure` matching those exact four canonical
ordered strata (with the automatic Jensen bound) and prove inside Lean that it implies
`FourBodyPositiveDimClosure`, `SaariPlanarFourBody`, `SaariConjecturePlanarGlobal 4`, and
(together with `BinyaminiNonSingularJetBound17`) `SaariUniformJetCutoffFourBody`. -/

/-- Refined positive-dimension closure interface matching the exact five-stratum proof architecture
of `manuscript/main.tex` Section `sec:proof-of-main-theorem`, where each unequal-mass
`d = 1` stratum is assumed **only** in its canonical ordered mass presentation and automatically
receives the proved weighted Jensen lower bound `(pairMassWeightSum m)^3 ≤ U(z(t))^2`. -/
structure StratifiedFourBodyPositiveDimClosure : Prop where
  /-- Velocity-fiber Zariski dimension bound `dim_ℂ Z ≤ 3` (`manuscript/main.tex` Section
  `sec:affine-dependence`) under `G = 1`,
  `totalMass m = 1`, `c(z) = 0`, `I(z) = 1`. -/
  dim_le_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z ≤ 3
  /-- Stratum (1): Equal unit masses `(1, 1, 1, 1)` (`sec:equal-mass-no-orbit-curve`), receiving
  `54 ≤ U(z(t))^2` automatically. -/
  no_dim_one_equal_mass : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Stratum (2): Three equal masses and one distinct mass `m 0 = m 1 = m 2 ≠ m 3`
  (`sec:triple-mass-saari`), receiving `(pairMassWeightSum m)^3 ≤ U(z(t))^2` automatically. -/
  no_dim_one_triple_mass : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 ≠ m 3 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    (∀ t ∈ Ioo a b, (pairMassWeightSum m) ^ 3 ≤ potentialEnergyC 1 m (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Stratum (3): Two distinct equal-mass pairs `m 0 = m 1 < m 2 = m 3`
  (`sec:doubled-mass-saari`), receiving `(pairMassWeightSum m)^3 ≤ U(z(t))^2` automatically. -/
  no_dim_one_doubled_mass : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    m 0 = m 1 ∧ m 1 < m 2 ∧ m 2 = m 3 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    (∀ t ∈ Ioo a b, (pairMassWeightSum m) ^ 3 ≤ potentialEnergyC 1 m (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Stratum (4): Single repeated mass `m 0 = m 1`, `m 0 ≠ m 2`, `m 0 ≠ m 3`, `m 2 < m 3`
  (`sec:single-repetition-completion`), receiving `(pairMassWeightSum m)^3 ≤ U(z(t))^2` automatically. -/
  no_dim_one_single_repeated : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    m 0 = m 1 ∧ m 0 ≠ m 2 ∧ m 0 ≠ m 3 ∧ m 2 < m 3 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    (∀ t ∈ Ioo a b, (pairMassWeightSum m) ^ 3 ≤ potentialEnergyC 1 m (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Stratum (5): Strictly ordered distinct positive masses `m 0 < m 1 < m 2 < m 3`
  (`sec:distinct-mass-exclusion`), receiving `(pairMassWeightSum m)^3 ≤ U(z(t))^2` automatically. -/
  no_dim_one_distinct_ordered : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    m 0 < m 1 ∧ m 1 < m 2 ∧ m 2 < m 3 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    (∀ t ∈ Ioo a b, (pairMassWeightSum m) ^ 3 ≤ potentialEnergyC 1 m (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Existence of a nonempty conjugation-invariant `m`-orthogonally connected pairing divisor
  `D ⊆ Bool × CircularMultiEdge` on the 14-vertex double cover of all 7 multi-edge circular points
  (`sec:orbit-surface-circular-projections` + `sec:surface-forces-equal-masses`). -/
  dim_two_pairing_divisor : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z = 2 →
    ∃ D : Set (Bool × CircularMultiEdge), D.Nonempty ∧ (∀ x ∈ D, (!x.1, x.2) ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen
        (doubleCoverAdj (fun c₁ c₂ => c₁ ≠ c₂ ∧
          massInner m (massCenteredInd m (circularMultiEdgeSet c₁))
            (massCenteredInd m (circularMultiEdgeSet c₂)) = 0)) x y)
  /-- Exclusion of `d = 2` at equal unit masses (`sec:no-equal-mass-orbit-surface`). -/
  no_dim_two_equal_mass : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 2 → False
  /-- Exclusion of `d = 3` for all positive masses (`sec:no-dimension-three`). -/
  no_dim_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    totalMass m = 1 →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = 1) →
    sqDistZariskiDim a b z = 3 → False

/-- **Exhaustive Five-Stratum Reduction (`manuscript/main.tex` Section `sec:proof-of-main-theorem`, `0 sorry`):**
Combines `four_body_mass_strata_exhaustion`, `newtonian_perm_reduction`,
`sqDistZariskiDim_perm_eq`, and `weighted_jensen_K_lower_bound` to reduce arbitrary positive-mass
vectors to the four canonical ordered unequal-mass strata of `StratifiedFourBodyPositiveDimClosure`. -/
theorem StratifiedFourBodyPositiveDimClosure.toFourBodyPositiveDimClosure
    (H : StratifiedFourBodyPositiveDimClosure) :
    FourBodyPositiveDimClosure where
  dim_le_three := H.dim_le_three
  no_dim_one_equal_mass := H.no_dim_one_equal_mass
  no_dim_one_unequal_mass m a b z w htot hneq hSol hcent hI hd1 := by
    obtain ⟨σ, hstrata⟩ := four_body_mass_strata_exhaustion m
    let m' : Fin 4 → ℝ := fun i => m (σ i)
    let z' : ℝ → Fin 4 → ℂ := fun t i => z t (σ i)
    let w' : ℝ → Fin 4 → ℂ := fun t i => w t (σ i)
    obtain ⟨htot_eq, hcm_eq, hI_eq, _, hSol', _⟩ := newtonian_perm_reduction σ hSol
    have htot' : totalMass m' = 1 := htot_eq.trans htot
    have hcent' : ∀ t, centerOfMassC m' (z' t) = 0 := fun t => (hcm_eq (z t)).trans (hcent t)
    have hI' : ∀ t ∈ Ioo a b, momentOfInertiaC m' (z' t) = 1 :=
      fun t ht => (hI_eq (z t)).trans (hI t ht)
    have hd1' : sqDistZariskiDim a b z' = 1 := (sqDistZariskiDim_perm_eq σ a b z).trans hd1
    have hJensen' : ∀ t ∈ Ioo a b,
        (pairMassWeightSum m') ^ 3 ≤ potentialEnergyC 1 m' (z' t) ^ 2 := by
      intro t ht
      have hK := weighted_jensen_K_lower_bound (by decide : 2 ≤ 4) zero_lt_one hSol'.hm
        (z' t) (hSol'.collisionFree t ht)
      rw [one_pow, one_mul, htot', hI' t ht, one_mul, one_mul] at hK
      exact hK
    cases hstrata with
    | equal h01 h12 h23 =>
      have hall : ∀ i : Fin 4, m' i = m' 0 := by
        intro i
        fin_cases i
        · rfl
        · exact h01.symm
        · exact h12.symm.trans h01.symm
        · exact h23.symm.trans (h12.symm.trans h01.symm)
      have hm_const : ∀ j : Fin 4, m j = m' 0 := fun j => by
        have h := hall (σ.symm j)
        dsimp only [m'] at h
        rwa [σ.apply_symm_apply] at h
      exact hneq ⟨(hm_const 0).trans (hm_const 1).symm,
        (hm_const 1).trans (hm_const 2).symm,
        (hm_const 2).trans (hm_const 3).symm⟩
    | triple h01 h12 h23 =>
      exact H.no_dim_one_triple_mass m' a b z' w' htot' ⟨h01, h12, h23⟩ hSol' hcent' hI'
        hJensen' hd1'
    | doubled h01 h23 h02 =>
      exact H.no_dim_one_doubled_mass m' a b z' w' htot' ⟨h01, h01.symm.trans_lt h02, h23⟩ hSol'
        hcent' hI' hJensen' hd1'
    | singleRepeated h01 h02 h03 h23 =>
      exact H.no_dim_one_single_repeated m' a b z' w' htot' ⟨h01, h02, h03, h23⟩ hSol' hcent' hI'
        hJensen' hd1'
    | distinctOrdered h01 h12 h23 =>
      exact H.no_dim_one_distinct_ordered m' a b z' w' htot' ⟨h01, h12, h23⟩ hSol' hcent' hI'
        hJensen' hd1'
  dim_two_pairing_divisor := H.dim_two_pairing_divisor
  no_dim_two_equal_mass := H.no_dim_two_equal_mass
  no_dim_three := H.no_dim_three

/-- **Planar Four-Body Saari Theorem from Stratified Positive-Dimension Closure (`0 sorry`):**
Establishes `SaariPlanarFourBody` directly from `StratifiedFourBodyPositiveDimClosure`. -/
theorem saari_planar_four_body_of_stratified_closure
    (H : StratifiedFourBodyPositiveDimClosure) :
    SaariPlanarFourBody :=
  saari_planar_four_body_of_positive_dim H.toFourBodyPositiveDimClosure

/-- **Global (`t ∈ ℝ`) Planar Four-Body Saari Theorem from Stratified Closure (`0 sorry`):**
Establishes `SaariConjecturePlanarGlobal 4` directly from `StratifiedFourBodyPositiveDimClosure`. -/
theorem saari_planar_four_body_global_of_stratified_closure
    (H : StratifiedFourBodyPositiveDimClosure) :
    SaariConjecturePlanarGlobal 4 :=
  saari_planar_four_body_global_of_positive_dim H.toFourBodyPositiveDimClosure

/-- **Refined Uniform Derivative-Test Corollary (`14 ≤ N_* ≤ 2^18 * 81^17`, `0 sorry`):**
Establishes `SaariUniformJetCutoffFourBody` from the minimal external boundary:
`StratifiedFourBodyPositiveDimClosure`, `BinyaminiNonSingularJetBound17` (non-singular points only),
and the order-13 non-equilibrium witness `¬ IsUniformInertiaJetOrder 4 13`. -/
theorem saari_uniform_jet_cutoff_of_stratified_nonSingular_binyamini17
    (H : StratifiedFourBodyPositiveDimClosure)
    (hNonSing : BinyaminiNonSingularJetBound17)
    (hNot13 : ¬ IsUniformInertiaJetOrder 4 13) :
    SaariUniformJetCutoffFourBody :=
  saari_uniform_jet_cutoff_of_binyamini17
    H.toFourBodyPositiveDimClosure
    (binyaminiPolyJetBound17_of_nonSingular hNonSing)
    hNot13

end Saari
