import Saari.AlgebraicPillars
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.KrullDimension.Polynomial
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
     L98–107) via `Nat.find` from `FourBodyPositiveDimClosure` together with polynomial-jet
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
(`manuscript/main.tex` Section `sec:zariski-closure`). -/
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
four-body configurations (`manuscript/main.tex` Section `sec:gram-identity`, `saari_equal_mass.tex`
L874–903). -/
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
`sqDistZariskiDim a b z` for normalized centered `G = 1` equal-mass trajectories (`saari_equal_mass.tex`
and `manuscript/main.tex`).
Note that:
- `d ≤ 0` is **not** assumed here: it is proved unconditionally by
  `sqDistZariskiDim_le_zero_imp_constant_distances` + `relativeEquilibriumC_of_constant_distances`!
- `54 ≤ I(z) U(z)²` for unit masses is supplied automatically by `equal_mass_K_ge_54`! -/
structure EqualMassPositiveDimClosure : Prop where
  /-- Velocity-fiber Zariski dimension bound `dim_ℂ Z ≤ 3` (`manuscript/main.tex` Section
  `sec:zariski-closure`, `saari_equal_mass.tex` Section `sec:d3-exclusion`). -/
  dim_le_three : ∀ (m₀ a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    sqDistZariskiDim a b z ≤ 3
  /-- Exclusion of `d = 1` (`saari_equal_mass.tex` Section `sec:cubic-root-finite-triangle` /
  `sec:d1-exclusion-all-degrees` and `manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`). -/
  no_dim_one : ∀ (m₀ a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    (∀ t ∈ Ioo a b, 54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) (z t) *
      potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Exclusion of `d = 2` (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`,
  `saari_equal_mass.tex`). -/
  no_dim_two : ∀ (m₀ a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    sqDistZariskiDim a b z = 2 → False
  /-- Exclusion of `d = 3` (`manuscript/main.tex` Section `sec:no-dimension-three`,
  `saari_equal_mass.tex` Section `sec:d3-exclusion`). -/
  no_dim_three : ∀ (m₀ a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    sqDistZariskiDim a b z = 3 → False

/-- **Top-Level Equal-Mass Reduction Theorem (`0 sorry`):**
Given `EqualMassPositiveDimClosure`, `SaariPlanarFourEqualMass` holds in Euclidean `Plane = ℝ²`
for all `G > 0`, `m₀ > 0`, and `a < b`. -/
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
  have hConstC : HasConstantMomentOfInertiaC (fun _ => m₀) a b z := by
    rcases hConst with ⟨I₀, hI₀⟩
    exact ⟨I₀, fun t ht => by simpa [z, planeEquivComplex_momentOfInertia] using hI₀ t ht⟩
  obtain ⟨hSol1, _, _, hConst1, hRE_G⟩ := unit_gravity_reduction hSolC
  obtain ⟨hSol0, hcent0, _, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSol1
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC (fun _ => G * m₀) (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC (fun _ => G * m₀) (w t)
  have hConst0 : HasConstantMomentOfInertiaC (fun _ => G * m₀) a b z₀ := by
    rcases hConst1 hConstC with ⟨I₁, hI₁⟩
    exact ⟨I₁, fun t ht => by rw [hI0_eq t, hI₁ t ht]⟩
  have hK54 : ∀ t ∈ Ioo a b,
      54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) (z₀ t) *
        potentialEnergyC 1 (fun _ => (1 : ℝ)) (z₀ t) ^ 2 :=
    fun t ht => equal_mass_K_ge_54 (z₀ t) (hSol0.collisionFree t ht)
  have hRE0 : IsRelativeEquilibriumC (fun _ => G * m₀) a b z₀ := by
    have hd_le3 := H.dim_le_three (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0
    rcases withBot_enat_le_three_cases hd_le3 with hd0 | hd1 | hd2 | hd3
    · rcases sqDistZariskiDim_le_zero_imp_constant_distances hSol0 hd0 with ⟨r, hr⟩
      exact relativeEquilibriumC_of_constant_distances (by decide) hSol0 r hr
    · exact False.elim (H.no_dim_one (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0 hK54 hd1)
    · exact False.elim (H.no_dim_two (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0 hd2)
    · exact False.elim (H.no_dim_three (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0 hd3)
  have hREC : IsRelativeEquilibriumC (fun _ => m₀) a b z :=
    hRE_G.mp (hRE_cm.mp hRE0)
  rcases hREC with ⟨t₀, ht₀, ω, hrot⟩
  refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
  apply planeEquivComplex.injective
  simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, z] using hrot t ht i

/-- **Global (`t ∈ ℝ`) Planar Four-Equal-Mass Saari Theorem (`saari_equal_mass.tex` L78–87):**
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
complex Zariski Krull dimension `sqDistZariskiDim a b z`:
- `d ≤ 0` is discharged **unconditionally** inside Lean by
  `sqDistZariskiDim_le_zero_imp_constant_distances` + `relativeEquilibriumC_of_constant_distances`;
- `d = 1` at equal masses automatically receives the proved physical lower bound `54 ≤ K`;
- `d = 2` on the full 14-vertex double cover `Bool × CircularMultiEdge` of all 7 multi-edge
  circular-plane points (4 singletons + 3 double-pairs) is reduced to equal masses inside Lean by
  `seven_point_divisor_forces_equal_masses`! -/
structure FourBodyPositiveDimClosure : Prop where
  /-- Velocity-fiber Zariski dimension bound `dim_ℂ Z ≤ 3` (`sec:zariski-closure`). -/
  dim_le_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    sqDistZariskiDim a b z ≤ 3
  /-- Exclusion of `d = 1` for four equal masses (`sec:equal-mass-no-orbit-curve`), receiving
  `54 ≤ I U²` automatically from `equal_mass_K_ge_54`. -/
  no_dim_one_equal_mass : ∀ (m₀ a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    (∀ t ∈ Ioo a b, 54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) (z t) *
      potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Exclusion of `d = 1` across the unequal-mass strata (`manuscript/main.tex`). -/
  no_dim_one_unequal_mass : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    ¬ (m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3) →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    sqDistZariskiDim a b z = 1 → False
  /-- Existence of a nonempty conjugation-invariant `m`-orthogonally connected pairing divisor
  `D ⊆ Bool × CircularMultiEdge` on the 14-vertex double cover of all 7 multi-edge circular points
  (`sec:orbit-surface-circular-projections` + `sec:surface-forces-equal-masses`). Note that
  singleton exclusion and `m 0 = m 1 = m 2 = m 3` are deduced inside Lean by
  `seven_point_divisor_forces_equal_masses`! -/
  dim_two_pairing_divisor : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    sqDistZariskiDim a b z = 2 →
    ∃ D : Set (Bool × CircularMultiEdge), D.Nonempty ∧ (∀ x ∈ D, (!x.1, x.2) ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen
        (doubleCoverAdj (fun c₁ c₂ => c₁ ≠ c₂ ∧
          massInner m (massCenteredInd m (circularMultiEdgeSet c₁))
            (massCenteredInd m (circularMultiEdgeSet c₂)) = 0)) x y)
  /-- Exclusion of `d = 2` at equal masses (`sec:no-equal-mass-orbit-surface`). -/
  no_dim_two_equal_mass : ∀ (m₀ a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    sqDistZariskiDim a b z = 2 → False
  /-- Exclusion of `d = 3` for all positive masses (`sec:no-dimension-three`). -/
  no_dim_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    sqDistZariskiDim a b z = 3 → False

/-- Canonical restriction from `FourBodyPositiveDimClosure` to `EqualMassPositiveDimClosure`. -/
theorem FourBodyPositiveDimClosure.toEqualMassPositiveDimClosure
    (H : FourBodyPositiveDimClosure) : EqualMassPositiveDimClosure where
  dim_le_three m₀ a b z w := H.dim_le_three (fun _ => m₀) a b z w
  no_dim_one := H.no_dim_one_equal_mass
  no_dim_two := H.no_dim_two_equal_mass
  no_dim_three m₀ a b z w := H.no_dim_three (fun _ => m₀) a b z w

/-- **Top-Level Planar Four-Body Saari Reduction Theorem (`0 sorry`):**
Given `FourBodyPositiveDimClosure`, `SaariPlanarFourBody` (`SaariConjecturePlanar 4`) holds in
Euclidean `Plane = ℝ²` for all `G > 0`, all positive mass vectors `m : Fin 4 → ℝ`, and all `a < b`. -/
theorem saari_planar_four_body_of_positive_dim
    (H : FourBodyPositiveDimClosure) :
    SaariPlanarFourBody := by
  rw [SaariPlanarFourBody, saariConjecturePlanar_iff_complex 4]
  intro G m a b z w hSol hConst
  obtain ⟨hSol1, _, _, hConst1, hRE_G⟩ := unit_gravity_reduction hSol
  obtain ⟨hSol0, hcent0, _, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSol1
  let m' : Fin 4 → ℝ := fun i => G * m i
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC m' (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC m' (w t)
  have hSol0' : IsNewtonianSolutionC 1 m' a b z₀ w₀ := hSol0
  have hcent0' : ∀ t, centerOfMassC m' (z₀ t) = 0 := hcent0
  have hConst0 : HasConstantMomentOfInertiaC m' a b z₀ := by
    rcases hConst1 hConst with ⟨I₁, hI₁⟩
    exact ⟨I₁, fun t ht => by rw [hI0_eq t, hI₁ t ht]⟩
  have hRE0 : IsRelativeEquilibriumC m' a b z₀ := by
    have hd_le3 := H.dim_le_three m' a b z₀ w₀ hSol0' hcent0' hConst0
    rcases withBot_enat_le_three_cases hd_le3 with hd0 | hd1 | hd2 | hd3
    · -- d ≤ 0: Discharged unconditionally via Nullstellensatz + constant-distance rigidity
      rcases sqDistZariskiDim_le_zero_imp_constant_distances hSol0' hd0 with ⟨r, hr⟩
      exact relativeEquilibriumC_of_constant_distances (by decide) hSol0' r hr
    · -- d = 1: Equal vs unequal positive masses (supplying 54 ≤ K automatically at equal masses)
      by_cases heq : m' 0 = m' 1 ∧ m' 1 = m' 2 ∧ m' 2 = m' 3
      · have hm_const : m' = fun _ => m' 0 := by
          ext i
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl | rfl <;> linarith [heq.1, heq.2.1, heq.2.2]
        rw [hm_const] at hSol0' hcent0' hConst0
        have hK54 : ∀ t ∈ Ioo a b,
            54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) (z₀ t) *
              potentialEnergyC 1 (fun _ => (1 : ℝ)) (z₀ t) ^ 2 :=
          fun t ht => equal_mass_K_ge_54 (z₀ t) (hSol0'.collisionFree t ht)
        exact False.elim (H.no_dim_one_equal_mass (m' 0) a b z₀ w₀ hSol0' hcent0' hConst0 hK54 hd1)
      · exact False.elim (H.no_dim_one_unequal_mass m' a b z₀ w₀ heq hSol0' hcent0' hConst0 hd1)
    · -- d = 2: 7-point double-cover divisor rules out singletons and forces equal masses!
      obtain ⟨D, hne, hconj, hconn⟩ :=
        H.dim_two_pairing_divisor m' a b z₀ w₀ hSol0' hcent0' hConst0 hd2
      have ⟨_, heq⟩ := seven_point_divisor_forces_equal_masses hSol0'.hm hne hconj hconn
      have hm_const : m' = fun _ => m' 0 := by
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl <;> linarith [heq.1, heq.2.1, heq.2.2]
      rw [hm_const] at hSol0' hcent0' hConst0
      exact False.elim (H.no_dim_two_equal_mass (m' 0) a b z₀ w₀ hSol0' hcent0' hConst0 hd2)
    · -- d = 3: Excluded for all positive masses
      exact False.elim (H.no_dim_three m' a b z₀ w₀ hSol0' hcent0' hConst0 hd3)
  exact hRE_G.mp (hRE_cm.mp hRE0)

/-- **Global (`t ∈ ℝ`) Planar Four-Body Saari Theorem (`manuscript/main.tex` L92–97):**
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
(`manuscript/main.tex` L98–107 & Section `sec:jet-cutoff`):
1. Gabrielov–Vorobjov / polynomial-vector-field Noetherian jet stabilization at order
   `2 ^ 18 * 81 ^ 17` (`upper_jet_stabilization`), and
2. Existence of a collision-free positive-mass four-body initial state with
   `I'(t₀) = ⋯ = I⁽¹³⁾(t₀) = 0` that is not a relative equilibrium (`not_uniform_order_13`). -/
structure FourBodyJetClosure : Prop where
  /-- Vanishing of the first `2^18 * 81^17` inertia derivatives at one collision-free instant forces
  constant moment of inertia across `(a, b)` (`manuscript/main.tex` L101–104). -/
  upper_jet_stabilization : ∀ (G : ℝ) (m : Fin 4 → ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane),
    IsNewtonianSolution G m a b q v →
    (∃ t₀ ∈ Ioo a b, HasVanishingInertiaJet m (2 ^ 18 * 81 ^ 17) t₀ q) →
    HasConstantMomentOfInertia m a b q
  /-- Order `13` does not suffice uniformly (`manuscript/main.tex` L104–106: explicit state with
  `I'(t₀) = ⋯ = I⁽¹³⁾(t₀) = 0` and `I⁽¹⁴⁾(t₀) ≠ 0`). -/
  not_uniform_order_13 : ¬ IsUniformInertiaJetOrder 4 13

/-- **Uniform Derivative-Test Corollary (`manuscript/main.tex` L98–107, `0 sorry`):**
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

end Saari
