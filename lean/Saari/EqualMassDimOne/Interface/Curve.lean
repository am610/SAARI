import Saari.EqualMassDimOne.Interface.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Expand

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d = 1`): Complete 1D Differential Phase Curve, Dedekind Places, & Formal Laurent Model (`0 sorry`)

From any centered unit-inertia `Fin 4` equal-mass Newtonian trajectory with
`sqDistZariskiDim a b z = 1`, constructs the complete 1D differential function-field model
`DimOneCurveModel` (`0 sorry`, `0` custom axioms):
1. **`ringKrullDim_eq_of_injective_isIntegral` & `exists_poly_base_of_ringKrullDim_eq_one` (`0 sorry`):**
   Noether normalization + Going-Up dimension invariance producing an injective integral
   `ℂ`-algebra base `ℂ[T] ↪ A_Z = ℂ[Z₀..Z₅] ⧸ I_Z`.
2. **Case-split-free rotating-frame velocity-derivation & kinetic-angular-momentum identity (`0 sorry`):**
   Proves `0 < U₀ - L₀²`, `A_Z ↪ A₁₇ = ℂ[X₀..X₁₆] ⧸ P₁₇`, and `[L : ℂ(T)] < ∞`
   (`L = FractionRing A₁₇`) uniformly across all shapes via `jetFlow17 (0..4)` and
   `4 * K_shape(D X) - A_shape(X, D X)² = 16 * (U₀ - L₀²)`.
3. **Dedekind rings `O_+ = integralClosure ℂ[T] L` and `O_- = integralClosure ℂ[T⁻¹] L` (`0 sorry`):**
   Instantiates all DVR places `R_v = Localization.AtPrime M` with `ℂ`-residue section `π_v`,
   uniform derivation denominator clearing `d₀ • D_L`, formal Laurent embeddings
   `ψ_v : L →ₐ[ℂ] FractionRing (PowerSeries ℂ)` with chain rule
   `ψ_v (D f) = ψ_v (D ϖ_v) * derivFracPS (ψ_v f)`, and the global pole-free constant theorem
   (`∀ v, ψ_v f ∈ PowerSeries ℂ → f ∈ ℂ`).
-/

open scoped BigOperators Polynomial nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Going-Up Krull Dimension Invariance & 1D Noether Normalization (`0 sorry`) -/

set_option linter.style.haveILetI false in
/-- An injective integral extension of commutative rings has identical Krull dimension. -/
theorem ringKrullDim_eq_of_injective_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  haveI : FaithfulSMul R S :=
    ⟨fun {r1 r2} h => hinj (by simpa [Algebra.smul_def] using h (1 : S))⟩
  apply le_antisymm
  · rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    obtain ⟨⟨P, hP_prime, hP_over⟩⟩ :=
      (inferInstance : Nonempty ((RelSeries.head l).asIdeal.primesOver S))
    haveI : P.IsPrime := hP_prime
    haveI : P.LiesOver (RelSeries.head l).asIdeal := hP_over
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp (R := R) (S := S) l P
    exact le_iSup_of_le L (by rw [hlen])
  · rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
    refine iSup_le fun L => ?_
    let f : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S)
    have hf_strict : StrictMono f := fun P Q hPQ => by
      haveI : P.asIdeal.IsPrime := P.isPrime
      exact Ideal.IsIntegral.under_lt_under (R := R) hPQ
    let l : LTSeries (PrimeSpectrum R) :=
      { length := L.length
        toFun := fun i => f (L i)
        step := fun i => hf_strict (L.step i) }
    exact le_iSup_of_le l le_rfl

private noncomputable def polyEquivMv1 : Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      simp)
    (by
      apply Polynomial.algHom_ext
      simp)

set_option linter.style.haveILetI false in
/-- Any quotient `ℂ[Z₀..Zₙ₋₁] ⧸ I` (`I ≠ ⊤`) of Krull dimension `1` admits an injective
integral `ℂ`-algebra homomorphism from `Polynomial ℂ`. -/
theorem exists_poly_base_of_ringKrullDim_eq_one {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (hI : I ≠ ⊤)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = 1) :
    ∃ g : Polynomial ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I),
      Function.Injective g ∧ g.IsIntegral := by
  obtain ⟨s, _, g0, hg0_inj, hg0_int⟩ := exists_integral_inj_algHom_of_quotient I hI
  letI : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) := g0.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) := ⟨hg0_int⟩
  have hdim_s : ringKrullDim (MvPolynomial (Fin s) ℂ) = 1 :=
    (ringKrullDim_eq_of_injective_isIntegral hg0_inj).trans hdim
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, zero_add, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hdim_s
  have hs1 : s = 1 := by
    change (((s : ℕ) : ℕ∞) : WithBot ℕ∞) = (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) at hdim_s
    exact WithTop.coe_inj.mp (WithBot.coe_inj.mp hdim_s)
  subst hs1
  let g : Polynomial ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I) := g0.comp polyEquivMv1.toAlgHom
  refine ⟨g, hg0_inj.comp polyEquivMv1.injective, ?_⟩
  exact RingHom.IsIntegral.trans
    polyEquivMv1.toAlgHom.toRingHom g0.toRingHom
    (RingHom.isIntegral_of_surjective _ polyEquivMv1.surjective) hg0_int

private lemma eq_one_of_le_one_of_not_le_zero {d : WithBot ℕ∞}
    (h1 : d ≤ 1) (h0 : ¬(d ≤ 0)) : d = 1 := by
  cases d with
  | bot => exfalso; exact h0 bot_le
  | coe x =>
    cases x with
    | top => exfalso; exact absurd h1 (by decide)
    | coe m =>
      match m with
      | 0 => exfalso; exact h0 le_rfl
      | 1 => rfl
      | k + 2 =>
        exfalso
        have hge : (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((k + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))
        exact absurd (hge.trans h1) (by decide)

/-! ## 2. Rotating-Frame Polynomial Observables & `0 < U₀ - L₀²` Strict Inequality (`0 sorry`) -/

private def vec4 {R : Type*} (a b c d : R) : Fin 4 → R
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma wedgeC_real_mul_both' (a b : ℝ) (u v : ℂ) :
    wedgeC ((a : ℂ) * u) ((b : ℂ) * v) = a * b * wedgeC u v := by
  unfold wedgeC; simp; ring

private lemma dotC_sq_add_wedgeC_sq' (u v : ℂ) :
    (dotC u v) ^ 2 + (wedgeC u v) ^ 2 = dotC u u * dotC v v := by
  unfold dotC wedgeC; ring

private lemma dotC_sub_right' (u a b : ℂ) :
    dotC u (a - b) = dotC u a - dotC u b := by
  unfold dotC; simp; ring

private lemma wedgeC_sub_right' (u a b : ℂ) :
    wedgeC u (a - b) = wedgeC u a - wedgeC u b := by
  unfold wedgeC; simp; ring

private lemma jetFrameAxis_norm' {z : Fin 4 → ℂ} (hne : z 0 ≠ z 3) :
    ‖jetFrameAxis z‖ = 1 := by
  have hpos : 0 < ‖z 0 - z 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold jetFrameAxis
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

private lemma jetFrameAxis_dot_self' {z : Fin 4 → ℂ} (hne : z 0 ≠ z 3) :
    dotC (jetFrameAxis z) (jetFrameAxis z) = 1 := by
  rw [dotC_self_eq_norm_sq, jetFrameAxis_norm' hne, one_pow]

private lemma aeval_jetPos1' {z w : Fin 4 → ℂ} (hne : z 0 ≠ z 3) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetPos1 i) = dotC (jetFrameAxis z) (z i - z 3) := by
  have hpos : 0 < ‖z 0 - z 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  fin_cases i
  · simp only [Fin.zero_eta, jetPos1, MvPolynomial.aeval_X]
    dsimp [jetStateC, jetFrameAxis]
    have hd : dotC ((((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)) (z 0 - z 3) =
        (‖z 0 - z 3‖)⁻¹ * dotC (z 0 - z 3) (z 0 - z 3) := by
      unfold dotC; simp; ring
    rw [hd, dotC_self_eq_norm_sq]
    field_simp [hpos.ne']
  · simp [jetPos1, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos1, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos1, dotC]

private lemma aeval_jetPos2' (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetPos2 i) = wedgeC (jetFrameAxis z) (z i - z 3) := by
  fin_cases i
  · simp only [Fin.zero_eta, jetPos2, map_zero]
    dsimp [jetFrameAxis]
    have hw := wedgeC_real_mul_both' ((‖z 0 - z 3‖)⁻¹) 1 (z 0 - z 3) (z 0 - z 3)
    simp only [Complex.ofReal_one, one_mul, mul_one, wedgeC_self, mul_zero] at hw
    exact hw.symm
  · simp [jetPos2, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos2, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos2, wedgeC]

private lemma aeval_jetVel1' (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetVel1 i) = dotC (jetFrameAxis z) (w i - w 3) := by
  fin_cases i <;> simp [jetVel1, MvPolynomial.aeval_X, jetStateC, dotC]

private lemma aeval_jetVel2' (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetVel2 i) = wedgeC (jetFrameAxis z) (w i - w 3) := by
  fin_cases i <;> simp [jetVel2, MvPolynomial.aeval_X, jetStateC, wedgeC]

private lemma aeval_jetRecip' (z w : Fin 4 → ℂ) {i j : Fin 4} (hij : i ≠ j) :
    MvPolynomial.aeval (jetStateC z w) (jetRecip i j) = (‖z j - z i‖)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [jetRecip, jetRecipIdx, jetStateC] <;> rw [norm_sub_rev]

private lemma dot_wedge_cross_unit {u a b : ℂ} (hu : dotC u u = 1) :
    dotC u a * wedgeC u b - wedgeC u a * dotC u b = wedgeC a b := by
  have h1 : dotC u a * wedgeC u b - wedgeC u a * dotC u b = dotC u u * wedgeC a b := by
    unfold dotC wedgeC; ring
  rw [h1, hu, one_mul]

lemma aeval_jetAngMomSum6 {z w : Fin 4 → ℂ}
    (hzc : centerOfMassC m4 z = 0) (hwc : centerOfMassC m4 w = 0) (hne : z 0 ≠ z 3) :
    MvPolynomial.aeval (jetStateC z w) jetAngMomSum6 = 4 * angularMomentumC m4 z w := by
  unfold jetAngMomSum6
  simp only [map_sum, map_sub, map_mul, aeval_jetPos1' hne, aeval_jetPos2',
    aeval_jetVel1', aeval_jetVel2']
  have hterm : ∀ e : Fin 6,
      (dotC (jetFrameAxis z) (z (sqDistPair e).2 - z 3) -
          dotC (jetFrameAxis z) (z (sqDistPair e).1 - z 3)) *
        (wedgeC (jetFrameAxis z) (w (sqDistPair e).2 - w 3) -
          wedgeC (jetFrameAxis z) (w (sqDistPair e).1 - w 3)) -
      (wedgeC (jetFrameAxis z) (z (sqDistPair e).2 - z 3) -
          wedgeC (jetFrameAxis z) (z (sqDistPair e).1 - z 3)) *
        (dotC (jetFrameAxis z) (w (sqDistPair e).2 - w 3) -
          dotC (jetFrameAxis z) (w (sqDistPair e).1 - w 3)) =
      wedgeC (z (sqDistPair e).2 - z (sqDistPair e).1)
        (w (sqDistPair e).2 - w (sqDistPair e).1) := by
    intro e
    rw [← dotC_sub_right', ← wedgeC_sub_right', ← dotC_sub_right', ← wedgeC_sub_right']
    have hdz : (z (sqDistPair e).2 - z 3) - (z (sqDistPair e).1 - z 3) =
        z (sqDistPair e).2 - z (sqDistPair e).1 := by ring
    have hdw : (w (sqDistPair e).2 - w 3) - (w (sqDistPair e).1 - w 3) =
        w (sqDistPair e).2 - w (sqDistPair e).1 := by ring
    rw [hdz, hdw]
    exact dot_wedge_cross_unit (jetFrameAxis_dot_self' hne)
  simp_rw [hterm]
  have hz_sum := unit4_center_sum_zero hzc
  have hw_sum := unit4_center_sum_zero hwc
  have hz0_re : (z 0).re = -(z 1).re - (z 2).re - (z 3).re := by
    have h := congrArg Complex.re hz_sum
    simp only [Complex.add_re, Complex.zero_re] at h; linarith
  have hz0_im : (z 0).im = -(z 1).im - (z 2).im - (z 3).im := by
    have h := congrArg Complex.im hz_sum
    simp only [Complex.add_im, Complex.zero_im] at h; linarith
  have hw0_re : (w 0).re = -(w 1).re - (w 2).re - (w 3).re := by
    have h := congrArg Complex.re hw_sum
    simp only [Complex.add_re, Complex.zero_re] at h; linarith
  have hw0_im : (w 0).im = -(w 1).im - (w 2).im - (w 3).im := by
    have h := congrArg Complex.im hw_sum
    simp only [Complex.add_im, Complex.zero_im] at h; linarith
  rw [Fin.sum_univ_six]
  unfold angularMomentumC m4
  rw [Fin.sum_univ_four]
  dsimp only [sqDistPair, Matrix.cons_val]
  unfold wedgeC
  simp only [Complex.sub_re, Complex.sub_im, one_mul, hz0_re, hz0_im, hw0_re, hw0_im]
  ring

/-- Universal rotating-frame polynomial identity eliminating `ω` from `(I_sum, K_sum, A_sum)` (`0 sorry`). -/
lemma rotating_frame_kinetic_angMom_id {R : Type*} [CommRing R]
    (x0 x1 x2 x3 x4 dx0 dx1 dx2 dx3 dx4 om : R) :
    let p1 : Fin 4 → R := vec4 x0 x1 x3 0
    let p2 : Fin 4 → R := vec4 0 x2 x4 0
    let v1 : Fin 4 → R := vec4 dx0 (dx1 - om * x2) (dx3 - om * x4) 0
    let v2 : Fin 4 → R := vec4 (x0 * om) (dx2 + om * x1) (dx4 + om * x3) 0
    let d1 : Fin 4 → R := vec4 dx0 dx1 dx3 0
    let d2 : Fin 4 → R := vec4 0 dx2 dx4 0
    let Isum := ∑ e : Fin 6,
      ((p1 (sqDistPair e).2 - p1 (sqDistPair e).1) ^ 2 +
        (p2 (sqDistPair e).2 - p2 (sqDistPair e).1) ^ 2)
    let Ksum := ∑ e : Fin 6,
      ((v1 (sqDistPair e).2 - v1 (sqDistPair e).1) ^ 2 +
        (v2 (sqDistPair e).2 - v2 (sqDistPair e).1) ^ 2)
    let Asum := ∑ e : Fin 6,
      ((p1 (sqDistPair e).2 - p1 (sqDistPair e).1) *
          (v2 (sqDistPair e).2 - v2 (sqDistPair e).1) -
        (p2 (sqDistPair e).2 - p2 (sqDistPair e).1) *
          (v1 (sqDistPair e).2 - v1 (sqDistPair e).1))
    let Kshape := ∑ e : Fin 6,
      ((d1 (sqDistPair e).2 - d1 (sqDistPair e).1) ^ 2 +
        (d2 (sqDistPair e).2 - d2 (sqDistPair e).1) ^ 2)
    let Ashape := ∑ e : Fin 6,
      ((p1 (sqDistPair e).2 - p1 (sqDistPair e).1) *
          (d2 (sqDistPair e).2 - d2 (sqDistPair e).1) -
        (p2 (sqDistPair e).2 - p2 (sqDistPair e).1) *
          (d1 (sqDistPair e).2 - d1 (sqDistPair e).1))
    Asum = Ashape + om * Isum ∧
    Isum * Ksum - Asum ^ 2 = Isum * Kshape - Ashape ^ 2 := by
  intro p1 p2 v1 v2 d1 d2 Isum Ksum Asum Kshape Ashape
  dsimp only [Isum, Ksum, Asum, Kshape, Ashape]
  rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
  dsimp only [sqDistPair, Matrix.cons_val, p1, p2, v1, v2, d1, d2, vec4]
  constructor <;> ring

private lemma sqDistZariskiDim_le_zero_of_const_on_Ioo {a b : ℝ} {z : ℝ → Fin 4 → ℂ}
    (hab : a < b) (hconst : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, sqDistVec (z s) = sqDistVec (z t)) :
    sqDistZariskiDim a b z ≤ 0 := by
  let t0 := (a + b) / 2
  have ht0 : t0 ∈ Ioo a b := ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
  let J := sqDistVanishingIdeal a b z
  have hC_surj : Function.Surjective (algebraMap ℂ (MvPolynomial (Fin 6) ℂ ⧸ J)) := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨P, rfl⟩
    refine ⟨MvPolynomial.aeval (sqDistVec (z t0)) P, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    have hmem : P - MvPolynomial.C (MvPolynomial.aeval (sqDistVec (z t0)) P) ∈ J := by
      dsimp only [J]
      unfold sqDistVanishingIdeal
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨t, ht, rfl⟩
      rw [map_sub, MvPolynomial.aeval_C]
      change MvPolynomial.aeval (sqDistVec (z t)) P -
        MvPolynomial.aeval (sqDistVec (z t0)) P = 0
      rw [hconst t ht t0 ht0, sub_self]
    have hmk := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub] at hmk
    have hc : Ideal.Quotient.mk J (MvPolynomial.C (MvPolynomial.aeval (sqDistVec (z t0)) P)) =
        MvPolynomial.aeval (sqDistVec (z t0)) P • (1 : MvPolynomial (Fin 6) ℂ ⧸ J) := by
      rw [← Algebra.algebraMap_eq_smul_one]; rfl
    rw [hc] at hmk
    exact (sub_eq_zero.mp hmk).symm
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin 6) ℂ) ∈ J := htop ▸ Submodule.mem_top
    dsimp only [J] at h1
    unfold sqDistVanishingIdeal at h1
    rw [MvPolynomial.mem_vanishingIdeal_iff] at h1
    have h10 := h1 (sqDistVec (z t0)) ⟨t0, ht0, rfl⟩
    simp at h10
  have : Nontrivial (MvPolynomial (Fin 6) ℂ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  let eC : ℂ ≃+* (MvPolynomial (Fin 6) ℂ ⧸ J) :=
    RingEquiv.ofBijective (algebraMap ℂ _) ⟨(algebraMap ℂ _).injective, hC_surj⟩
  have hd0 : sqDistZariskiDim a b z = 0 := by
    rw [sqDistZariskiDim, ← ringKrullDim_eq_of_ringEquiv eC, ringKrullDim_eq_zero_of_field]
  rw [hd0]

/-- Strict Sundman/Cauchy-Schwarz inequality `0 < U₀ - L₀²` on any nonrigid centered unit-inertia
`Fin 4` equal-mass trajectory (`0 sorry`). -/
lemma sub_angMom_sq_pos_of_not_zariskiDim_le_zero
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (hnot0 : ¬(sqDistZariskiDim a b z ≤ 0))
    {U0 L0 : ℝ}
    (_hU : ∀ t ∈ Ioo a b, potentialEnergyC 1 m4 (z t) = U0)
    (h2T : ∀ t ∈ Ioo a b, 2 * kineticEnergyC m4 (w t) = U0)
    (hL : ∀ t ∈ Ioo a b, angularMomentumC m4 (z t) (w t) = L0) :
    0 < U0 - L0 ^ 2 := by
  let t0 := (a + b) / 2
  have ht0 : t0 ∈ Ioo a b := ⟨by dsimp [t0]; linarith [hSol.hab], by dsimp [t0]; linarith [hSol.hab]⟩
  have hident : ∀ t ∈ Ioo a b,
      (∑ i : Fin 4, ‖w t i - (L0 : ℂ) * Complex.I * z t i‖ ^ 2) = U0 - L0 ^ 2 := by
    intro t ht
    have hterm : ∀ i : Fin 4,
        ‖w t i - (L0 : ℂ) * Complex.I * z t i‖ ^ 2 =
          ‖w t i‖ ^ 2 - 2 * L0 * wedgeC (z t i) (w t i) + L0 ^ 2 * ‖z t i‖ ^ 2 := by
      intro i
      simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]
      simp; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hK : (∑ i : Fin 4, ‖w t i‖ ^ 2) = U0 := by
      have hk := h2T t ht
      unfold kineticEnergyC m4 at hk
      simp only [one_mul] at hk
      linarith
    have hAng : (∑ i : Fin 4, wedgeC (z t i) (w t i)) = L0 := by
      have hl := hL t ht
      unfold angularMomentumC m4 at hl
      simpa only [one_mul] using hl
    have hIn : (∑ i : Fin 4, ‖z t i‖ ^ 2) = 1 := by
      have hi := hI t ht
      rw [unit4_inertia_eq (hcent t)] at hi
      rw [Fin.sum_univ_four]; linarith
    rw [hK, hAng, hIn]; ring
  have hnonneg : 0 ≤ U0 - L0 ^ 2 := by
    rw [← hident t0 ht0]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun heq0 => hnot0 ?_
  have hw_rot : ∀ t ∈ Ioo a b, ∀ i : Fin 4, w t i = (L0 : ℂ) * Complex.I * z t i := by
    intro t ht i
    have hsum0 : (∑ k : Fin 4, ‖w t k - (L0 : ℂ) * Complex.I * z t k‖ ^ 2) = 0 :=
      (hident t ht).trans heq0.symm
    have hi0 : ‖w t i - (L0 : ℂ) * Complex.I * z t i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))
  refine sqDistZariskiDim_le_zero_of_const_on_Ioo hSol.hab fun s hs t ht => ?_
  ext e
  dsimp only [sqDistVec_apply]
  congr 1
  let j := (sqDistPair e).2
  let i := (sqDistPair e).1
  have hd_zero : ∀ u ∈ Ioo a b, HasDerivAt (fun τ => ‖z τ j - z τ i‖ ^ 2) 0 u := by
    intro u hu
    have hd_sub : HasDerivAt (fun τ => z τ j - z τ i) (w u j - w u i) u :=
      (hSol.hasDeriv_pos u hu j).sub (hSol.hasDeriv_pos u hu i)
    have hd_dot := hasDerivAt_dotC hd_sub hd_sub
    have hfn : (fun τ => dotC (z τ j - z τ i) (z τ j - z τ i)) =
        fun τ => ‖z τ j - z τ i‖ ^ 2 :=
      funext fun τ => dotC_self_eq_norm_sq _
    rw [hfn] at hd_dot
    refine hd_dot.congr_deriv ?_
    rw [hw_rot u hu j, hw_rot u hu i]
    unfold dotC; simp; ring
  exact is_const_of_hasDerivAt_zero hd_zero hs ht

/-! ## 3. Complexified Jet Relations, Separable `K₀`-Derivation Factor, & `[L : ℂ(T)] < ∞` (`0 sorry`) -/

private lemma aeval_map_real_to_complex_jet {m : ℕ} (γ : Fin m → ℝ) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.aeval (fun k => ((γ k : ℝ) : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      ((MvPolynomial.aeval γ P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp => simp [map_mul, ihp]

lemma aeval_jetSqDistC {z w : Fin 4 → ℂ} (hne : z 0 ≠ z 3) (e : Fin 6) :
    MvPolynomial.aeval (fun k => ((jetStateC z w k : ℝ) : ℂ)) (jetSqDistC e) =
      sqDistVec z e := by
  have hreal : jetSqDistC e = MvPolynomial.map (algebraMap ℝ ℂ)
      ((jetPos1 (sqDistPair e).2 - jetPos1 (sqDistPair e).1) ^ 2 +
        (jetPos2 (sqDistPair e).2 - jetPos2 (sqDistPair e).1) ^ 2) := by
    unfold jetSqDistC jetPos1C jetPos2C
    simp [map_add, map_sub, map_pow]
  rw [hreal, aeval_map_real_to_complex_jet]
  dsimp only [sqDistVec_apply]
  congr 1
  simp only [map_add, map_pow, map_sub, aeval_jetPos1' hne, aeval_jetPos2']
  rw [← dotC_sub_right', ← wedgeC_sub_right']
  have hd : (z (sqDistPair e).2 - z 3) - (z (sqDistPair e).1 - z 3) =
      z (sqDistPair e).2 - z (sqDistPair e).1 := by ring
  rw [hd, dotC_sq_add_wedgeC_sq', jetFrameAxis_dot_self' hne, one_mul, dotC_self_eq_norm_sq]
  rfl

/-- Formal `d/dX` derivation on `Polynomial ℂ`. -/
private noncomputable def polyDerivC : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) where
  toFun := Polynomial.derivative
  map_add' p q := map_add Polynomial.derivative p q
  map_smul' c p := Polynomial.derivative_smul c p
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p • Polynomial.derivative q + q • Polynomial.derivative p
    simp only [smul_eq_mul, Polynomial.derivative_mul]
    ring

section SeparableDerivK0

private lemma deriv_algebraMap_K0 {L : Type*} [Field L] [CharZero L] [Algebra ℂ L]
    [Algebra (Polynomial ℂ) L] [Algebra (FractionRing (Polynomial ℂ)) L]
    [IsScalarTower ℂ (Polynomial ℂ) L]
    [IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) L]
    (D : Derivation ℂ L L) :
    let K0 := FractionRing (Polynomial ℂ)
    let T : L := algebraMap (Polynomial ℂ) L Polynomial.X
    let dK0 : Derivation ℂ K0 K0 := fractionRingDerivation polyDerivC
    ∀ c : K0, D (algebraMap K0 L c) = algebraMap K0 L (dK0 c) * D T := by
  intro K0 T dK0
  let ι0 : Polynomial ℂ →+* K0 := algebraMap (Polynomial ℂ) K0
  have hι0_inj : Function.Injective ι0 := IsFractionRing.injective (Polynomial ℂ) K0
  have hD_pow : ∀ n : ℕ, D (T ^ n) = ((n : ℕ) : L) * T ^ (n - 1) * D T := by
    intro n
    induction n with
    | zero => simp [D.map_one_eq_zero]
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        have hm1 : m + 1 - 1 = m := rfl
        have hm2 : m + 1 + 1 - 1 = m + 1 := rfl
        rw [pow_succ, D.leibniz, smul_eq_mul, smul_eq_mul, ih, hm1, hm2, pow_succ]
        push_cast; ring
  have hD_poly : ∀ p : Polynomial ℂ,
      D (algebraMap (Polynomial ℂ) L p) =
        algebraMap (Polynomial ℂ) L (Polynomial.derivative p) * D T := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, add_mul, ih1, ih2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      have hLHS : algebraMap (Polynomial ℂ) L (Polynomial.C c * Polynomial.X ^ n) =
          algebraMap ℂ L c * T ^ n := by
        rw [map_mul, map_pow, ← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L]
      have hRHS : algebraMap (Polynomial ℂ) L
          (Polynomial.C (c * (n : ℂ)) * Polynomial.X ^ (n - 1)) =
          algebraMap ℂ L c * ((n : ℕ) : L) * T ^ (n - 1) := by
        rw [map_mul, map_pow, ← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L, map_mul, map_natCast]
      rw [hLHS, hRHS, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, hD_pow n]
      ring
  intro c
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) c
  dsimp only at hpq
  change c * ι0 (q : Polynomial ℂ) = ι0 p at hpq
  have hq_ne : (q : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
  have hιq_ne : ι0 (q : Polynomial ℂ) ≠ 0 := (map_ne_zero_iff ι0 hι0_inj).mpr hq_ne
  have hLq_ne : algebraMap K0 L (ι0 (q : Polynomial ℂ)) ≠ 0 :=
    (map_ne_zero_iff (algebraMap K0 L) (algebraMap K0 L).injective).mpr hιq_ne
  have hq_eq : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) =
      algebraMap K0 L (ι0 (q : Polynomial ℂ)) :=
    IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L (q : Polynomial ℂ)
  have hLq_ne' : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) ≠ 0 := by
    rw [hq_eq]; exact hLq_ne
  have hL_pq : algebraMap K0 L c * algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) =
      algebraMap (Polynomial ℂ) L p := by
    rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L (q : Polynomial ℂ),
        IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L p, ← map_mul, hpq]
  have hD_L := congrArg D hL_pq
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, hD_poly p, hD_poly (q : Polynomial ℂ)] at hD_L
  have hdK0_pq := congrArg dK0 hpq
  dsimp only [ι0, dK0] at hdK0_pq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      fractionRingDerivation_algebraMap, fractionRingDerivation_algebraMap] at hdK0_pq
  change c * algebraMap (Polynomial ℂ) K0 (Polynomial.derivative (q : Polynomial ℂ)) +
      algebraMap (Polynomial ℂ) K0 (q : Polynomial ℂ) * dK0 c =
    algebraMap (Polynomial ℂ) K0 (Polynomial.derivative p) at hdK0_pq
  have hmap_dK0 := congrArg (algebraMap K0 L) hdK0_pq
  rw [map_add, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L,
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L,
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L] at hmap_dK0
  apply mul_left_cancel₀ hLq_ne'
  linear_combination hD_L - D T * hmap_dK0

/-- In characteristic zero, for any intermediate field `F` of `L / K₀` and any `y ∈ F` algebraic
over `K₀ = ℂ(T)`, `D y = a * D T` for some `a ∈ F` (`0 sorry`). -/
lemma exists_deriv_eq_mul_deriv_T_mem_intermediateField
    {L : Type*} [Field L] [CharZero L] [Algebra ℂ L]
    [Algebra (Polynomial ℂ) L] [Algebra (FractionRing (Polynomial ℂ)) L]
    [IsScalarTower ℂ (Polynomial ℂ) L]
    [IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) L]
    (D : Derivation ℂ L L)
    (F : IntermediateField (FractionRing (Polynomial ℂ)) L)
    {y : L} (hy_mem : y ∈ F) (hy_int : IsIntegral (FractionRing (Polynomial ℂ)) y) :
    ∃ a ∈ F, D y = a * D (algebraMap (Polynomial ℂ) L Polynomial.X) := by
  let K0 := FractionRing (Polynomial ℂ)
  let T : L := algebraMap (Polynomial ℂ) L Polynomial.X
  let dK0 : Derivation ℂ K0 K0 := fractionRingDerivation polyDerivC
  have hd_K0 : ∀ c : K0, D (algebraMap K0 L c) = algebraMap K0 L (dK0 c) * D T :=
    deriv_algebraMap_K0 D
  let P : Polynomial K0 := minpoly K0 y
  have hP_mon : P.Monic := minpoly.monic hy_int
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos hy_int
  have hP_root : Polynomial.aeval y P = 0 := minpoly.aeval K0 y
  have hdP_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial K0 => q.coeff (P.natDegree - 1)) h0
    have hsub : P.natDegree - 1 + 1 = P.natDegree := Nat.sub_add_cancel hP_pos
    have hcast : ((P.natDegree - 1 : ℕ) : K0) + 1 = ((P.natDegree : ℕ) : K0) := by
      exact_mod_cast hsub
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, hsub, hcast,
        Polynomial.coeff_natDegree, hP_mon.leadingCoeff, one_mul] at hc
    exact (Nat.cast_ne_zero.mpr hP_pos.ne') hc
  have hdP_eval_ne : Polynomial.aeval y (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have hdvd : P ∣ Polynomial.derivative P := minpoly.dvd K0 y h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hdP_ne
    have hlt := Polynomial.natDegree_derivative_lt hP_pos.ne'
    omega
  have hD_ypow : ∀ k : ℕ, D (y ^ k) = ((k : ℕ) : L) * y ^ (k - 1) * D y := by
    intro k
    induction k with
    | zero => simp [D.map_one_eq_zero]
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have hm1 : m + 1 - 1 = m := rfl
        have hm2 : m + 1 + 1 - 1 = m + 1 := rfl
        rw [pow_succ, D.leibniz, smul_eq_mul, smul_eq_mul, ih, hm1, hm2, pow_succ]
        push_cast; ring
  let n := P.natDegree + 1
  have hsum_P : (∑ k ∈ Finset.range n, algebraMap K0 L (P.coeff k) * y ^ k) = 0 := by
    have haev := hP_root
    rw [Polynomial.aeval_eq_sum_range] at haev
    simpa only [n, Algebra.smul_def] using haev
  have hdP_sum : Polynomial.aeval y (Polynomial.derivative P) =
      ∑ k ∈ Finset.range n, algebraMap K0 L (P.coeff k) * (((k : ℕ) : L) * y ^ (k - 1)) := by
    have h1 : (∑ k ∈ Finset.range n,
          algebraMap K0 L (P.coeff k) * (((k : ℕ) : L) * y ^ (k - 1))) =
        ∑ j ∈ Finset.range P.natDegree,
          algebraMap K0 L (P.coeff (j + 1) * ((j + 1 : ℕ) : K0)) * y ^ j := by
      dsimp only [n]
      rw [Finset.sum_range_succ' _ P.natDegree]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j + 1 - 1 = j := rfl
      rw [hj, map_mul, map_natCast]; ring
    rw [h1, Polynomial.aeval_eq_sum_range]
    have hdeg_le : (Polynomial.derivative P).natDegree < P.natDegree :=
      (Polynomial.natDegree_derivative_le P).trans_lt (Nat.sub_lt hP_pos Nat.one_pos)
    symm
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hdeg_le))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_derivative, Algebra.smul_def]
      push_cast; rfl
    · intro j hj hnot
      have hj_gt : (Polynomial.derivative P).natDegree < j := by
        rw [Finset.mem_range, not_lt] at hnot
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, zero_smul]
  let num : L := -(∑ k ∈ Finset.range n, algebraMap K0 L (dK0 (P.coeff k)) * y ^ k)
  let den : L := Polynomial.aeval y (Polynomial.derivative P)
  have hD_sum := congrArg D hsum_P
  rw [map_zero, map_sum] at hD_sum
  have hrel : den * D y - num * D T = 0 := by
    dsimp only [den, num]
    rw [hdP_sum, neg_mul, sub_neg_eq_add, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← hD_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hD_ypow k, hd_K0 (P.coeff k)]
    ring
  have ha_eq : D y = (num / den) * D T := by
    apply mul_left_cancel₀ hdP_eval_ne
    rw [← mul_assoc, mul_div_cancel₀ _ hdP_eval_ne]
    exact sub_eq_zero.mp hrel
  have hK0_mem : ∀ c : K0, algebraMap K0 L c ∈ F := F.algebraMap_mem
  have hnum_mem : num ∈ F :=
    F.neg_mem (F.sum_mem fun k _ => F.mul_mem (hK0_mem _) (F.toSubalgebra.pow_mem hy_mem k))
  have hden_mem : den ∈ F := by
    dsimp only [den]
    rw [Polynomial.aeval_eq_sum_range]
    exact F.sum_mem fun k _ => by
      rw [Algebra.smul_def]
      exact F.mul_mem (hK0_mem _) (F.toSubalgebra.pow_mem hy_mem k)
  exact ⟨num / den, F.div_mem hnum_mem hden_mem, ha_eq⟩

end SeparableDerivK0

/-! ## 4. Dedekind Rings `O_+`, `O_-`, DVR Places with `ℂ`-Residue Section, & `DimOneCurveModel` (`0 sorry`) -/

private lemma exists_complex_eq_of_aeval_zero' {F : Type*} [Field F] [Algebra ℂ F]
    {f : F} {p : Polynomial ℂ} (hp_ne : p ≠ 0) (hp0 : Polynomial.aeval f p = 0) :
    ∃ c : ℂ, f = algebraMap ℂ F c := by
  suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval f q = 0 →
      ∃ c : ℂ, f = algebraMap ℂ F c from this p.natDegree p le_rfl hp_ne hp0
  intro n
  induction n with
  | zero =>
    intro q hdeg hq_ne hq0
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq_ne hq0
    rw [Polynomial.aeval_C] at hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hc, map_zero])
    exact absurd hq0 ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hc_ne)
  | succ n ih =>
    intro q hdeg hq_ne hq0
    by_cases h0 : q.natDegree = 0
    · exact ih q (h0.le.trans (Nat.zero_le n)) hq_ne hq0
    · have hdeg_ne : q.degree ≠ 0 := fun hd =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q', hq_fac⟩
      have hlin_ne : (Polynomial.X - Polynomial.C r) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq'_ne : q' ≠ 0 := fun h => hq_ne (by rw [hq_fac, h, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have hsum := Polynomial.natDegree_mul hlin_ne hq'_ne
        rw [← hq_fac, Polynomial.natDegree_X_sub_C] at hsum
        omega
      rw [hq_fac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      rcases mul_eq_zero.mp hq0 with hf_eq | hq'0
      · exact ⟨r, sub_eq_zero.mp hf_eq⟩
      · exact ih q' hq'_deg hq'_ne hq'0

set_option linter.style.haveILetI false in
/-- Every maximal ideal `M` of an integral domain `O` integral over `Polynomial ℂ` has
`M ≠ ⊥` and residue field `O ⧸ M ≅ ℂ` (`0 sorry`). -/
private lemma maxIdeal_ne_bot_and_residue_surj {O : Type*} [CommRing O] [IsDomain O]
    [Algebra ℂ O] [Algebra (Polynomial ℂ) O] [IsScalarTower ℂ (Polynomial ℂ) O]
    [Algebra.IsIntegral (Polynomial ℂ) O]
    (hPC_inj : Function.Injective (algebraMap (Polynomial ℂ) O))
    (M : Ideal O) [hM_max : M.IsMaximal] :
    M ≠ ⊥ ∧ Function.Surjective (algebraMap ℂ (O ⧸ M)) := by
  have hp_max : (M.under (Polynomial ℂ)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Polynomial ℂ) M
  have hp_ne_bot : M.under (Polynomial ℂ) ≠ ⊥ := by
    intro hbot
    have hfield : IsField (Polynomial ℂ ⧸ (⊥ : Ideal (Polynomial ℂ))) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (hbot ▸ hp_max)
    exact Polynomial.not_isField ℂ
      ((RingEquiv.quotientBot (Polynomial ℂ)).symm.toMulEquiv.isField hfield)
  have hM_ne_bot : M ≠ ⊥ := by
    intro hM0
    apply hp_ne_bot
    rw [Submodule.eq_bot_iff]
    intro p hp
    have h0 : algebraMap (Polynomial ℂ) O p = 0 := by
      change algebraMap (Polynomial ℂ) O p ∈ M at hp
      rw [hM0] at hp
      exact hp
    exact hPC_inj (h0.trans (map_zero _).symm)
  refine ⟨hM_ne_bot, ?_⟩
  letI : Field (O ⧸ M) := Ideal.Quotient.field M
  obtain ⟨P_in, hP_mem, hP_ne⟩ := (M.under (Polynomial ℂ)).ne_bot_iff.mp hp_ne_bot
  let mkM : O →+* (O ⧸ M) := Ideal.Quotient.mk M
  let tBar : O ⧸ M := mkM (algebraMap (Polynomial ℂ) O Polynomial.X)
  have hpoly_mk : ∀ q : Polynomial ℂ, mkM (algebraMap (Polynomial ℂ) O q) = Polynomial.aeval tBar q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) O]
      rfl
  have hP_tBar : Polynomial.aeval tBar P_in = 0 := by
    rw [← hpoly_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem
  obtain ⟨t0, ht0⟩ := exists_complex_eq_of_aeval_zero' hP_ne hP_tBar
  have hPC_range : ∀ q : Polynomial ℂ,
      mkM (algebraMap (Polynomial ℂ) O q) = algebraMap ℂ (O ⧸ M) (q.eval t0) := by
    intro q
    rw [hpoly_mk, ht0, Polynomial.aeval_algebraMap_apply]
    rfl
  intro yBar
  rcases Ideal.Quotient.mk_surjective yBar with ⟨y, rfl⟩
  obtain ⟨Q, hQ_mon, hQ_y⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial ℂ) y
  let Q0 : Polynomial ℂ := Q.map (Polynomial.evalRingHom t0)
  have hQ0_ne : Q0 ≠ 0 := (hQ_mon.map (Polynomial.evalRingHom t0)).ne_zero
  have hQ0_root : Polynomial.aeval (mkM y) Q0 = 0 := by
    have h1 := congrArg mkM hQ_y
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at h1
    rw [Polynomial.aeval_eq_sum_range]
    have hdeg_le : Q0.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le))]
    · rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Q0]
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Algebra.smul_def,
          ← hPC_range, map_mul, map_pow]
    · intro k _ hnot
      have hgt : Q0.natDegree < k := by
        rw [Finset.mem_range, not_lt] at hnot; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]
  obtain ⟨c0, hc0⟩ := exists_complex_eq_of_aeval_zero' hQ0_ne hQ0_root
  exact ⟨c0, hc0.symm⟩

section DedekindPlaces

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- Uniform DVR formal Laurent place builder for `O = integralClosure (Polynomial ℂ) E` in any
finite extension `E / ℂ(T)` with `ℂ`-derivation `D` (`0 sorry`). -/
private lemma dedekind_dvr_places_of_finite_ext
    {E : Type} [Field E] [CharZero E] [Algebra ℂ E]
    [Algebra (Polynomial ℂ) E] [Algebra (FractionRing (Polynomial ℂ)) E]
    [IsScalarTower ℂ (Polynomial ℂ) E]
    [IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) E]
    [FiniteDimensional (FractionRing (Polynomial ℂ)) E]
    (D : Derivation ℂ E E) :
    let O := integralClosure (Polynomial ℂ) E
    ∃ (MaxSpec : Type)
      (ψ : MaxSpec → (E →ₐ[ℂ] FractionRing (PowerSeries ℂ)))
      (ϖ : MaxSpec → E),
      (∀ v : MaxSpec, Function.Injective (ψ v)) ∧
      (∀ v : MaxSpec, ψ v (ϖ v) =
        algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) PowerSeries.X) ∧
      (∀ (v : MaxSpec) (f : E),
        ψ v (D f) = ψ v (D (ϖ v)) * derivFracPS (ψ v f)) ∧
      (∀ f : E,
        (∀ v : MaxSpec, ∃ g : PowerSeries ℂ,
          ψ v f = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) g) →
        ∃ a : O, algebraMap O E a = f) := by
  intro O
  classical
  let K0 := FractionRing (Polynomial ℂ)
  haveI : Algebra.IsIntegral K0 E := Algebra.IsIntegral.of_finite K0 E
  haveI : Algebra.IsSeparable K0 E := Algebra.IsSeparable.of_integral K0 E
  haveI : IsDedekindDomain O := inferInstance
  haveI : IsFractionRing O E :=
    integralClosure.isFractionRing_of_finite_extension (A := Polynomial ℂ) K0 E
  haveI : Module.Finite (Polynomial ℂ) O :=
    IsIntegralClosure.finite (Polynomial ℂ) K0 E O
  have hPC_O_inj : Function.Injective (algebraMap (Polynomial ℂ) O) := fun p q hpq => by
    have h1 := congrArg (algebraMap O E) hpq
    rw [← IsScalarTower.algebraMap_apply (Polynomial ℂ) O E,
        ← IsScalarTower.algebraMap_apply (Polynomial ℂ) O E,
        IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 E,
        IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 E] at h1
    exact (IsFractionRing.injective (Polynomial ℂ) K0) ((algebraMap K0 E).injective h1)
  have hOE_inj : Function.Injective (algebraMap O E) := IsFractionRing.injective O E
  -- 1. Uniform denominator clearing `d_O ∈ O \ {0}` for `D` on `O`:
  obtain ⟨s_mod, hs_mod⟩ := Module.Finite.fg_top (R := Polynomial ℂ) (M := O)
  let t_O : O := algebraMap (Polynomial ℂ) O Polynomial.X
  let s_gen : Finset O := insert t_O s_mod
  have hsurj_gen : ∀ g : s_gen,
      ∃ r s : O, s ≠ 0 ∧ D (algebraMap O E g.1) * algebraMap O E s = algebraMap O E r := by
    intro g
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors O) (D (algebraMap O E g.1))
    exact ⟨r, s.1, mem_nonZeroDivisors_iff_ne_zero.mp s.2, hrs⟩
  choose r_fn s_fn hs_ne hrs_eq using hsurj_gen
  let d_O : O := ∏ g : s_gen, s_fn g
  have hd_O_ne : d_O ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hs_ne g
  let S_clear : Subalgebra ℂ O :=
    { carrier := { x : O | ∃ y : O, algebraMap O E d_O * D (algebraMap O E x) = algebraMap O E y }
      mul_mem' := fun {x1 x2} ⟨y1, hy1⟩ ⟨y2, hy2⟩ =>
        ⟨x1 * y2 + x2 * y1, by
          rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
              ← mul_assoc, mul_comm (algebraMap O E d_O) (algebraMap O E x1), mul_assoc, hy2,
              ← mul_assoc, mul_comm (algebraMap O E d_O) (algebraMap O E x2), mul_assoc, hy1,
              map_add, map_mul, map_mul]⟩
      one_mem' := ⟨0, by rw [map_one, D.map_one_eq_zero, mul_zero, map_zero]⟩
      add_mem' := fun {x1 x2} ⟨y1, hy1⟩ ⟨y2, hy2⟩ =>
        ⟨y1 + y2, by rw [map_add, map_add, mul_add, hy1, hy2, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c =>
        ⟨0, by
          have hDc : D (algebraMap ℂ E c) = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, D.map_smul, D.map_one_eq_zero, smul_zero]
          rw [← IsScalarTower.algebraMap_apply ℂ O E, hDc, mul_zero, map_zero]⟩ }
  have hs_in_clear : ∀ g ∈ s_gen, g ∈ S_clear := by
    intro g hg
    refine ⟨r_fn ⟨g, hg⟩ * ∏ k ∈ Finset.univ.erase ⟨g, hg⟩, s_fn k, ?_⟩
    have hd_split : d_O = s_fn ⟨g, hg⟩ * ∏ k ∈ Finset.univ.erase ⟨g, hg⟩, s_fn k :=
      (Finset.mul_prod_erase Finset.univ s_fn (Finset.mem_univ ⟨g, hg⟩)).symm
    rw [hd_split, map_mul, map_mul]
    calc (algebraMap O E (s_fn ⟨g, hg⟩) *
            algebraMap O E (∏ k ∈ Finset.univ.erase ⟨g, hg⟩, s_fn k)) *
            D (algebraMap O E g)
        = (D (algebraMap O E g) * algebraMap O E (s_fn ⟨g, hg⟩)) *
            algebraMap O E (∏ k ∈ Finset.univ.erase ⟨g, hg⟩, s_fn k) := by ring
      _ = _ := by rw [hrs_eq ⟨g, hg⟩]
  have hPC_in_clear : ∀ p : Polynomial ℂ, algebraMap (Polynomial ℂ) O p ∈ S_clear := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => rw [map_add]; exact S_clear.add_mem ih1 ih2
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) O]
      exact S_clear.mul_mem (S_clear.algebraMap_mem c)
        (S_clear.pow_mem (hs_in_clear t_O (Finset.mem_insert_self _ _)) n)
  have hd_O_all : ∀ x : O, ∃ y : O,
      algebraMap O E d_O * D (algebraMap O E x) = algebraMap O E y := by
    intro x
    have hx_top : x ∈ (⊤ : Submodule (Polynomial ℂ) O) := Submodule.mem_top
    rw [← hs_mod, Finsupp.mem_span_iff_linearCombination] at hx_top
    rcases hx_top with ⟨l, rfl⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    change (∑ a ∈ l.support, l a • (a : O)) ∈ (S_clear : Set O)
    refine S_clear.sum_mem fun a _ => ?_
    rw [Algebra.smul_def]
    exact S_clear.mul_mem (hPC_in_clear (l a))
      (hs_in_clear a.1 (Finset.mem_insert_of_mem a.2))
  -- 2. Index type of all maximal ideals of `O` and DVR formal Laurent data at each `M`:
  let MaxSpec := { M : Ideal O // M.IsMaximal }
  have hplace_data : ∀ v : MaxSpec,
      ∃ (ψ_v : E →ₐ[ℂ] FractionRing (PowerSeries ℂ)) (ϖ_v : E),
        Function.Injective ψ_v ∧
        ψ_v ϖ_v = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) PowerSeries.X ∧
        (∀ f : E, ψ_v (D f) = ψ_v (D ϖ_v) * derivFracPS (ψ_v f)) ∧
        (∀ f : E,
          (∃ g : PowerSeries ℂ,
            ψ_v f = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) g) →
          ∃ r s : O, s ∉ v.1 ∧ f * algebraMap O E s = algebraMap O E r) := by
    rintro ⟨M, hM_max⟩
    haveI : M.IsMaximal := hM_max
    haveI : M.IsPrime := hM_max.isPrime
    haveI : Algebra.IsIntegral (Polynomial ℂ) O := IsIntegralClosure.isIntegral_algebra (Polynomial ℂ) E
    obtain ⟨hM_ne_bot, hC_surj⟩ := maxIdeal_ne_bot_and_residue_surj hPC_O_inj M
    let R_M := Localization.AtPrime M
    haveI : IsDiscreteValuationRing R_M :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hM_ne_bot R_M
    let hunit_E : ∀ y : M.primeCompl, IsUnit (algebraMap O E y.1) := fun y =>
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap O E) hOE_inj).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (M.primeCompl_le_nonZeroDivisors y.2)))
    let ιRM_E : R_M →+* E := IsLocalization.lift hunit_E
    letI : Algebra R_M E := ιRM_E.toAlgebra
    have htower_O_RM_E : ∀ x : O, algebraMap R_M E (algebraMap O R_M x) = algebraMap O E x :=
      fun x => IsLocalization.lift_eq hunit_E x
    haveI : IsScalarTower O R_M E := IsScalarTower.of_algebraMap_eq fun x => (htower_O_RM_E x).symm
    haveI : IsFractionRing R_M E :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M.primeCompl R_M E
    haveI : IsScalarTower ℂ R_M E := IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ O R_M, htower_O_RM_E,
          ← IsScalarTower.algebraMap_apply ℂ O E]
    -- Residue section `π_M : R_M →+* ℂ`:
    letI : Field (O ⧸ M) := Ideal.Quotient.field M
    let eRes : ℂ ≃+* (O ⧸ M) := RingEquiv.ofBijective (algebraMap ℂ (O ⧸ M))
      ⟨(algebraMap ℂ (O ⧸ M)).injective, hC_surj⟩
    have hunit_res : ∀ y : M.primeCompl, IsUnit (Ideal.Quotient.mk M y.1) := fun y =>
      isUnit_iff_ne_zero.mpr (mt (Ideal.Quotient.eq_zero_iff_mem).mp y.2)
    let q_M : R_M →+* (O ⧸ M) := IsLocalization.lift hunit_res
    let π_M : R_M →+* ℂ := eRes.symm.toRingHom.comp q_M
    have hπ_sec : ∀ c : ℂ, π_M (algebraMap ℂ R_M c) = c := fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ O R_M]
      change eRes.symm (q_M (algebraMap O R_M (algebraMap ℂ O c))) = c
      have hq : q_M (algebraMap O R_M (algebraMap ℂ O c)) = eRes c :=
        IsLocalization.lift_eq hunit_res (algebraMap ℂ O c)
      rw [hq, eRes.symm_apply_apply]
    have hπ_ker : ∀ x : R_M, π_M x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R_M := by
      intro x
      obtain ⟨⟨r, s⟩, hx⟩ := IsLocalization.surj M.primeCompl x
      dsimp only at hx
      change x * algebraMap O R_M s.1 = algebraMap O R_M r at hx
      have hs_unit_RM : IsUnit (algebraMap O R_M s.1) := IsLocalization.map_units R_M s
      have hq_s : q_M (algebraMap O R_M s.1) = Ideal.Quotient.mk M s.1 :=
        IsLocalization.lift_eq hunit_res s.1
      have hq_r : q_M (algebraMap O R_M r) = Ideal.Quotient.mk M r :=
        IsLocalization.lift_eq hunit_res r
      have hqs_ne : q_M (algebraMap O R_M s.1) ≠ 0 := by
        rw [hq_s]; exact mt Ideal.Quotient.eq_zero_iff_mem.mp s.2
      have hπ_zero : π_M x = 0 ↔ q_M x = 0 :=
        ⟨fun h => by
          have h1 := congrArg eRes h
          simpa [π_M] using h1,
         fun h => by simp [π_M, h]⟩
      have hqx_mul : q_M x * q_M (algebraMap O R_M s.1) = Ideal.Quotient.mk M r := by
        rw [← map_mul, hx, hq_r]
      have hq_iff : q_M x = 0 ↔ r ∈ M := by
        constructor
        · intro h0; rw [h0, zero_mul] at hqx_mul
          exact Ideal.Quotient.eq_zero_iff_mem.mp hqx_mul.symm
        · intro hrM
          have hr0 : Ideal.Quotient.mk M r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrM
          rw [hr0] at hqx_mul
          exact (mul_eq_zero.mp hqx_mul).resolve_right hqs_ne
      have hmax_iff : x ∈ IsLocalRing.maximalIdeal R_M ↔ r ∈ M := by
        have h1 : x ∈ IsLocalRing.maximalIdeal R_M ↔
            x * algebraMap O R_M s.1 ∈ IsLocalRing.maximalIdeal R_M :=
          ⟨fun hxM => Ideal.mul_mem_right _ _ hxM,
           fun hmul => by
             rcases hs_unit_RM with ⟨u, hu⟩
             rw [← hu] at hmul
             simpa [mul_assoc] using Ideal.mul_mem_right (↑u⁻¹ : R_M) _ hmul⟩
        rw [h1, hx]
        exact IsLocalization.AtPrime.to_map_mem_maximal_iff R_M M r
      exact hπ_zero.trans (hq_iff.trans hmax_iff.symm)
    -- Uniformizer `ϖ : R_M` and opaque ring isomorphism `eFrac : E ≃+* FractionRing R_M`:
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R_M
    obtain ⟨eFrac, heFrac_RM⟩ :
        ∃ e : E ≃+* FractionRing R_M,
          ∀ z : R_M, e (algebraMap R_M E z) = algebraMap R_M (FractionRing R_M) z :=
      ⟨(IsLocalization.algEquiv (nonZeroDivisors R_M) E (FractionRing R_M)).toRingEquiv,
       fun z => (IsLocalization.algEquiv (nonZeroDivisors R_M) E (FractionRing R_M)).commutes z⟩
    have heFrac_C : ∀ c : ℂ, eFrac (algebraMap ℂ E c) = algebraMap ℂ (FractionRing R_M) c := fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ R_M E, heFrac_RM,
          ← IsScalarTower.algebraMap_apply ℂ R_M (FractionRing R_M)]
    -- Transport `D` across `eFrac` to `D_Frac : Derivation ℂ (FractionRing R_M) (FractionRing R_M)`:
    have he_add : ∀ a b : E, eFrac (a + b) = eFrac a + eFrac b :=
      fun a b => eFrac.map_add' a b
    have hes_add : ∀ a b : FractionRing R_M, eFrac.symm (a + b) = eFrac.symm a + eFrac.symm b :=
      fun a b => eFrac.symm.map_add' a b
    let D_Frac : Derivation ℂ (FractionRing R_M) (FractionRing R_M) :=
      { toFun := fun z => eFrac (D (eFrac.symm z))
        map_add' := fun z1 z2 => by
          rw [hes_add, D.map_add, he_add]
        map_smul' := fun c z => by
          dsimp only [RingHom.id_apply]
          have hsymm_C : eFrac.symm (algebraMap ℂ (FractionRing R_M) c) = algebraMap ℂ E c := by
            apply eFrac.injective
            rw [RingEquiv.apply_symm_apply, heFrac_C]
          rw [Algebra.smul_def, map_mul eFrac.symm, hsymm_C, ← Algebra.smul_def, D.map_smul,
              Algebra.smul_def, map_mul eFrac, heFrac_C, ← Algebra.smul_def]
        map_one_eq_zero' := by
          change eFrac (D (eFrac.symm 1)) = 0
          rw [map_one eFrac.symm, D.map_one_eq_zero, map_zero eFrac]
        leibniz' := fun z1 z2 => by
          change eFrac (D (eFrac.symm (z1 * z2))) =
            z1 • eFrac (D (eFrac.symm z2)) + z2 • eFrac (D (eFrac.symm z1))
          rw [smul_eq_mul, smul_eq_mul, map_mul eFrac.symm, D.leibniz,
              smul_eq_mul, smul_eq_mul, he_add, map_mul eFrac, map_mul eFrac,
              RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] }
    -- Denominator clearing on `R_M` with `d0 = algebraMap O R_M d_O`:
    let d0 : R_M := algebraMap O R_M d_O
    have hORM_inj : Function.Injective (algebraMap O R_M) :=
      IsLocalization.injective R_M M.primeCompl_le_nonZeroDivisors
    have hd0_ne : d0 ≠ 0 := (map_ne_zero_iff (algebraMap O R_M) hORM_inj).mpr hd_O_ne
    have hd0_map : ∀ z : R_M, ∃ w : R_M,
        algebraMap R_M (FractionRing R_M) d0 * D_Frac (algebraMap R_M (FractionRing R_M) z) =
          algebraMap R_M (FractionRing R_M) w := by
      intro z
      obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj M.primeCompl z
      dsimp only at hz
      change z * algebraMap O R_M s.1 = algebraMap O R_M r at hz
      obtain ⟨u_s, hu_s⟩ := IsLocalization.map_units R_M s
      obtain ⟨yr, hyr⟩ := hd_O_all r
      obtain ⟨ys, hys⟩ := hd_O_all s.1
      let w : R_M := (algebraMap O R_M yr - z * algebraMap O R_M ys) * ↑(u_s⁻¹)
      refine ⟨w, ?_⟩
      apply eFrac.symm.injective
      have hsymm_RM : ∀ a : R_M, eFrac.symm (algebraMap R_M (FractionRing R_M) a) = algebraMap R_M E a :=
        fun a => eFrac.injective (by rw [RingEquiv.apply_symm_apply, heFrac_RM])
      rw [map_mul eFrac.symm, hsymm_RM, hsymm_RM]
      have hD_z : D_Frac (algebraMap R_M (FractionRing R_M) z) = eFrac (D (algebraMap R_M E z)) := by
        change eFrac (D (eFrac.symm (algebraMap R_M (FractionRing R_M) z))) = _
        rw [hsymm_RM]
      rw [hD_z, RingEquiv.symm_apply_apply]
      have hz_E : algebraMap R_M E z * algebraMap O E s.1 = algebraMap O E r := by
        rw [← htower_O_RM_E s.1, ← htower_O_RM_E r, ← map_mul, hz]
      have hDz_E := congrArg D hz_E
      simp only [D.leibniz, smul_eq_mul] at hDz_E
      have hd0_E : algebraMap R_M E d0 = algebraMap O E d_O := htower_O_RM_E d_O
      have hw_s : algebraMap R_M E w * algebraMap O E s.1 =
          algebraMap O E yr - algebraMap R_M E z * algebraMap O E ys := by
        dsimp only [w]
        rw [← htower_O_RM_E s.1, ← hu_s, ← map_mul, mul_assoc, Units.inv_mul, mul_one,
            map_sub, map_mul, htower_O_RM_E, htower_O_RM_E]
      have hsE_ne : algebraMap O E s.1 ≠ 0 := (hunit_E s).ne_zero
      apply mul_right_cancel₀ hsE_ne
      rw [hw_s, hd0_E, ← hyr, ← hys]
      linear_combination (algebraMap O E d_O) * hDz_E
    -- Instantiate `dvr_laurent_chain_rule`:
    let ψ_R := dvrToPowerSeriesAlgHom hϖ π_M hπ_sec hπ_ker
    let hψ_R := dvrToPowerSeriesAlgHom_injective_and_order hϖ π_M hπ_sec hπ_ker
    let ιPS := algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
    have hιPS_inj : Function.Injective ιPS :=
      IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
    let g_PS : R_M →+* FractionRing (PowerSeries ℂ) := ιPS.comp ψ_R.toRingHom
    let hψ_units : ∀ y : nonZeroDivisors R_M, IsUnit (g_PS y.1) := fun y =>
      isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff ιPS hιPS_inj).mpr
          ((map_ne_zero_iff ψ_R hψ_R.1).mpr (mem_nonZeroDivisors_iff_ne_zero.mp y.2)))
    let ψFrac : FractionRing R_M →+* FractionRing (PowerSeries ℂ) :=
      IsLocalization.lift hψ_units
    have hchain := dvr_laurent_chain_rule hϖ π_M hπ_sec hπ_ker D_Frac hd0_ne hd0_map
    let ψ_v : E →ₐ[ℂ] FractionRing (PowerSeries ℂ) :=
      { ψFrac.comp eFrac.toRingHom with
        commutes' := fun c => by
          change ψFrac (eFrac (algebraMap ℂ E c)) = algebraMap ℂ (FractionRing (PowerSeries ℂ)) c
          rw [heFrac_C, IsScalarTower.algebraMap_apply ℂ R_M (FractionRing R_M),
              IsLocalization.lift_eq hψ_units (algebraMap ℂ R_M c)]
          change ιPS (ψ_R (algebraMap ℂ R_M c)) = _
          rw [ψ_R.commutes]
          rfl }
    let ϖ_v : E := algebraMap R_M E ϖ
    have hψ_v_RM : ∀ z : R_M, ψ_v (algebraMap R_M E z) = ιPS (ψ_R z) := fun z => by
      change ψFrac (eFrac (algebraMap R_M E z)) = _
      rw [heFrac_RM, IsLocalization.lift_eq hψ_units z]
      rfl
    have hψ_v_inj : Function.Injective ψ_v := ψ_v.toRingHom.injective
    have hψ_v_ϖ : ψ_v ϖ_v = ιPS PowerSeries.X := by
      dsimp only [ϖ_v]
      rw [hψ_v_RM, dvrToPowerSeriesAlgHom_uniformizer hϖ π_M hπ_sec hπ_ker]
    have hψ_v_chain : ∀ f : E, ψ_v (D f) = ψ_v (D ϖ_v) * derivFracPS (ψ_v f) := fun f => by
      have hc1 := hchain (eFrac f)
      change ψFrac (eFrac (D (eFrac.symm (eFrac f)))) =
        ψFrac (eFrac (D (eFrac.symm (algebraMap R_M (FractionRing R_M) ϖ)))) *
          derivFracPS (ψFrac (eFrac f)) at hc1
      rw [RingEquiv.symm_apply_apply, ← heFrac_RM ϖ, RingEquiv.symm_apply_apply] at hc1
      exact hc1
    -- Holomorphic characterization `ψ_v f = ιPS g → f ∈ R_M`:
    have hψ_holo : ∀ f : E, (∃ g : PowerSeries ℂ, ψ_v f = ιPS g) →
        ∃ r s : O, s ∉ M ∧ f * algebraMap O E s = algebraMap O E r := by
      rintro f ⟨g, hfg⟩
      by_cases hf0 : f = 0
      · subst hf0; exact ⟨0, 1, Ideal.IsPrime.one_notMem hM_max.isPrime, by simp⟩
      · obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors R_M) f
        dsimp only at hxy
        change f * algebraMap R_M E y.1 = algebraMap R_M E x at hxy
        have hy_ne : y.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
        have hx_ne : x ≠ 0 := fun hx0 => by
          rw [hx0, map_zero] at hxy
          exact mul_ne_zero hf0
            ((map_ne_zero_iff (algebraMap R_M E) (IsFractionRing.injective R_M E)).mpr hy_ne) hxy
        obtain ⟨a, ux, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx_ne hϖ
        obtain ⟨b, uy, hy_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy_ne hϖ
        rw [hy_eq] at hxy
        have hb_le_a : b ≤ a := by
          by_contra hlt
          push Not at hlt
          let k := b - a
          have hk_pos : 1 ≤ k := by dsimp [k]; omega
          have hpow_b : (ϖ : R_M) ^ b = ϖ ^ a * ϖ ^ k := by
            rw [← pow_add]; congr 1; dsimp [k]; omega
          rw [hpow_b] at hxy
          have hϖa_ne : algebraMap R_M E (ϖ ^ a) ≠ 0 :=
            (map_ne_zero_iff (algebraMap R_M E) (IsFractionRing.injective R_M E)).mpr
              (pow_ne_zero a hϖ.ne_zero)
          have hcancel : f * algebraMap R_M E ((uy : R_M) * ϖ ^ k) = algebraMap R_M E (ux : R_M) := by
            apply mul_right_cancel₀ hϖa_ne
            calc f * algebraMap R_M E ((uy : R_M) * ϖ ^ k) * algebraMap R_M E (ϖ ^ a)
                = f * algebraMap R_M E ((uy : R_M) * (ϖ ^ a * ϖ ^ k)) := by
                    simp only [map_mul]; ring
              _ = algebraMap R_M E ((ux : R_M) * ϖ ^ a) := hxy
              _ = algebraMap R_M E (ux : R_M) * algebraMap R_M E (ϖ ^ a) := by rw [map_mul]
          have hmap_ψ := congrArg ψ_v hcancel
          rw [map_mul, hfg, hψ_v_RM, hψ_v_RM, map_mul, map_pow,
              dvrToPowerSeriesAlgHom_uniformizer hϖ π_M hπ_sec hπ_ker,
              ← ιPS.map_mul] at hmap_ψ
          have hps_eq := hιPS_inj hmap_ψ
          have hcc := congrArg PowerSeries.constantCoeff hps_eq
          obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rw [hm, pow_succ, map_mul, map_mul, map_mul, PowerSeries.constantCoeff_X,
              mul_zero, mul_zero, mul_zero] at hcc
          have hcc_ux : PowerSeries.constantCoeff (ψ_R (ux : R_M)) ≠ 0 :=
            (ux.isUnit.map (PowerSeries.constantCoeff.comp ψ_R.toRingHom)).ne_zero
          exact hcc_ux hcc.symm
        let z : R_M := (ux : R_M) * ↑(uy⁻¹) * ϖ ^ (a - b)
        have hf_z : f = algebraMap R_M E z := by
          have hyE_ne : algebraMap R_M E ((uy : R_M) * ϖ ^ b) ≠ 0 :=
            (map_ne_zero_iff (algebraMap R_M E) (IsFractionRing.injective R_M E)).mpr
              (hy_eq ▸ hy_ne)
          apply mul_right_cancel₀ hyE_ne
          rw [hxy, ← map_mul]
          congr 1
          dsimp only [z]
          have hpow_a : (ϖ : R_M) ^ (a - b) * ϖ ^ b = ϖ ^ a := by
            rw [← pow_add, Nat.sub_add_cancel hb_le_a]
          calc (ux : R_M) * ϖ ^ a
              = ((ux : R_M) * (↑(uy⁻¹) * (uy : R_M))) * (ϖ ^ (a - b) * ϖ ^ b) := by
                  rw [Units.inv_mul, mul_one, hpow_a]
            _ = (ux : R_M) * ↑(uy⁻¹) * ϖ ^ (a - b) * ((uy : R_M) * ϖ ^ b) := by ring
        obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.surj M.primeCompl z
        dsimp only at hzs
        change z * algebraMap O R_M s.1 = algebraMap O R_M r at hzs
        refine ⟨r, s.1, s.2, ?_⟩
        rw [hf_z, ← htower_O_RM_E s.1, ← htower_O_RM_E r, ← map_mul, hzs]
    exact ⟨ψ_v, ϖ_v, hψ_v_inj, hψ_v_ϖ, hψ_v_chain, hψ_holo⟩
  choose ψ ϖ hψ_inj hψ_ϖ hψ_chain hψ_holo using hplace_data
  refine ⟨MaxSpec, ψ, ϖ, hψ_inj, hψ_ϖ, hψ_chain, fun f hf => ?_⟩
  exact mem_domain_of_mem_all_maxIdeal_localizations (O := O) (L := E) fun M hM =>
    hψ_holo ⟨M, hM⟩ f (hf ⟨M, hM⟩)

end DedekindPlaces

/-! ## 5. Complete 1D Differential Phase Curve Interface `DimOneCurveModel` (`0 sorry`) -/

/-- Complete 1D differential phase curve model extracted from any centered unit-inertia `Fin 4`
equal-mass Newtonian trajectory with `sqDistZariskiDim a b z = 1`. -/
structure DimOneCurveModel where
  L : Type
  [instField : Field L]
  [instCharZero : CharZero L]
  [instAlgC : Algebra ℂ L]
  D : Derivation ℂ L L
  U0 : ℝ
  L0 : ℝ
  hU0_sq : 54 ≤ U0 ^ 2
  hUL_pos : 0 < U0 - L0 ^ 2
  x : Fin 17 → L
  Z : Fin 6 → L
  r : Fin 6 → L
  hZ_def : ∀ e : Fin 6, Z e = MvPolynomial.aeval x (jetSqDistC e)
  hr_def : ∀ e : Fin 6, r e = x (jetEdgeRecipIdx e)
  hZr_inv : ∀ e : Fin 6, Z e * (r e) ^ 2 = 1
  hZ_sum : (∑ e : Fin 6, Z e) = 4
  hZ_gram : MvPolynomial.aeval Z planarGramClearedMvPoly6 = 0
  hr_sum : (∑ e : Fin 6, r e) = algebraMap ℂ L (U0 : ℂ)
  hx0_r13 : x 0 * x 13 = 1
  hInertia0 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetInertia17) = 0
  hKin : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetKineticSum6) =
    algebraMap ℂ L ((4 * U0 : ℝ) : ℂ)
  hAng : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetAngMomSum6) =
    algebraMap ℂ L ((4 * L0 : ℝ) : ℂ)
  hODE : ∀ k : Fin 17, D (x k) = MvPolynomial.aeval x (jetFlow17C k)
  hZ_not_all_const : ¬(∀ e : Fin 6, ∃ c : ℂ, Z e = algebraMap ℂ L c)
  a_s : ℝ
  b_s : ℝ
  hab_s : a_s < b_s
  z_s : ℝ → Fin 4 → ℂ
  w_s : ℝ → Fin 4 → ℂ
  hSol_s : IsNewtonianSolutionC 1 m4 a_s b_s z_s w_s
  hcent_s : ∀ t : ℝ, centerOfMassC m4 (z_s t) = 0
  hI_s : ∀ t ∈ Ioo a_s b_s, momentOfInertiaC m4 (z_s t) = 1
  hU_s : ∀ t ∈ Ioo a_s b_s, potentialEnergyC 1 m4 (z_s t) = U0
  hL_s : ∀ t ∈ Ioo a_s b_s, angularMomentumC m4 (z_s t) (w_s t) = L0
  haeval_zero_iff : ∀ F : MvPolynomial (Fin 17) ℂ,
    MvPolynomial.aeval x F = 0 ↔
      ∀ t ∈ Ioo a_s b_s, MvPolynomial.aeval (jetCurveCC z_s w_s t) F = 0
  Place : Type
  ψ : Place → (L →ₐ[ℂ] FractionRing (PowerSeries ℂ))
  ϖ : Place → L
  hψ_inj : ∀ v : Place, Function.Injective (ψ v)
  hψ_ϖ : ∀ v : Place,
    ψ v (ϖ v) = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) PowerSeries.X
  hψ_chain : ∀ (v : Place) (f : L),
    ψ v (D f) = ψ v (D (ϖ v)) * derivFracPS (ψ v f)
  eq_const_of_holomorphic_everywhere : ∀ f : L,
    (∀ v : Place, ∃ g : PowerSeries ℂ,
      ψ v f = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) g) →
    ∃ c : ℂ, f = algebraMap ℂ L c

attribute [instance] DimOneCurveModel.instField DimOneCurveModel.instCharZero
  DimOneCurveModel.instAlgC

/-- `T ↦ T⁻¹` involution helpers on `K₀ = FractionRing (Polynomial ℂ)`. -/
private noncomputable def evInvK0' : Polynomial ℂ →+* FractionRing (Polynomial ℂ) :=
  (Polynomial.aeval
    (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X)⁻¹).toRingHom

private lemma evInvK0'_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) : evInvK0' p ≠ 0 := by
  intro h0
  let K0 := FractionRing (Polynomial ℂ)
  let ι0 : Polynomial ℂ →+* K0 := algebraMap (Polynomial ℂ) K0
  have hι0_inj : Function.Injective ι0 := IsFractionRing.injective (Polynomial ℂ) K0
  have hιX_ne : ι0 Polynomial.X ≠ 0 :=
    (map_ne_zero_iff ι0 hι0_inj).mpr Polynomial.X_ne_zero
  let d := p.natDegree
  have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  let p_rev : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (d - k)
  have hclear : (ι0 Polynomial.X) ^ d * evInvK0' p = ι0 p_rev := by
    dsimp only [p_rev, evInvK0']
    change (ι0 Polynomial.X) ^ d * Polynomial.aeval (ι0 Polynomial.X)⁻¹ p = _
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Algebra.smul_def]
    have hc : algebraMap ℂ K0 (p.coeff k) = ι0 (Polynomial.C (p.coeff k)) := rfl
    rw [hc, inv_pow, map_mul, map_pow]
    have hsplit : (ι0 Polynomial.X) ^ d = (ι0 Polynomial.X) ^ k * (ι0 Polynomial.X) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hsplit]
    calc (ι0 Polynomial.X) ^ k * (ι0 Polynomial.X) ^ (d - k) *
            (ι0 (Polynomial.C (p.coeff k)) * ((ι0 Polynomial.X) ^ k)⁻¹)
        = ι0 (Polynomial.C (p.coeff k)) *
            (((ι0 Polynomial.X) ^ k * ((ι0 Polynomial.X) ^ k)⁻¹) * (ι0 Polynomial.X) ^ (d - k)) := by ring
      _ = ι0 (Polynomial.C (p.coeff k)) * (ι0 Polynomial.X) ^ (d - k) := by
          rw [mul_inv_cancel₀ (pow_ne_zero k hιX_ne), one_mul]
  rw [h0, mul_zero] at hclear
  have hprev0 : p_rev = 0 := hι0_inj (hclear.symm.trans (map_zero ι0).symm)
  have hc0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) hprev0
  dsimp only [p_rev] at hc0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single d] at hc0
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero] at hc0
    exact hlc hc0
  · intro k hk _
    have hk_lt : k < d := by have := Finset.mem_range.mp hk; omega
    simp [Polynomial.coeff_X_pow, show 0 ≠ d - k by omega]
  · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

private lemma evInvK0'_units (y : nonZeroDivisors (Polynomial ℂ)) :
    IsUnit (evInvK0' y.1) :=
  isUnit_iff_ne_zero.mpr (evInvK0'_ne_zero y.1 (mem_nonZeroDivisors_iff_ne_zero.mp y.2))

private noncomputable def invHomK0' :
    FractionRing (Polynomial ℂ) →+* FractionRing (Polynomial ℂ) :=
  IsLocalization.lift evInvK0'_units

private lemma invHomK0'_apply_algebraMap (p : Polynomial ℂ) :
    invHomK0' (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) p) = evInvK0' p :=
  IsLocalization.lift_eq evInvK0'_units p

private lemma invHomK0'_involutive :
    invHomK0'.comp invHomK0' = RingHom.id (FractionRing (Polynomial ℂ)) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℂ))
  have hcomp : invHomK0'.comp (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) = evInvK0' :=
    RingHom.ext fun p => invHomK0'_apply_algebraMap p
  rw [RingHom.comp_assoc, hcomp]
  apply Polynomial.ringHom_ext'
  · ext c
    change invHomK0' (evInvK0' (Polynomial.C c)) =
      algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (Polynomial.C c)
    have hc1 : evInvK0' (Polynomial.C c) =
        algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (Polynomial.C c) := by
      dsimp [evInvK0']; simp; rfl
    rw [hc1, invHomK0'_apply_algebraMap, hc1]
  · change invHomK0' (evInvK0' Polynomial.X) =
      algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X
    have hx1 : evInvK0' Polynomial.X =
        (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X)⁻¹ := by
      dsimp [evInvK0']; simp
    rw [hx1, map_inv₀, invHomK0'_apply_algebraMap, hx1, inv_inv]

section MainConstruction

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Main 1D Differential Phase Curve Construction (`0 sorry`):**
Every centered unit-inertia `Fin 4` equal-mass Newtonian trajectory with `54 ≤ U²` and
`sqDistZariskiDim a b z = 1` produces a complete `DimOneCurveModel`. -/
theorem exists_dimOneCurveModel
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (hU_ge : ∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2)
    (hdim1 : sqDistZariskiDim a b z = 1) :
    Nonempty DimOneCurveModel := by
  classical
  -- 1. Stabilize to a nonempty subinterval `Ioo a_s b_s ⊆ Ioo a b` with prime differential `P₁₇`:
  obtain ⟨a_s, b_s, ha_s, hab_s, hb_s, hP17_prime, hP17_diff, _, hdim_le, hpos_pres⟩ :=
    exists_prime_diff_jetVanishingIdeal hSol hcent hI
  have hsub_ab : Ioo a_s b_s ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt ha_s ht.1, lt_of_lt_of_le ht.2 hb_s⟩
  have hnot_le0 : ¬(sqDistZariskiDim a b z ≤ 0) := by
    rw [hdim1]; decide
  have hdim_s : sqDistZariskiDim a_s b_s z = 1 :=
    eq_one_of_le_one_of_not_le_zero (hdim_le.trans hdim1.le) (hpos_pres hnot_le0)
  have hSol_s : IsNewtonianSolutionC 1 m4 a_s b_s z w :=
    { hab := hab_s
      hG := hSol.hG
      hm := hSol.hm
      collisionFree := fun t ht => hSol.collisionFree t (hsub_ab ht)
      hasDeriv_pos := fun t ht => hSol.hasDeriv_pos t (hsub_ab ht)
      hasDeriv_vel := fun t ht => hSol.hasDeriv_vel t (hsub_ab ht) }
  have hI_s : ∀ t ∈ Ioo a_s b_s, momentOfInertiaC m4 (z t) = 1 :=
    fun t ht => hI t (hsub_ab ht)
  obtain ⟨_, U0, _, hU_const, h2T_const⟩ :=
    constant_inertia_virial (by decide : 2 ≤ 4) hSol_s hcent hI_s
  let t_mid := (a_s + b_s) / 2
  have ht_mid : t_mid ∈ Ioo a_s b_s :=
    ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
  have hU0_sq : 54 ≤ U0 ^ 2 := by
    rw [← hU_const t_mid ht_mid]
    exact hU_ge t_mid (hsub_ab ht_mid)
  let L0 : ℝ := angularMomentumC m4 (z t_mid) (w t_mid)
  have hL_const : ∀ t ∈ Ioo a_s b_s, angularMomentumC m4 (z t) (w t) = L0 := fun t ht =>
    is_const_of_hasDerivAt_zero
      (fun u hu => hasDerivAt_angularMomentumC_zero hSol_s hu) ht ht_mid
  have hUL_pos : 0 < U0 - L0 ^ 2 :=
    sub_angMom_sq_pos_of_not_zariskiDim_le_zero hSol_s hcent hI_s
      (hpos_pres hnot_le0) hU_const h2T_const hL_const
  have hw_cent : ∀ t ∈ Ioo a_s b_s, centerOfMassC m4 (w t) = 0 := by
    intro t ht
    have hd_c : HasDerivAt (fun s => centerOfMassC m4 (z s)) (centerOfMassC m4 (w t)) t := by
      unfold centerOfMassC
      have hd_sum0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 4)))
        (A := fun (i : Fin 4) (s : ℝ) => (m4 i : ℂ) * z s i)
        fun i _ => (hSol_s.hasDeriv_pos t ht i).const_mul (m4 i : ℂ)
      have hfn : (∑ i ∈ (Finset.univ : Finset (Fin 4)), fun s : ℝ => (m4 i : ℂ) * z s i) =
          fun s : ℝ => ∑ i : Fin 4, (m4 i : ℂ) * z s i :=
        funext fun s => Finset.sum_apply s Finset.univ _
      rw [hfn] at hd_sum0
      exact hd_sum0.const_mul (totalMass m4 : ℂ)⁻¹
    have hzero_c : (fun s => centerOfMassC m4 (z s)) = fun _ => 0 := funext hcent
    rw [hzero_c] at hd_c
    exact hd_c.unique (hasDerivAt_const t (0 : ℂ))
  -- 2. Domain `A₁₇ = ℂ[X₀..X₁₆] ⧸ P₁₇`, fraction field `L`, derivation `D_L`, & `A_Z ↪ A₁₇`:
  let P17 := jetVanishingIdeal17 a_s b_s z w
  haveI : P17.IsPrime := hP17_prime
  let A17 := MvPolynomial (Fin 17) ℂ ⧸ P17
  haveI : IsDomain A17 := Ideal.Quotient.isDomain P17
  let D17 : Derivation ℂ A17 A17 :=
    quotientDerivation (polyLieDerivationC jetFlow17C) P17 hP17_diff
  let L := FractionRing A17
  haveI : CharZero A17 :=
    ⟨fun m n hmn => by
      have h1 : algebraMap ℂ A17 (m : ℂ) = algebraMap ℂ A17 (n : ℂ) := by
        rw [map_natCast, map_natCast]; exact hmn
      exact Nat.cast_injective (R := ℂ) ((algebraMap ℂ A17).injective h1)⟩
  haveI : CharZero L :=
    ⟨fun m n hmn => by
      have h1 : algebraMap A17 L (m : A17) = algebraMap A17 L (n : A17) := by
        rw [map_natCast, map_natCast]; exact hmn
      exact Nat.cast_injective (R := A17) ((IsFractionRing.injective A17 L) h1)⟩
  let D_L : Derivation ℂ L L := fractionRingDerivation D17
  let ι17 : A17 →+* L := algebraMap A17 L
  have hι17_inj : Function.Injective ι17 := IsFractionRing.injective A17 L
  let mk17 : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] A17 := Ideal.Quotient.mkₐ ℂ P17
  let evL : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] L :=
    (IsScalarTower.toAlgHom ℂ A17 L).comp mk17
  let x : Fin 17 → L := fun k => evL (MvPolynomial.X k)
  have hevL_eq : ∀ F : MvPolynomial (Fin 17) ℂ, MvPolynomial.aeval x F = evL F := by
    intro F
    refine DFunLike.congr_fun ?_ F
    apply MvPolynomial.algHom_ext; intro k; simp [x]
  have hmem_P17_zero : ∀ F : MvPolynomial (Fin 17) ℂ,
      (∀ t ∈ Ioo a_s b_s, MvPolynomial.aeval (jetCurveCC z w t) F = 0) →
      MvPolynomial.aeval x F = 0 := by
    intro F hF
    rw [hevL_eq]
    have hP : F ∈ P17 := by
      dsimp only [P17]
      unfold jetVanishingIdeal17
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨t, ht, rfl⟩
      exact hF t ht
    change ι17 (Ideal.Quotient.mk P17 F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  let Z : Fin 6 → L := fun e => MvPolynomial.aeval x (jetSqDistC e)
  let r : Fin 6 → L := fun e => x (jetEdgeRecipIdx e)
  -- Injection `A_Z ↪ A₁₇`:
  let IZ := sqDistVanishingIdeal a_s b_s z
  let sqToJet : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 17) ℂ :=
    MvPolynomial.aeval jetSqDistC
  have haeval_sqToJet : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (v : Fin 17 → R)
      (F : MvPolynomial (Fin 6) ℂ),
      MvPolynomial.aeval v (sqToJet F) =
        MvPolynomial.aeval (fun e => MvPolynomial.aeval v (jetSqDistC e)) F := by
    intro R _ _ v F
    have hhom : (MvPolynomial.aeval v).comp sqToJet =
        MvPolynomial.aeval (fun e => MvPolynomial.aeval v (jetSqDistC e)) := by
      apply MvPolynomial.algHom_ext
      intro e; simp [sqToJet]
    exact DFunLike.congr_fun hhom F
  have hcomap_P17 : P17.comap sqToJet = IZ := by
    ext F
    dsimp only [P17, IZ]
    unfold jetVanishingIdeal17 sqDistVanishingIdeal
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · rintro h _ ⟨t, ht, rfl⟩
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have h1 := h (jetCurveCC z w t) ⟨t, ht, rfl⟩
      have hcomp : MvPolynomial.aeval (jetCurveCC z w t) (sqToJet F) =
          MvPolynomial.aeval (sqDistVec (z t)) F := by
        rw [haeval_sqToJet]
        have hfn : (fun e => MvPolynomial.aeval (jetCurveCC z w t) (jetSqDistC e)) =
            sqDistVec (z t) := funext fun e => aeval_jetSqDistC (w := w t) hne03 e
        rw [hfn]
      dsimp only [Function.comp_apply]
      rwa [hcomp] at h1
    · rintro h _ ⟨t, ht, rfl⟩
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have hcomp : MvPolynomial.aeval (jetCurveCC z w t) (sqToJet F) =
          MvPolynomial.aeval (sqDistVec (z t)) F := by
        rw [haeval_sqToJet]
        have hfn : (fun e => MvPolynomial.aeval (jetCurveCC z w t) (jetSqDistC e)) =
            sqDistVec (z t) := funext fun e => aeval_jetSqDistC (w := w t) hne03 e
        rw [hfn]
      rw [hcomp]
      exact h ((sqDistVec ∘ z) t) ⟨t, ht, rfl⟩
  haveI : IZ.IsPrime := hcomap_P17 ▸ Ideal.IsPrime.comap sqToJet
  let AZ := MvPolynomial (Fin 6) ℂ ⧸ IZ
  haveI : IsDomain AZ := Ideal.Quotient.isDomain IZ
  let ιZ17 : AZ →ₐ[ℂ] A17 :=
    Ideal.Quotient.liftₐ IZ (mk17.comp sqToJet) fun F hF => by
      change Ideal.Quotient.mk P17 (sqToJet F) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap_P17]
      exact hF
  have hιZ17_inj : Function.Injective ιZ17 := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rcases Ideal.Quotient.mk_surjective y with ⟨F, rfl⟩
    change Ideal.Quotient.mk P17 (sqToJet F) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap_P17] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  -- 3. Algebraic identities in `L`:
  have hODE : ∀ k : Fin 17, D_L (x k) = MvPolynomial.aeval x (jetFlow17C k) := by
    intro k
    rw [hevL_eq]
    change D_L (ι17 (Ideal.Quotient.mk P17 (MvPolynomial.X k))) =
      ι17 (Ideal.Quotient.mk P17 (jetFlow17C k))
    rw [fractionRingDerivation_algebraMap]
    change ι17 (Ideal.Quotient.mk P17 (polyLieDerivC jetFlow17C (MvPolynomial.X k))) = _
    congr 2
    unfold polyLieDerivC
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      have hp0 : MvPolynomial.pderiv m (MvPolynomial.X k : MvPolynomial (Fin 17) ℂ) = 0 := by
        rw [MvPolynomial.pderiv_X]; simp [hmk.symm]
      rw [hp0, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hZr_inv : ∀ e : Fin 6, Z e * (r e) ^ 2 = 1 := by
    intro e
    have hsub0 : MvPolynomial.aeval x
        (jetSqDistC e * (MvPolynomial.X (jetEdgeRecipIdx e)) ^ 2 - 1) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have hne_e : z t (sqDistPair e).1 ≠ z t (sqDistPair e).2 :=
        (hSol_s.collisionFree t ht).ne (sqDistPair_fst_ne_snd e)
      have hpos_e : 0 < distEdge (z t) e :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hne_e.symm)
      rw [map_sub, map_mul, map_pow, map_one, aeval_jetSqDistC hne03 e]
      have hrec : MvPolynomial.aeval (fun k => ((jetStateC (z t) (w t) k : ℝ) : ℂ))
          (MvPolynomial.X (jetEdgeRecipIdx e) : MvPolynomial (Fin 17) ℂ) =
          (((distEdge (z t) e)⁻¹ : ℝ) : ℂ) := by
        rw [MvPolynomial.aeval_X]
        dsimp only [jetEdgeRecipIdx]
        have h1 := aeval_jetRecip' (z t) (w t) (sqDistPair_fst_ne_snd e)
        unfold jetRecip at h1
        rw [MvPolynomial.aeval_X] at h1
        rw [h1]; rfl
      rw [hrec]
      dsimp only [sqDistVec_apply]
      have hpe_c : (distEdge (z t) e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos_e.ne'
      push_cast; field_simp [hpe_c]; ring
    rw [map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X] at hsub0
    exact sub_eq_zero.mp hsub0
  have hInertia0 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetInertia17) = 0 := by
    refine hmem_P17_zero _ fun t ht => ?_
    unfold jetCurveCC jetCurveC
    rw [aeval_map_real_to_complex_jet,
        aeval_jetInertia17 (hcent t) ((hSol_s.collisionFree t ht).ne (by decide)),
        hI_s t ht, sub_self, mul_zero, Complex.ofReal_zero]
  have hZ_sum : (∑ e : Fin 6, Z e) = 4 := by
    have h1 := hInertia0
    unfold jetInertia17 at h1
    rw [map_sub, map_sum, MvPolynomial.map_C, map_sub, map_sum, MvPolynomial.aeval_C] at h1
    have hsum_eq : (∑ e : Fin 6,
          MvPolynomial.aeval x
            (MvPolynomial.map (algebraMap ℝ ℂ)
              ((jetPos1 (sqDistPair e).2 - jetPos1 (sqDistPair e).1) ^ 2 +
                (jetPos2 (sqDistPair e).2 - jetPos2 (sqDistPair e).1) ^ 2))) =
        ∑ e : Fin 6, Z e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [Z, jetSqDistC, jetPos1C, jetPos2C]
      simp [map_add, map_sub, map_pow]
    rw [hsum_eq] at h1
    have hc4 : algebraMap ℂ L ((algebraMap ℝ ℂ) 4) = (4 : L) := by
      rw [map_ofNat, map_ofNat]
    rw [hc4] at h1
    exact sub_eq_zero.mp h1
  have hZ_gram : MvPolynomial.aeval Z planarGramClearedMvPoly6 = 0 := by
    have hcomp : MvPolynomial.aeval Z planarGramClearedMvPoly6 =
        MvPolynomial.aeval x (sqToJet planarGramClearedMvPoly6) :=
      (haeval_sqToJet x planarGramClearedMvPoly6).symm
    rw [hcomp]
    refine hmem_P17_zero _ fun t ht => ?_
    have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
    have hc2 : MvPolynomial.aeval (jetCurveCC z w t) (sqToJet planarGramClearedMvPoly6) =
        MvPolynomial.aeval (sqDistVec (z t)) planarGramClearedMvPoly6 := by
      rw [haeval_sqToJet]
      have hfn : (fun e => MvPolynomial.aeval (jetCurveCC z w t) (jetSqDistC e)) =
          sqDistVec (z t) := funext fun e => aeval_jetSqDistC (w := w t) hne03 e
      rw [hfn]
    rw [hc2]
    exact aeval_planarGramClearedMvPoly6_sqDistVec (z t)
  have hr_sum : (∑ e : Fin 6, r e) = algebraMap ℂ L (U0 : ℂ) := by
    have hsub0 : MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap ℝ ℂ) jetPotential6 - MvPolynomial.C (U0 : ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      rw [map_sub, aeval_map_real_to_complex_jet, MvPolynomial.aeval_C, aeval_jetPotential6,
          hU_const t ht]
      exact sub_self _
    rw [map_sub, MvPolynomial.aeval_C] at hsub0
    have hpot_eq : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetPotential6) =
        ∑ e : Fin 6, r e := by
      unfold jetPotential6
      rw [Fin.sum_univ_six]
      dsimp only [r, jetEdgeRecipIdx, sqDistPair, Matrix.cons_val, jetRecipIdx]
      simp [map_add]
    rw [hpot_eq] at hsub0
    exact sub_eq_zero.mp hsub0
  have hx0_r13 : x 0 * x 13 = 1 := by
    have hsub0 : MvPolynomial.aeval x
        ((MvPolynomial.X 0 * MvPolynomial.X 13 - 1 : MvPolynomial (Fin 17) ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne03)
      simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, jetCurveCC, jetCurveC, jetStateC]
      rw [norm_sub_rev (z t 3) (z t 0)]
      have hpc : (‖z t 0 - z t 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; rw [mul_inv_cancel₀ hpc, sub_self]
    rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hsub0
    exact sub_eq_zero.mp hsub0
  have hKin : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetKineticSum6) =
      algebraMap ℂ L ((4 * U0 : ℝ) : ℂ) := by
    have hsub0 : MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap ℝ ℂ) jetKineticSum6 -
          MvPolynomial.C ((4 * U0 : ℝ) : ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      rw [map_sub, aeval_map_real_to_complex_jet, MvPolynomial.aeval_C,
          aeval_jetKineticSum6 (hw_cent t ht) ((hSol_s.collisionFree t ht).ne (by decide)),
          h2T_const t ht]
      exact sub_self _
    rw [map_sub, MvPolynomial.aeval_C] at hsub0
    exact sub_eq_zero.mp hsub0
  have hAng : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetAngMomSum6) =
      algebraMap ℂ L ((4 * L0 : ℝ) : ℂ) := by
    have hsub0 : MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap ℝ ℂ) jetAngMomSum6 -
          MvPolynomial.C ((4 * L0 : ℝ) : ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      rw [map_sub, aeval_map_real_to_complex_jet, MvPolynomial.aeval_C,
          aeval_jetAngMomSum6 (hcent t) (hw_cent t ht)
            ((hSol_s.collisionFree t ht).ne (by decide)),
          hL_const t ht]
      exact sub_self _
    rw [map_sub, MvPolynomial.aeval_C] at hsub0
    exact sub_eq_zero.mp hsub0
  -- 4. 1D transcendence base `ℂ[T] ↪ A_Z ↪ A₁₇` & `[L : ℂ(T)] < ∞`:
  have hIZ_ne_top : IZ ≠ ⊤ := Ideal.IsPrime.ne_top ‹_›
  obtain ⟨g_AZ, hg_AZ_inj, hg_AZ_int⟩ := exists_poly_base_of_ringKrullDim_eq_one IZ hIZ_ne_top hdim_s
  let g17 : Polynomial ℂ →ₐ[ℂ] A17 := ιZ17.comp g_AZ
  have hg17_inj : Function.Injective g17 := hιZ17_inj.comp hg_AZ_inj
  let gL : Polynomial ℂ →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ A17 L).comp g17
  have hgL_inj : Function.Injective gL := hι17_inj.comp hg17_inj
  let K0 := FractionRing (Polynomial ℂ)
  have hgL_units : ∀ y : nonZeroDivisors (Polynomial ℂ), IsUnit (gL y.1) := fun y =>
    isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff gL hgL_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp y.2))
  let ιK0_L : FractionRing (Polynomial ℂ) →+* L := IsLocalization.lift hgL_units
  letI : Algebra (Polynomial ℂ) L := gL.toRingHom.toAlgebra
  letI : Algebra (FractionRing (Polynomial ℂ)) L := ιK0_L.toAlgebra
  haveI : IsScalarTower ℂ (Polynomial ℂ) L :=
    IsScalarTower.of_algebraMap_eq fun c => (gL.commutes c).symm
  haveI : IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) L :=
    IsScalarTower.of_algebraMap_eq fun p => (IsLocalization.lift_eq hgL_units p).symm
  let T : L := algebraMap (Polynomial ℂ) L Polynomial.X
  -- Integrality of `Z 0..5`, `r 0..5`, `x 0..4` over `K0`:
  have hZ_AZ_eq : ∀ e : Fin 6, Z e = ι17 (ιZ17 (Ideal.Quotient.mk IZ (MvPolynomial.X e))) := by
    intro e
    dsimp only [Z]
    rw [hevL_eq]
    change ι17 (mk17 (jetSqDistC e)) = ι17 (mk17 (sqToJet (MvPolynomial.X e)))
    dsimp only [sqToJet]
    rw [MvPolynomial.aeval_X]
  have hZ_int_K0 : ∀ e : Fin 6, IsIntegral K0 (Z e) := by
    intro e
    obtain ⟨Q, hQ_mon, hQ_root⟩ := hg_AZ_int (Ideal.Quotient.mk IZ (MvPolynomial.X e))
    have hint_PC : IsIntegral (Polynomial ℂ) (Z e) := by
      refine ⟨Q, hQ_mon, ?_⟩
      have h1 := congrArg (ι17.comp ιZ17.toRingHom) hQ_root
      rw [map_zero, Polynomial.hom_eval₂] at h1
      rwa [hZ_AZ_eq e]
    exact hint_PC.tower_top
  have hZ_ne : ∀ e : Fin 6, Z e ≠ 0 := fun e h0 => by
    have h1 := hZr_inv e; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hx0_ne : x 0 ≠ 0 := fun h0 => by
    have h1 := hx0_r13; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  -- Build finite-dimensional shape intermediate field `K_shape / K0`:
  have hquad_int : ∀ {u c : L}, IsIntegral K0 c → u ^ 2 = c → IsIntegral K0 u := by
    intro u c ⟨P, hP_mon, hP_eval⟩ hu2
    refine ⟨Polynomial.expand K0 2 P, hP_mon.expand (by decide), ?_⟩
    rwa [← Polynomial.aeval_def, Polynomial.expand_aeval, hu2, Polynomial.aeval_def]
  have hint_of_mem : ∀ (F : IntermediateField K0 L) [FiniteDimensional K0 F] {u : L},
      u ∈ F → IsIntegral K0 u := fun F _ u hu =>
    (isIntegral_algHom_iff F.val Subtype.val_injective).mpr
      (IsIntegral.of_finite K0 (⟨u, hu⟩ : F))
  have hr_int_K0 : ∀ e : Fin 6, IsIntegral K0 (r e) := by
    intro e
    have hre2 : (r e) ^ 2 = (Z e)⁻¹ :=
      eq_inv_of_mul_eq_one_right (hZr_inv e)
    let Fz : IntermediateField K0 L := IntermediateField.adjoin K0 ({Z e} : Set L)
    have hZ_mem : Z e ∈ Fz := IntermediateField.subset_adjoin K0 ({Z e} : Set L) (Set.mem_singleton _)
    have hZinv_mem : (Z e)⁻¹ ∈ Fz := Fz.inv_mem hZ_mem
    haveI : FiniteDimensional K0 Fz :=
      IntermediateField.finiteDimensional_adjoin fun y hy => by
        rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hZ_int_K0 e
    exact hquad_int (hint_of_mem Fz hZinv_mem) hre2
  have hx0_sq : (x 0) ^ 2 = Z 2 := by
    dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
    simp [x]
  have hx0_int : IsIntegral K0 (x 0) := hquad_int (hZ_int_K0 2) hx0_sq
  have hx1_eq : x 1 = (Z 4 + Z 2 - Z 0) / (2 * x 0) := by
    have hZ4 : Z 4 = x 1 ^ 2 + x 2 ^ 2 := by
      dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
      simp [x]
    have hZ0 : Z 0 = (x 1 - x 0) ^ 2 + x 2 ^ 2 := by
      dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
      simp [x]
    have h2x0_ne : 2 * x 0 ≠ 0 := mul_ne_zero two_ne_zero hx0_ne
    rw [eq_div_iff h2x0_ne, hZ4, ← hx0_sq, hZ0]; ring
  have hx3_eq : x 3 = (Z 5 + Z 2 - Z 1) / (2 * x 0) := by
    have hZ5 : Z 5 = x 3 ^ 2 + x 4 ^ 2 := by
      dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
      simp [x]
    have hZ1 : Z 1 = (x 3 - x 0) ^ 2 + x 4 ^ 2 := by
      dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
      simp [x]
    have h2x0_ne : 2 * x 0 ≠ 0 := mul_ne_zero two_ne_zero hx0_ne
    rw [eq_div_iff h2x0_ne, hZ5, ← hx0_sq, hZ1]; ring
  let S_base : Finset L := (Finset.univ.image Z) ∪ (Finset.univ.image r) ∪ {x 0}
  let F_base : IntermediateField K0 L := IntermediateField.adjoin K0 (S_base : Set L)
  haveI : FiniteDimensional K0 F_base :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      simp only [S_base, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hy
      rcases hy with (⟨e, rfl⟩ | ⟨e, rfl⟩) | rfl
      · exact hZ_int_K0 e
      · exact hr_int_K0 e
      · exact hx0_int
  have hZ_in_Fb : ∀ e : Fin 6, Z e ∈ F_base := fun e =>
    IntermediateField.subset_adjoin K0 (S_base : Set L) (by simp [S_base])
  have hx0_in_Fb : x 0 ∈ F_base :=
    IntermediateField.subset_adjoin K0 (S_base : Set L) (by simp [S_base])
  have hx1_in_Fb : x 1 ∈ F_base := by
    rw [hx1_eq]
    exact F_base.div_mem (F_base.sub_mem (F_base.add_mem (hZ_in_Fb 4) (hZ_in_Fb 2)) (hZ_in_Fb 0))
      (F_base.mul_mem (F_base.natCast_mem 2) hx0_in_Fb)
  have hx3_in_Fb : x 3 ∈ F_base := by
    rw [hx3_eq]
    exact F_base.div_mem (F_base.sub_mem (F_base.add_mem (hZ_in_Fb 5) (hZ_in_Fb 2)) (hZ_in_Fb 1))
      (F_base.mul_mem (F_base.natCast_mem 2) hx0_in_Fb)
  have hx1_int : IsIntegral K0 (x 1) := hint_of_mem F_base hx1_in_Fb
  have hx3_int : IsIntegral K0 (x 3) := hint_of_mem F_base hx3_in_Fb
  have hx2_sq : (x 2) ^ 2 = Z 4 - x 1 ^ 2 := by
    have hZ4 : Z 4 = x 1 ^ 2 + x 2 ^ 2 := by
      dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
      simp [x]
    linear_combination -hZ4
  have hx4_sq : (x 4) ^ 2 = Z 5 - x 3 ^ 2 := by
    have hZ5 : Z 5 = x 3 ^ 2 + x 4 ^ 2 := by
      dsimp only [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2]
      simp [x]
    linear_combination -hZ5
  have hx2_int : IsIntegral K0 (x 2) :=
    hquad_int (hint_of_mem F_base
      (F_base.sub_mem (hZ_in_Fb 4) (F_base.toSubalgebra.pow_mem hx1_in_Fb 2))) hx2_sq
  have hx4_int : IsIntegral K0 (x 4) :=
    hquad_int (hint_of_mem F_base
      (F_base.sub_mem (hZ_in_Fb 5) (F_base.toSubalgebra.pow_mem hx3_in_Fb 2))) hx4_sq
  let S_shape : Finset L := S_base ∪ {x 1, x 2, x 3, x 4}
  let K_shape : IntermediateField K0 L := IntermediateField.adjoin K0 (S_shape : Set L)
  haveI : FiniteDimensional K0 K_shape :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      simp only [S_shape, S_base, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_range,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with ((⟨e, rfl⟩ | ⟨e, rfl⟩) | rfl) | (rfl | rfl | rfl | rfl)
      · exact hZ_int_K0 e
      · exact hr_int_K0 e
      · exact hx0_int
      · exact hx1_int
      · exact hx2_int
      · exact hx3_int
      · exact hx4_int
  have hx_pos_mem : ∀ m : Fin 5, x ⟨m.1, by omega⟩ ∈ K_shape := by
    intro m
    fin_cases m <;>
      exact IntermediateField.subset_adjoin K0 (S_shape : Set L) (by simp [S_shape, S_base])
  have hx_pos_int : ∀ m : Fin 5, IsIntegral K0 (x ⟨m.1, by omega⟩) := fun m =>
    hint_of_mem K_shape (hx_pos_mem m)
  -- Express `D_L (x 0..4) = A m * D_L T` with `A m ∈ K_shape`:
  choose A_fn hA_mem hA_deriv using fun m : Fin 5 =>
    exists_deriv_eq_mul_deriv_T_mem_intermediateField D_L K_shape (hx_pos_mem m) (hx_pos_int m)
  -- Express `x 5..10` via `hODE (0..4)` and `ω_L = x 13 * x 6`:
  let ω_L : L := x 13 * x 6
  have hx5_eq : x 5 = D_L (x 0) := by
    have h := hODE 0
    unfold jetFlow17C jetFlow17 at h
    simpa [x] using h.symm
  have hx6_eq : x 6 = x 0 * ω_L := by
    dsimp only [ω_L]
    calc x 6 = (x 0 * x 13) * x 6 := by rw [hx0_r13, one_mul]
      _ = x 0 * (x 13 * x 6) := by ring
  have hx7_eq : x 7 = D_L (x 1) - ω_L * x 2 := by
    have h := hODE 1
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X] at h
    dsimp only [ω_L]
    change D_L (x 1) = x 7 + x 13 * x 6 * x 2 at h
    linear_combination -h
  have hx8_eq : x 8 = D_L (x 2) + ω_L * x 1 := by
    have h := hODE 2
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X] at h
    dsimp only [ω_L]
    change D_L (x 2) = x 8 - x 13 * x 6 * x 1 at h
    linear_combination -h
  have hx9_eq : x 9 = D_L (x 3) - ω_L * x 4 := by
    have h := hODE 3
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X] at h
    dsimp only [ω_L]
    change D_L (x 3) = x 9 + x 13 * x 6 * x 4 at h
    linear_combination -h
  have hx10_eq : x 10 = D_L (x 4) + ω_L * x 3 := by
    have h := hODE 4
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X] at h
    dsimp only [ω_L]
    change D_L (x 4) = x 10 - x 13 * x 6 * x 3 at h
    linear_combination -h
  -- Apply `rotating_frame_kinetic_angMom_id`:
  obtain ⟨hAng_id, hKin_id⟩ :=
    rotating_frame_kinetic_angMom_id (x 0) (x 1) (x 2) (x 3) (x 4)
      (D_L (x 0)) (D_L (x 1)) (D_L (x 2)) (D_L (x 3)) (D_L (x 4)) ω_L
  let p1_vec : Fin 4 → L := vec4 (x 0) (x 1) (x 3) 0
  let p2_vec : Fin 4 → L := vec4 0 (x 2) (x 4) 0
  let a1_vec : Fin 4 → L := vec4 (A_fn 0) (A_fn 1) (A_fn 3) 0
  let a2_vec : Fin 4 → L := vec4 0 (A_fn 2) (A_fn 4) 0
  have hIsum_4 : (∑ e : Fin 6,
      ((p1_vec (sqDistPair e).2 - p1_vec (sqDistPair e).1) ^ 2 +
        (p2_vec (sqDistPair e).2 - p2_vec (sqDistPair e).1) ^ 2)) = 4 := by
    rw [← hZ_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    fin_cases e <;>
      simp [Z, jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2, p1_vec, p2_vec, vec4, x]
  have hKsum_eq : (∑ e : Fin 6,
      ((vec4 (D_L (x 0)) (D_L (x 1) - ω_L * x 2) (D_L (x 3) - ω_L * x 4) 0 (sqDistPair e).2 -
          vec4 (D_L (x 0)) (D_L (x 1) - ω_L * x 2) (D_L (x 3) - ω_L * x 4) 0 (sqDistPair e).1) ^ 2 +
        (vec4 (x 0 * ω_L) (D_L (x 2) + ω_L * x 1) (D_L (x 4) + ω_L * x 3) 0 (sqDistPair e).2 -
          vec4 (x 0 * ω_L) (D_L (x 2) + ω_L * x 1) (D_L (x 4) + ω_L * x 3) 0 (sqDistPair e).1) ^ 2)) =
      algebraMap ℂ L ((4 * U0 : ℝ) : ℂ) := by
    rw [← hx5_eq, ← hx6_eq, ← hx7_eq, ← hx8_eq, ← hx9_eq, ← hx10_eq, ← hKin]
    unfold jetKineticSum6
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    fin_cases e <;>
      simp [sqDistPair, Matrix.cons_val, jetVel1, jetVel2, vec4, x, map_add, map_sub, map_pow]
  have hAsum_eq : (∑ e : Fin 6,
      ((p1_vec (sqDistPair e).2 - p1_vec (sqDistPair e).1) *
          (vec4 (x 0 * ω_L) (D_L (x 2) + ω_L * x 1) (D_L (x 4) + ω_L * x 3) 0 (sqDistPair e).2 -
            vec4 (x 0 * ω_L) (D_L (x 2) + ω_L * x 1) (D_L (x 4) + ω_L * x 3) 0 (sqDistPair e).1) -
        (p2_vec (sqDistPair e).2 - p2_vec (sqDistPair e).1) *
          (vec4 (D_L (x 0)) (D_L (x 1) - ω_L * x 2) (D_L (x 3) - ω_L * x 4) 0 (sqDistPair e).2 -
            vec4 (D_L (x 0)) (D_L (x 1) - ω_L * x 2) (D_L (x 3) - ω_L * x 4) 0 (sqDistPair e).1))) =
      algebraMap ℂ L ((4 * L0 : ℝ) : ℂ) := by
    rw [← hx5_eq, ← hx6_eq, ← hx7_eq, ← hx8_eq, ← hx9_eq, ← hx10_eq, ← hAng]
    unfold jetAngMomSum6
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    fin_cases e <;>
      (simp [sqDistPair, Matrix.cons_val, jetPos1, jetPos2, jetVel1, jetVel2, p1_vec, p2_vec, vec4, x,
        map_sub, map_mul]; try ring)
  -- Factor `(D_L T)^2` out of `4 * Kshape - Ashape^2`:
  let K_A : L := ∑ e : Fin 6,
    ((a1_vec (sqDistPair e).2 - a1_vec (sqDistPair e).1) ^ 2 +
      (a2_vec (sqDistPair e).2 - a2_vec (sqDistPair e).1) ^ 2)
  let A_A : L := ∑ e : Fin 6,
    ((p1_vec (sqDistPair e).2 - p1_vec (sqDistPair e).1) *
        (a2_vec (sqDistPair e).2 - a2_vec (sqDistPair e).1) -
      (p2_vec (sqDistPair e).2 - p2_vec (sqDistPair e).1) *
        (a1_vec (sqDistPair e).2 - a1_vec (sqDistPair e).1))
  let H_A : L := 4 * K_A - A_A ^ 2
  have hDx0 : D_L (x 0) = A_fn 0 * D_L T := hA_deriv 0
  have hDx1 : D_L (x 1) = A_fn 1 * D_L T := hA_deriv 1
  have hDx2 : D_L (x 2) = A_fn 2 * D_L T := hA_deriv 2
  have hDx3 : D_L (x 3) = A_fn 3 * D_L T := hA_deriv 3
  have hDx4 : D_L (x 4) = A_fn 4 * D_L T := hA_deriv 4
  have hAshape_fac : (∑ e : Fin 6,
      ((p1_vec (sqDistPair e).2 - p1_vec (sqDistPair e).1) *
          (vec4 0 (D_L (x 2)) (D_L (x 4)) 0 (sqDistPair e).2 -
            vec4 0 (D_L (x 2)) (D_L (x 4)) 0 (sqDistPair e).1) -
        (p2_vec (sqDistPair e).2 - p2_vec (sqDistPair e).1) *
          (vec4 (D_L (x 0)) (D_L (x 1)) (D_L (x 3)) 0 (sqDistPair e).2 -
            vec4 (D_L (x 0)) (D_L (x 1)) (D_L (x 3)) 0 (sqDistPair e).1))) =
      A_A * D_L T := by
    dsimp only [A_A, p1_vec, p2_vec, a1_vec, a2_vec]
    rw [hDx0, hDx1, hDx2, hDx3, hDx4, Fin.sum_univ_six, Fin.sum_univ_six]
    dsimp only [sqDistPair, Matrix.cons_val, vec4]
    ring
  have hKshape_fac : (∑ e : Fin 6,
      ((vec4 (D_L (x 0)) (D_L (x 1)) (D_L (x 3)) 0 (sqDistPair e).2 -
          vec4 (D_L (x 0)) (D_L (x 1)) (D_L (x 3)) 0 (sqDistPair e).1) ^ 2 +
        (vec4 0 (D_L (x 2)) (D_L (x 4)) 0 (sqDistPair e).2 -
          vec4 0 (D_L (x 2)) (D_L (x 4)) 0 (sqDistPair e).1) ^ 2)) =
      K_A * (D_L T) ^ 2 := by
    dsimp only [K_A, a1_vec, a2_vec]
    rw [hDx0, hDx1, hDx2, hDx3, hDx4, Fin.sum_univ_six, Fin.sum_univ_six]
    dsimp only [sqDistPair, Matrix.cons_val, vec4]
    ring
  change _ = _ at hAng_id hKin_id
  rw [hIsum_4, hAsum_eq, hAshape_fac] at hAng_id
  rw [hIsum_4, hKsum_eq, hAsum_eq, hKshape_fac, hAshape_fac] at hKin_id
  have hHA_DT2 : H_A * (D_L T) ^ 2 = algebraMap ℂ L ((16 * (U0 - L0 ^ 2) : ℝ) : ℂ) := by
    dsimp only [H_A]
    have hcast : (4 : L) * algebraMap ℂ L ((4 * U0 : ℝ) : ℂ) -
        (algebraMap ℂ L ((4 * L0 : ℝ) : ℂ)) ^ 2 =
        algebraMap ℂ L ((16 * (U0 - L0 ^ 2) : ℝ) : ℂ) := by
      have h4 : (4 : L) = algebraMap ℂ L 4 := (map_ofNat (algebraMap ℂ L) 4).symm
      rw [h4, ← map_mul, ← map_pow, ← map_sub]
      congr 1; push_cast; ring
    rw [← hcast]
    linear_combination -hKin_id
  have h16UL_ne : algebraMap ℂ L ((16 * (U0 - L0 ^ 2) : ℝ) : ℂ) ≠ 0 := by
    have hr_ne : (16 * (U0 - L0 ^ 2) : ℝ) ≠ 0 := by linarith
    exact (map_ne_zero_iff (algebraMap ℂ L) (algebraMap ℂ L).injective).mpr
      (Complex.ofReal_ne_zero.mpr hr_ne)
  have hHA_ne : H_A ≠ 0 := fun h0 => h16UL_ne (by rw [← hHA_DT2, h0, zero_mul])
  have hC_in_Ks : ∀ c : ℂ, algebraMap ℂ L c ∈ K_shape := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L,
        IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L]
    exact K_shape.algebraMap_mem _
  have ha1_mem : ∀ i : Fin 4, a1_vec i ∈ K_shape := by
    intro i; fin_cases i
    · exact hA_mem 0
    · exact hA_mem 1
    · exact hA_mem 3
    · exact K_shape.zero_mem
  have ha2_mem : ∀ i : Fin 4, a2_vec i ∈ K_shape := by
    intro i; fin_cases i
    · exact K_shape.zero_mem
    · exact hA_mem 2
    · exact hA_mem 4
    · exact K_shape.zero_mem
  have hp1_mem : ∀ i : Fin 4, p1_vec i ∈ K_shape := by
    intro i; fin_cases i
    · exact hx_pos_mem 0
    · exact hx_pos_mem 1
    · exact hx_pos_mem 3
    · exact K_shape.zero_mem
  have hp2_mem : ∀ i : Fin 4, p2_vec i ∈ K_shape := by
    intro i; fin_cases i
    · exact K_shape.zero_mem
    · exact hx_pos_mem 2
    · exact hx_pos_mem 4
    · exact K_shape.zero_mem
  have hKA_mem : K_A ∈ K_shape :=
    K_shape.sum_mem fun e _ =>
      K_shape.add_mem
        (K_shape.toSubalgebra.pow_mem (K_shape.sub_mem (ha1_mem _) (ha1_mem _)) 2)
        (K_shape.toSubalgebra.pow_mem (K_shape.sub_mem (ha2_mem _) (ha2_mem _)) 2)
  have hAA_mem : A_A ∈ K_shape :=
    K_shape.sum_mem fun e _ =>
      K_shape.sub_mem
        (K_shape.mul_mem (K_shape.sub_mem (hp1_mem _) (hp1_mem _))
          (K_shape.sub_mem (ha2_mem _) (ha2_mem _)))
        (K_shape.mul_mem (K_shape.sub_mem (hp2_mem _) (hp2_mem _))
          (K_shape.sub_mem (ha1_mem _) (ha1_mem _)))
  have hHA_mem : H_A ∈ K_shape :=
    K_shape.sub_mem (K_shape.mul_mem (K_shape.natCast_mem 4) hKA_mem)
      (K_shape.toSubalgebra.pow_mem hAA_mem 2)
  have hDT_sq : (D_L T) ^ 2 = algebraMap ℂ L ((16 * (U0 - L0 ^ 2) : ℝ) : ℂ) / H_A :=
    (eq_div_iff hHA_ne).mpr (by rw [mul_comm]; exact hHA_DT2)
  have hDT_int : IsIntegral K0 (D_L T) :=
    hquad_int (hint_of_mem K_shape (K_shape.div_mem (hC_in_Ks _) hHA_mem)) hDT_sq
  let K_full : IntermediateField K0 L :=
    IntermediateField.adjoin K0 ((S_shape : Set L) ∪ {D_L T})
  haveI : FiniteDimensional K0 K_full :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      rcases hy with hyS | hyDT
      · exact hint_of_mem K_shape (IntermediateField.subset_adjoin K0 (S_shape : Set L) hyS)
      · rw [Set.mem_singleton_iff] at hyDT; rwa [hyDT]
  have hKs_le_Kf : K_shape ≤ K_full :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.Subset.trans Set.subset_union_left (IntermediateField.subset_adjoin K0 _))
  have hDT_in_Kf : D_L T ∈ K_full :=
    IntermediateField.subset_adjoin K0 _ (Set.mem_union_right _ (Set.mem_singleton _))
  have hω_eq : ω_L = (algebraMap ℂ L ((4 * L0 : ℝ) : ℂ) - A_A * D_L T) / 4 := by
    apply mul_right_cancel₀ (by norm_num : (4 : L) ≠ 0)
    rw [div_mul_cancel₀ _ (by norm_num : (4 : L) ≠ 0)]
    linear_combination -hAng_id
  have hω_in_Kf : ω_L ∈ K_full := by
    rw [hω_eq]
    exact K_full.div_mem
      (K_full.sub_mem (hKs_le_Kf (hC_in_Ks _)) (K_full.mul_mem (hKs_le_Kf hAA_mem) hDT_in_Kf))
      (K_full.natCast_mem 4)
  have hr_in_Ks : ∀ e : Fin 6, r e ∈ K_shape := fun e =>
    IntermediateField.subset_adjoin K0 (S_shape : Set L) (by simp [S_shape, S_base])
  have hx_all_in_Kf : ∀ k : Fin 17, x k ∈ K_full := by
    intro k
    fin_cases k
    · exact hKs_le_Kf (hx_pos_mem 0)
    · exact hKs_le_Kf (hx_pos_mem 1)
    · exact hKs_le_Kf (hx_pos_mem 2)
    · exact hKs_le_Kf (hx_pos_mem 3)
    · exact hKs_le_Kf (hx_pos_mem 4)
    · change x 5 ∈ K_full
      rw [hx5_eq, hDx0]; exact K_full.mul_mem (hKs_le_Kf (hA_mem 0)) hDT_in_Kf
    · change x 6 ∈ K_full
      rw [hx6_eq]; exact K_full.mul_mem (hKs_le_Kf (hx_pos_mem 0)) hω_in_Kf
    · change x 7 ∈ K_full
      rw [hx7_eq, hDx1]
      exact K_full.sub_mem (K_full.mul_mem (hKs_le_Kf (hA_mem 1)) hDT_in_Kf)
        (K_full.mul_mem hω_in_Kf (hKs_le_Kf (hx_pos_mem 2)))
    · change x 8 ∈ K_full
      rw [hx8_eq, hDx2]
      exact K_full.add_mem (K_full.mul_mem (hKs_le_Kf (hA_mem 2)) hDT_in_Kf)
        (K_full.mul_mem hω_in_Kf (hKs_le_Kf (hx_pos_mem 1)))
    · change x 9 ∈ K_full
      rw [hx9_eq, hDx3]
      exact K_full.sub_mem (K_full.mul_mem (hKs_le_Kf (hA_mem 3)) hDT_in_Kf)
        (K_full.mul_mem hω_in_Kf (hKs_le_Kf (hx_pos_mem 4)))
    · change x 10 ∈ K_full
      rw [hx10_eq, hDx4]
      exact K_full.add_mem (K_full.mul_mem (hKs_le_Kf (hA_mem 4)) hDT_in_Kf)
        (K_full.mul_mem hω_in_Kf (hKs_le_Kf (hx_pos_mem 3)))
    · exact hKs_le_Kf (hr_in_Ks 0)
    · exact hKs_le_Kf (hr_in_Ks 1)
    · exact hKs_le_Kf (hr_in_Ks 2)
    · exact hKs_le_Kf (hr_in_Ks 3)
    · exact hKs_le_Kf (hr_in_Ks 4)
    · exact hKs_le_Kf (hr_in_Ks 5)
  have hA17_in_Kf : ∀ a17 : A17, ι17 a17 ∈ K_full := by
    intro a17
    rcases Ideal.Quotient.mk_surjective a17 with ⟨F, rfl⟩
    change evL F ∈ K_full
    rw [← hevL_eq]
    induction F using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact hKs_le_Kf (hC_in_Ks c)
    | add p q ihp ihq => rw [map_add]; exact K_full.add_mem ihp ihq
    | mul_X p k ihp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact K_full.mul_mem ihp (hx_all_in_Kf k)
  have hKf_top : K_full = ⊤ := by
    refine eq_top_iff.mpr fun f _ => ?_
    obtain ⟨⟨a_num, a_den⟩, hf_eq⟩ := IsLocalization.surj (nonZeroDivisors A17) f
    dsimp only at hf_eq
    change f * ι17 a_den.1 = ι17 a_num at hf_eq
    have hden_ne : ι17 a_den.1 ≠ 0 :=
      (map_ne_zero_iff ι17 hι17_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp a_den.2)
    have hf_div : f = ι17 a_num / ι17 a_den.1 := (eq_div_iff hden_ne).mpr hf_eq
    rw [hf_div]
    exact K_full.div_mem (hA17_in_Kf a_num) (hA17_in_Kf a_den.1)
  haveI : FiniteDimensional K0 L := by
    haveI : FiniteDimensional K0 ↥(⊤ : IntermediateField K0 L) := hKf_top ▸ inferInstance
    exact LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := K0) (E := L)).toLinearEquiv
  -- 5. Instantiate `O_+` DVR places on `L` and `O_-` DVR places via `T ↦ T⁻¹` on `L`:
  obtain ⟨MaxPos, ψPos, ϖPos, hψPos_inj, hψPos_ϖ, hψPos_chain, hPos_holo⟩ :=
    dedekind_dvr_places_of_finite_ext D_L
  obtain ⟨sL, hsL⟩ := Module.Finite.fg_top (R := K0) (M := L)
  have hNeg_data :
      ∃ (MaxNeg : Type)
        (ψNeg : MaxNeg → (L →ₐ[ℂ] FractionRing (PowerSeries ℂ)))
        (ϖNeg : MaxNeg → L),
        (∀ v : MaxNeg, Function.Injective (ψNeg v)) ∧
        (∀ v : MaxNeg, ψNeg v (ϖNeg v) =
          algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) PowerSeries.X) ∧
        (∀ (v : MaxNeg) (f : L),
          ψNeg v (D_L f) = ψNeg v (D_L (ϖNeg v)) * derivFracPS (ψNeg v f)) ∧
        (∀ f : L,
          (∀ v : MaxNeg, ∃ g : PowerSeries ℂ,
            ψNeg v f = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) g) →
          ∃ Q : Polynomial (Polynomial ℂ),
            Q.Monic ∧ Polynomial.eval₂ (Polynomial.aeval (T⁻¹ : L)).toRingHom f Q = 0) := by
    let ιK0_inv : FractionRing (Polynomial ℂ) →+* L := ιK0_L.comp invHomK0'
    let ιPC_inv : Polynomial ℂ →+* L := (Polynomial.aeval (T⁻¹ : L)).toRingHom
    have hιK0_PC_inv : ∀ p : Polynomial ℂ,
        ιK0_inv (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) p) = ιPC_inv p := by
      intro p
      change ιK0_L (invHomK0' (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) p)) =
        ιPC_inv p
      rw [invHomK0'_apply_algebraMap]
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [map_add, map_add, map_add, ih1, ih2]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        change ιK0_L (Polynomial.aeval ((algebraMap (Polynomial ℂ) K0 Polynomial.X)⁻¹)
            (Polynomial.C c * Polynomial.X ^ n)) =
          Polynomial.aeval (T⁻¹ : L) (Polynomial.C c * Polynomial.X ^ n)
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            map_mul, map_pow, map_inv₀,
            map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have hc : ιK0_L (algebraMap ℂ K0 c) = algebraMap ℂ L c := by
          change algebraMap K0 L (algebraMap ℂ K0 c) = algebraMap ℂ L c
          rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) K0,
              ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L,
              ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L]
        have hX : ιK0_L (algebraMap (Polynomial ℂ) K0 Polynomial.X) = T :=
          IsLocalization.lift_eq hgL_units Polynomial.X
        rw [hc, hX]
    have hspan_pos : ∀ y : L, ∃ l : sL →₀ FractionRing (Polynomial ℂ),
        l.sum (fun a r => ιK0_L r * a.1) = y := fun y => by
      have hy_top : y ∈ (⊤ : Submodule K0 L) := Submodule.mem_top
      rw [← hsL, Finsupp.mem_span_iff_linearCombination] at hy_top
      rcases hy_top with ⟨l, hl⟩
      refine ⟨l, ?_⟩
      rw [Finsupp.linearCombination_apply] at hl
      exact hl
    letI : Algebra (Polynomial ℂ) L := ιPC_inv.toAlgebra
    letI : Algebra (FractionRing (Polynomial ℂ)) L := ιK0_inv.toAlgebra
    haveI : IsScalarTower ℂ (Polynomial ℂ) L :=
      IsScalarTower.of_algebraMap_eq fun c => (Polynomial.aeval_C (T⁻¹ : L) c).symm
    haveI : IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) L :=
      IsScalarTower.of_algebraMap_eq fun p => (hιK0_PC_inv p).symm
    haveI : FiniteDimensional (FractionRing (Polynomial ℂ)) L := by
      refine Module.Finite.of_fg_top ⟨sL, eq_top_iff.mpr fun y _ => ?_⟩
      obtain ⟨l, hl⟩ := hspan_pos y
      rw [Finsupp.mem_span_iff_linearCombination]
      refine ⟨l.mapRange invHomK0' (map_zero invHomK0'), ?_⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro; simp)]
      rw [← hl, Finsupp.sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ιK0_inv (invHomK0' (l a)) * a.1 = ιK0_L (l a) * a.1
      have hinv_la : invHomK0' (invHomK0' (l a)) = l a := by
        have hcomp := DFunLike.congr_fun invHomK0'_involutive (l a)
        simpa only [RingHom.comp_apply, RingHom.id_apply] using hcomp
      dsimp only [ιK0_inv, RingHom.comp_apply]
      rw [hinv_la]
    obtain ⟨MaxNeg, ψNeg, ϖNeg, h1, h2, h3, h4⟩ :=
      dedekind_dvr_places_of_finite_ext D_L
    refine ⟨MaxNeg, ψNeg, ϖNeg, h1, h2, h3, fun f hf => ?_⟩
    obtain ⟨a, ha⟩ := h4 f hf
    have ha' : (a.1 : L) = f := ha
    rw [← ha']
    exact a.2
  obtain ⟨MaxNeg, ψNeg, ϖNeg, hψNeg_inj, hψNeg_ϖ, hψNeg_chain, hNeg_holo⟩ := hNeg_data
  -- 6. Assemble `Place := MaxPos ⊕ MaxNeg` and verify all fields of `DimOneCurveModel`:
  let Place := Sum MaxPos MaxNeg
  let ψ : Place → (L →ₐ[ℂ] FractionRing (PowerSeries ℂ))
    | Sum.inl v => ψPos v
    | Sum.inr v => ψNeg v
  let ϖ : Place → L
    | Sum.inl v => ϖPos v
    | Sum.inr v => ϖNeg v
  have hZ_not_all_const : ¬(∀ e : Fin 6, ∃ c : ℂ, Z e = algebraMap ℂ L c) := by
    intro hall
    choose c_fn hc_fn using hall
    have hC_AZ_surj : Function.Surjective (algebraMap ℂ AZ) := by
      intro q
      rcases Ideal.Quotient.mk_surjective q with ⟨P, rfl⟩
      refine ⟨MvPolynomial.aeval c_fn P, ?_⟩
      apply hιZ17_inj; apply hι17_inj
      rw [ιZ17.commutes, ← IsScalarTower.algebraMap_apply ℂ A17 L]
      have h1 : ∀ Q : MvPolynomial (Fin 6) ℂ,
          ι17 (ιZ17 (Ideal.Quotient.mk IZ Q)) = MvPolynomial.aeval Z Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C]
          change ι17 (ιZ17 (algebraMap ℂ AZ c)) = algebraMap ℂ L c
          rw [ιZ17.commutes, ← IsScalarTower.algebraMap_apply ℂ A17 L]
        | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
        | mul_X p1 e ihp =>
          rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.aeval_X, hZ_AZ_eq e]
      have h2 : ∀ Q : MvPolynomial (Fin 6) ℂ,
          MvPolynomial.aeval Z Q = algebraMap ℂ L (MvPolynomial.aeval c_fn Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          rfl
        | add p1 p2 ih1 ih2 =>
          rw [map_add, map_add, map_add, ih1, ih2]
        | mul_X p1 e ihp =>
          rw [map_mul, map_mul, map_mul, ihp, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hc_fn e]
      rw [h1 P, h2 P]
    let eCAZ : ℂ ≃+* AZ :=
      RingEquiv.ofBijective (algebraMap ℂ AZ) ⟨(algebraMap ℂ AZ).injective, hC_AZ_surj⟩
    have hdim0 : sqDistZariskiDim a_s b_s z = 0 := by
      rw [sqDistZariskiDim, ← ringKrullDim_eq_of_ringEquiv eCAZ, ringKrullDim_eq_zero_of_field]
    rw [hdim_s] at hdim0
    exact absurd hdim0 (by decide)
  have haeval_zero_iff : ∀ F : MvPolynomial (Fin 17) ℂ,
      MvPolynomial.aeval x F = 0 ↔
        ∀ t ∈ Ioo a_s b_s, MvPolynomial.aeval (jetCurveCC z w t) F = 0 := fun F =>
    ⟨fun h0 t ht => by
      rw [hevL_eq] at h0
      have hmk0 : Ideal.Quotient.mk P17 F = 0 :=
        hι17_inj (h0.trans (map_zero ι17).symm)
      have hmem : F ∈ P17 := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      dsimp only [P17] at hmem
      unfold jetVanishingIdeal17 at hmem
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hmem
      exact hmem (jetCurveCC z w t) ⟨t, ht, rfl⟩,
     hmem_P17_zero F⟩
  refine ⟨{
    L := L
    D := D_L
    U0 := U0
    L0 := L0
    hU0_sq := hU0_sq
    hUL_pos := hUL_pos
    x := x
    Z := Z
    r := r
    hZ_def := fun _ => rfl
    hr_def := fun _ => rfl
    hZr_inv := hZr_inv
    hZ_sum := hZ_sum
    hZ_gram := hZ_gram
    hr_sum := hr_sum
    hx0_r13 := hx0_r13
    hInertia0 := hInertia0
    hKin := hKin
    hAng := hAng
    hODE := hODE
    hZ_not_all_const := hZ_not_all_const
    a_s := a_s
    b_s := b_s
    hab_s := hab_s
    z_s := z
    w_s := w
    hSol_s := hSol_s
    hcent_s := hcent
    hI_s := hI_s
    hU_s := hU_const
    hL_s := hL_const
    haeval_zero_iff := haeval_zero_iff
    Place := Place
    ψ := ψ
    ϖ := ϖ
    hψ_inj := fun v => by cases v with | inl v => exact hψPos_inj v | inr v => exact hψNeg_inj v
    hψ_ϖ := fun v => by cases v with | inl v => exact hψPos_ϖ v | inr v => exact hψNeg_ϖ v
    hψ_chain := fun v f => by
      cases v with
      | inl v => exact hψPos_chain v f
      | inr v => exact hψNeg_chain v f
    eq_const_of_holomorphic_everywhere := fun f hf => by
      obtain ⟨a_pos, ha_pos⟩ := hPos_holo f (fun v => hf (Sum.inl v))
      have hint_pos : IsIntegral (Polynomial ℂ) f := by
        rw [← ha_pos]; exact a_pos.2
      have hint_neg := hNeg_holo f (fun v => hf (Sum.inr v))
      exact eq_const_of_integral_over_poly_and_inv hint_pos hint_neg
  }⟩

end MainConstruction

end Saari.EqualMass
