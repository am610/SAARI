import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Order.Interval.Set.Infinite
import SaariVerification.AffineJetBoundFlow
import SaariVerification.AffineLinePotential
import SaariVerification.PolynomialFlowUniqueness

/-!
The reciprocal lengths along an affine line solve a polynomial system
with the line parameter adjoined. Vanishing Lie jets of the potential
give a constant affine-line potential on a local branch.
-/
namespace SaariVerification

open Set Filter
open scoped Polynomial BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The coordinate `none` is the line parameter and `some i` is the
    reciprocal square root of the polynomial `p i`. -/
def affineLineVectorField (p : ι → ℂ[X]) : Option ι → PhasePolynomial (Option ι)
  | none => 1
  | some i => MvPolynomial.C (-(1 / 2) : ℂ) *
      Polynomial.aeval (MvPolynomial.X none) (p i).derivative *
      (MvPolynomial.X (some i)) ^ 3

/-- The difference between the affine-line potential and its specified value. -/
def affineLineObservable (U : ℂ) : PhasePolynomial (Option ι) :=
  (∑ i : ι, MvPolynomial.X (some i)) - MvPolynomial.C U

/-- Initial line state with parameter zero and a prescribed choice of
    reciprocal square roots. -/
def affineLineInitial (w : ι → ℂ) : Option ι → ℂ := fun i => i.elim 0 w

private theorem contDiff_aeval_phase (p : PhasePolynomial (Option ι)) :
    ContDiff ℝ 1 (fun x : Option ι → ℂ => MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using (contDiff_const :
      ContDiff ℝ 1 (fun _ : Option ι → ℂ => c))
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (contDiff_apply ℝ ℂ i)

private theorem exists_affineLineFlow (p : ι → ℂ[X]) (w : ι → ℂ) :
    ∃ x : ℝ → Option ι → ℂ, x 0 = affineLineInitial w ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Ioo (-ε) ε, ∀ i, HasDerivAt (fun τ => x τ i)
        (MvPolynomial.aeval (x t) (affineLineVectorField p i)) t := by
  have hV : ContDiff ℝ 1 (fun s : Option ι → ℂ =>
      fun i => MvPolynomial.aeval s (affineLineVectorField p i)) :=
    contDiff_pi.mpr (fun i => contDiff_aeval_phase _)
  obtain ⟨x, hx, ε, hε, hd⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiff 0
    (x₀ := affineLineInitial w) hV
  refine ⟨x, hx, ε, hε, fun t ht => ?_⟩
  exact hasDerivAt_pi.mp (hd t (by simpa only [zero_sub, zero_add] using ht))

omit [Fintype ι] in
private theorem affineLine_parameter {p : ι → ℂ[X]} {w : ι → ℂ}
    {x : ℝ → Option ι → ℂ} (hx₀ : x 0 = affineLineInitial w)
    {s : Set ℝ} (ho : IsOpen s) (hc : IsPreconnected s) (h₀ : (0 : ℝ) ∈ s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i)
      (MvPolynomial.aeval (x t) (affineLineVectorField p i)) t)
    (t : ℝ) (ht : t ∈ s) : x t none = t := by
  have hd (τ : ℝ) (hτ : τ ∈ s) :
      HasDerivAt (fun u => x u none - (u : ℂ)) 0 τ := by
    have he : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 τ := by
      simpa only [id_eq, Complex.ofReal_one] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)
    simpa only [affineLineVectorField, map_one, sub_self] using (hx τ hτ none).sub he
  have he := ho.is_const_of_deriv_eq_zero hc
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) ht h₀
  change x t none - (t : ℂ) = x 0 none - (0 : ℂ) at he
  rwa [hx₀, affineLineInitial, Option.elim, sub_self, sub_eq_zero] at he

omit [Fintype ι] in
private theorem affineLine_reciprocal {p : ι → ℂ[X]} {w : ι → ℂ}
    {x : ℝ → Option ι → ℂ} (hx₀ : x 0 = affineLineInitial w)
    {s : Set ℝ} (ho : IsOpen s) (hc : IsPreconnected s) (h₀ : (0 : ℝ) ∈ s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i)
      (MvPolynomial.aeval (x t) (affineLineVectorField p i)) t)
    (hrec : ∀ i, (w i) ^ 2 * (p i).eval 0 = 1)
    (i : ι) (t : ℝ) (ht : t ∈ s) :
    (x t (some i)) ^ 2 * (p i).eval (t : ℂ) = 1 := by
  let u (τ : ℝ) := x τ (some i)
  let f (τ : ℝ) := (u τ) ^ 2 * (p i).eval (τ : ℂ) - 1
  let a (τ : ℝ) := -(u τ) ^ 2 * (p i).derivative.eval (τ : ℂ)
  have hd (τ : ℝ) (hτ : τ ∈ s) : HasDerivAt f (a τ * f τ) τ := by
    have dw : HasDerivAt u ((-(1 / 2) : ℂ) * (p i).derivative.eval (τ : ℂ) * (u τ) ^ 3) τ := by
      have h := hx τ hτ (some i)
      simp only [affineLineVectorField, map_mul, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h
      rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval (x τ)), MvPolynomial.aeval_X,
        affineLine_parameter hx₀ ho hc h₀ hx τ hτ] at h
      exact h
    have dp : HasDerivAt (fun x : ℝ => (p i).eval (x : ℂ))
        ((p i).derivative.eval (τ : ℂ)) τ :=
      ((p i).hasDerivAt (τ : ℂ)).comp_ofReal
    have du : HasDerivAt (fun x => (u x) ^ 2)
        (2 * u τ * ((-(1 / 2) : ℂ) * (p i).derivative.eval (τ : ℂ) * (u τ) ^ 3)) τ := by
      have hm : HasDerivAt (fun x => u x * u x)
          (2 * u τ * ((-(1 / 2) : ℂ) * (p i).derivative.eval (τ : ℂ) * (u τ) ^ 3)) τ :=
        (dw.mul dw).congr_deriv (by ring)
      simpa only [pow_two] using hm
    refine ((du.mul dp).sub_const 1).congr_deriv ?_
    dsimp only [f, a]
    ring
  have hcont : ContinuousOn (fun τ => ‖a τ‖) s := by
    apply ContinuousOn.norm
    have hu : ContinuousOn u s := fun τ hτ => (hx τ hτ (some i)).continuousAt.continuousWithinAt
    have hp : Continuous (fun t : ℝ => (p i).derivative.eval (t : ℂ)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (((p i).derivative.hasDerivAt (t : ℂ)).comp_ofReal (z := t)).continuousAt)
    exact (hu.pow 2).neg.mul hp.continuousOn
  have hinit : f 0 = 0 := by
    simp [f, u, hx₀, affineLineInitial, hrec i]
  have he := eq_zero_of_norm_deriv_le hc hd hcont (fun τ _ => by rw [norm_mul]) h₀ ht hinit
  exact sub_eq_zero.mp he

private def affineLineJetAt (p : ι → ℂ[X]) (w : ι → ℂ) (U : ℂ) (n : ℕ) : ℂ :=
  MvPolynomial.aeval (affineLineInitial w)
    (lieJet (affineLineVectorField p) (affineLineObservable (ι := ι) U) n)

private theorem affineLine_radicands_constant_of_lieJets {κ : Type*} [Fintype κ]
    (p : ι → ℂ[X]) (w : ι → ℂ)
    (U : ℂ) (hU : U ≠ 0) (hpos : ∀ i, 0 < (w i).re)
    (hrec : ∀ i, (w i) ^ 2 * (p i).eval 0 = 1)
    (select : κ → ι)
    (hjets : (∀ n, affineLineJetAt p w U n = 0) ∨
      (Fintype.card κ ≤ 6 ∧ (∀ i, ∃ j, p i = p (select j) ∧ w i = w (select j)) ∧
        (∀ j, (p (select j)).natDegree ≤ 2) ∧ (∀ n < 58, affineLineJetAt p w U n = 0)))
    (i : ι) : (p i).natDegree = 0 := by
  obtain ⟨x, hx₀, ε, hε, hx⟩ := exists_affineLineFlow p w
  let s := Ioo (-ε) ε
  have ho : IsOpen s := isOpen_Ioo
  have hc : IsPreconnected s := (convex_Ioo _ _).isPreconnected
  have h₀ : (0 : ℝ) ∈ s := ⟨neg_lt_zero.mpr hε, hε⟩
  let J := polynomialFlowIdeal x s
  letI : J.IsPrime := polynomialFlowIdeal_isPrime (affineLineVectorField p) x ho hc ⟨0, h₀⟩ hx
  let A := PhasePolynomial (Option ι) ⧸ J
  let q : PhasePolynomial (Option ι) →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ J
  let T := q (MvPolynomial.X none)
  let W (j : ι) := q (MvPolynomial.X (some j))
  let ev (t : ℝ) (ht : t ∈ s) : A →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ J (MvPolynomial.aeval (x t)) (fun _ hp => mem_polynomialFlowIdeal.mp hp t ht)
  have hev_q (t : ℝ) (ht : t ∈ s) (f : PhasePolynomial (Option ι)) :
      ev t ht (q f) = MvPolynomial.aeval (x t) f := rfl
  have hparam (t : ℝ) (ht : t ∈ s) : x t none = (t : ℂ) :=
    affineLine_parameter hx₀ ho hc h₀ hx t ht
  have hL (t : ℝ) (ht : t ∈ s) (r : ℂ[X]) :
      ev t ht (Polynomial.aeval T r) = r.eval (t : ℂ) := by
    rw [← Polynomial.aeval_algHom_apply (ev t ht)]
    change Polynomial.aeval (ev t ht (q (MvPolynomial.X none))) r = _
    rw [hev_q t ht, MvPolynomial.aeval_X, hparam t ht]
    rfl
  have hTinj : Function.Injective (Polynomial.aeval T : ℂ[X] →ₐ[ℂ] A) := by
    intro a b h
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : s.Infinite := Set.Ioo_infinite (lt_trans (neg_lt_zero.mpr hε) hε)
    apply ((infinite_image_iff Complex.ofReal_injective.injOn).mpr hi).mono
    rintro z ⟨t, ht, rfl⟩
    have he := congrArg (ev t ht) h
    simpa only [hL t ht] using he
  have hGen : Algebra.adjoin ℂ (insert T (Set.range W)) = ⊤ := by
    apply top_unique
    intro a ha
    clear ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ J a
    change q f ∈ Algebra.adjoin ℂ (insert T (Set.range W))
    let B := Algebra.adjoin ℂ (insert T (Set.range W))
    have hX (j : Option ι) : q (MvPolynomial.X j) ∈ B := by
      cases j with
      | none => exact Algebra.subset_adjoin (Set.mem_insert T _)
      | some j => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))
    induction f using MvPolynomial.induction_on with
    | C c => exact B.algebraMap_mem c
    | add a b ha hb => rw [map_add]; exact B.add_mem ha hb
    | mul_X a j ha => rw [map_mul]; exact B.mul_mem ha (hX j)
  have hRec (j : ι) : (W j) ^ 2 * Polynomial.aeval T (p j) = 1 := by
    let g : PhasePolynomial (Option ι) := (MvPolynomial.X (some j)) ^ 2 *
      Polynomial.aeval (MvPolynomial.X (none : Option ι)) (p j) - 1
    have hg (t : ℝ) (ht : t ∈ s) : MvPolynomial.aeval (x t) g = 0 := by
      simp only [g, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, sub_eq_zero]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, hparam t ht]
      exact affineLine_reciprocal hx₀ ho hc h₀ hx hrec j t ht
    have hq : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_polynomialFlowIdeal.mpr hg)
    simpa only [g, map_sub, map_mul, map_pow, map_one, ← Polynomial.aeval_algHom_apply q,
      sub_eq_zero] using hq
  have hsum : ∑ j, W j = algebraMap ℂ A U := by
    let g := affineLineObservable (ι := ι) U
    have hq : q g = 0 := by
      rcases hjets with hAll | ⟨hCard, hCover, hDegree, hBounded⟩
      · have hz (t : ℝ) (ht : t ∈ s) : MvPolynomial.aeval (x t) g = 0 :=
          polynomial_zero_of_zero_lieJets (affineLineVectorField p) x hc hx g h₀ ht
            (fun n => hx₀.symm ▸ hAll n)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_polynomialFlowIdeal.mpr hz)
      · let V := affineLineVectorField p
        let d := polynomialFlowDerivation V x ho hx
        have hDerivative (f : PhasePolynomial (Option ι)) :
            d (q f) = q (lieDerivative V f) :=
          polynomialFlowDerivation_apply_mk V x ho hx f
        have hJet (n : ℕ) : (d : A → A)^[n] (q g) = q (lieJet V g n) := by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', ih, hDerivative]
            simp only [lieJet, Function.iterate_succ_apply']
        have hDT : d T = 1 := by
          change d (q (MvPolynomial.X none)) = 1
          rw [hDerivative, lieDerivative_X, show V none = 1 from rfl, map_one]
        have hT : ev 0 h₀ T = 0 := by
          change ev 0 h₀ (q (MvPolynomial.X none)) = 0
          rw [hev_q 0 h₀, MvPolynomial.aeval_X, hx₀]
          rfl
        have hW (j : ι) : ev 0 h₀ (W j) = w j := by
          change ev 0 h₀ (q (MvPolynomial.X (some j))) = w j
          rw [hev_q 0 h₀, MvPolynomial.aeval_X, hx₀]
          rfl
        have hSelect (i : ι) : ∃ j, p i = p (select j) ∧ ev 0 h₀ (W i) = ev 0 h₀ (W (select j)) := by
          simpa only [hW] using hCover i
        have hg : q g = (∑ j, W j) - algebraMap ℂ A U := by
          simp only [g, affineLineObservable, map_sub, map_sum, MvPolynomial.aeval_C, AlgHom.commutes]
          rfl
        rw [hg]
        apply affineLine_ring_observable_zero_of_jets d (ev 0 h₀) T W p U
          hDT hT hGen hRec select hCard hSelect hDegree
        intro n hn
        rw [← hg, hJet, hev_q 0 h₀, hx₀]
        exact hBounded n hn
    simpa only [g, affineLineObservable, map_sub, map_sum, MvPolynomial.aeval_C,
      AlgHom.commutes, sub_eq_zero] using hq
  exact radicands_constant_in_line_coordinate_ring T W (ev 0 h₀) hTinj hGen p U hU hRec
    hsum (fun j => by
      simpa only [W, hev_q, MvPolynomial.aeval_X, hx₀, affineLineInitial, Option.elim] using hpos j) i

/-- If every affine-line potential jet vanishes at a positive branch
    state, each squared-distance polynomial on that line is constant. -/
theorem affineLine_radicands_constant_of_zero_lieJets (p : ι → ℂ[X]) (w : ι → ℂ)
    (U : ℂ) (hU : U ≠ 0) (hpos : ∀ i, 0 < (w i).re)
    (hrec : ∀ i, (w i) ^ 2 * (p i).eval 0 = 1)
    (hjets : ∀ n, MvPolynomial.aeval (affineLineInitial w)
      (lieJet (affineLineVectorField p) (affineLineObservable (ι := ι) U) n) = 0)
    (i : ι) : (p i).natDegree = 0 :=
  affineLine_radicands_constant_of_lieJets p w U hU hpos hrec id (Or.inl hjets) i

/-- For up to six distinct quadratic reciprocal branches, derivatives
    through order 57 suffice to force constant squared lengths. -/
theorem affineLine_radicands_constant_of_zero_bounded_lieJets {κ : Type*} [Fintype κ]
    (p : ι → ℂ[X]) (w : ι → ℂ) (U : ℂ) (hU : U ≠ 0) (hpos : ∀ i, 0 < (w i).re)
    (hrec : ∀ i, (w i) ^ 2 * (p i).eval 0 = 1)
    (select : κ → ι) (hCard : Fintype.card κ ≤ 6)
    (hCover : ∀ i, ∃ j, p i = p (select j) ∧ w i = w (select j))
    (hDegree : ∀ j, (p (select j)).natDegree ≤ 2)
    (hjets : ∀ n < 58, MvPolynomial.aeval (affineLineInitial w)
      (lieJet (affineLineVectorField p) (affineLineObservable (ι := ι) U) n) = 0)
    (i : ι) : (p i).natDegree = 0 :=
  affineLine_radicands_constant_of_lieJets p w U hU hpos hrec select
    (Or.inr ⟨hCard, hCover, hDegree, hjets⟩) i

/-- Bilinear squared length of an affine planar displacement. -/
def affineSquaredLength (x y a b : ℂ) : ℂ[X] :=
  (Polynomial.C x + Polynomial.C a * Polynomial.X) ^ 2 +
    (Polynomial.C y + Polynomial.C b * Polynomial.X) ^ 2

theorem affineSquaredLength_natDegree_le (x y a b : ℂ) :
    (affineSquaredLength x y a b).natDegree ≤ 2 := by
  have hLinear (c d : ℂ) : (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
  unfold affineSquaredLength
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le (Polynomial.natDegree_pow_le_of_le 2 (hLinear x a))
    (Polynomial.natDegree_pow_le_of_le 2 (hLinear y b))

/-- A complex velocity difference giving constant squared length from a
    nonzero real displacement must vanish. -/
theorem relative_velocity_eq_zero_of_constant_affine_squared_length
    (x y : ℝ) (a b : ℂ) (hn : x ^ 2 + y ^ 2 ≠ 0)
    (hc : (affineSquaredLength (x : ℂ) (y : ℂ) a b).natDegree = 0) : a = 0 ∧ b = 0 := by
  let X : ℂ[X] := Polynomial.X
  let C := Polynomial.C (R := ℂ)
  let u := (x : ℂ)
  let v := (y : ℂ)
  have hnorm : u ^ 2 + v ^ 2 ≠ 0 := by
    dsimp only [u, v]
    exact_mod_cast hn
  let p := affineSquaredLength u v a b
  have hp : p = C (u ^ 2 + v ^ 2) + C (2 * (u * a + v * b)) * X +
      C (a ^ 2 + b ^ 2) * X ^ 2 := by
    simp only [p, affineSquaredLength, X, C, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff (k : ℕ) (hk : 0 < k) : p.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hc ▸ hk)
  have hlin : u * a + v * b = 0 := by
    have he := hcoeff 1 (by decide)
    rw [hp] at he
    simp only [C, X, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow] at he
    have hmul : 2 * (u * a + v * b) = 0 := by simpa using he
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hsq : a ^ 2 + b ^ 2 = 0 := by
    have he := hcoeff 2 (by decide)
    rw [hp] at he
    simp only [C, X, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow] at he
    simpa using he
  have hcross : u * b - v * a = 0 := by
    apply pow_eq_zero (n := 2)
    linear_combination (u ^ 2 + v ^ 2) * hsq - (u * a + v * b) * hlin
  have ha : (u ^ 2 + v ^ 2) * a = 0 := by linear_combination u * hlin - v * hcross
  have hb : (u ^ 2 + v ^ 2) * b = 0 := by linear_combination v * hlin + u * hcross
  exact ⟨(mul_eq_zero.mp ha).resolve_left hnorm, (mul_eq_zero.mp hb).resolve_left hnorm⟩

end
end SaariVerification
