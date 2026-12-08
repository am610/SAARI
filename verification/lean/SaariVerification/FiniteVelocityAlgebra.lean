import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import SaariVerification.MacaulaySpan

/-!
If a fixed power of every variable reduces to lower total degree, the
quotient algebra is spanned by finitely many monomials. Applying this
to a homogeneous ideal and a nonzero level of one of its forms gives
integrality on that level.
-/
namespace SaariVerification

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]
  {A : Type*} [CommRing A] [Algebra K A]

/-- Lower-degree power reductions make each coordinate integral. -/
theorem isIntegral_of_coordinate_power_reductions (x : σ → A)
    (D : ℕ) (p : σ → MvPolynomial σ K)
    (hdeg : ∀ i, (p i).totalDegree < D) (hred : ∀ i, x i ^ D = aeval x (p i)) (i : σ) :
    IsIntegral K (x i) := by
  classical
  let g (j : σ) : MvPolynomial σ K := X j ^ D - p j
  let I := Ideal.span (Set.range g)
  let B := MvPolynomial σ K ⧸ I
  let q : MvPolynomial σ K →ₐ[K] B := Ideal.Quotient.mkₐ K I
  have hpow (j : σ) : q (X j ^ D) = q (p j) := by
    have hz : q (g j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self j))
    simpa only [g, map_sub, sub_eq_zero] using hz
  let M := (∑ j : σ, D) + 1
  let S := (fun d : σ →₀ ℕ => q (monomial d 1)) '' {d | d.degree ≤ M}
  let V := Submodule.span K S
  have hsmall (d : σ →₀ ℕ) (hd : d.degree ≤ M) : q (monomial d 1) ∈ V :=
    Submodule.subset_span ⟨d, hd, rfl⟩
  have hPol (f : MvPolynomial σ K) (hf : ∀ d ∈ f.support, q (monomial d 1) ∈ V) :
      q f ∈ V := by
    rw [f.as_sum, map_sum]
    apply Submodule.sum_mem
    intro d hd
    rw [← mul_one (coeff d f), ← C_mul_monomial, map_mul, ← MvPolynomial.algebraMap_eq, q.commutes]
    simpa only [Algebra.smul_def] using V.smul_mem (coeff d f) (hf d hd)
  have hAll (n : ℕ) : ∀ d : σ →₀ ℕ, d.degree = n → q (monomial d 1) ∈ V := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hn
      by_cases h : n ≤ M
      · exact hsmall d (hn.trans_le h)
      · have hD : ∃ j, D ≤ d j := by
          by_cases hs : ∃ j, D ≤ d j
          · exact hs
          · exfalso
            have hnone (j : σ) : d j < D := lt_of_not_ge (fun hj => hs ⟨j, hj⟩)
            have he : d.degree ≤ ∑ j : σ, D := by
              unfold Finsupp.degree
              refine (Finset.sum_le_sum (fun j _ => (hnone j).le)).trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
            have : n ≤ M := by dsimp only [M]; omega
            exact h this
        obtain ⟨j, hj⟩ := hD
        let m := Finsupp.single j D
        let a := d - m
        have hm : m ≤ d := Finsupp.single_le_iff.mpr hj
        have ha : a + m = d := tsub_add_cancel_of_le hm
        have hsplit : a.degree + D = n := by
          simpa only [Finsupp.degree_add, Finsupp.degree_single, m, hn] using congrArg Finsupp.degree ha
        have hmono : monomial d (1 : K) = monomial a 1 * X j ^ D := by
          rw [X_pow_eq_monomial, monomial_mul, one_mul]
          exact congrArg (fun b => monomial b (1 : K)) ha.symm
        rw [hmono, map_mul, hpow j, ← map_mul]
        apply hPol
        intro b hb
        have he : b.degree ≤ (monomial a (1 : K) * p j).totalDegree := le_totalDegree hb
        have hf : (monomial a (1 : K) * p j).totalDegree < n := by
          have hle := totalDegree_mul (monomial a (1 : K)) (p j)
          rw [totalDegree_monomial _ one_ne_zero] at hle
          change (monomial a (1 : K) * p j).totalDegree ≤ a.degree + (p j).totalDegree at hle
          exact hle.trans_lt (hsplit ▸ Nat.add_lt_add_left (hdeg j) a.degree)
        exact ih b.degree (he.trans_lt hf) b rfl
  have hV : V = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I b
    exact hPol f (fun d _ => hAll d.degree d rfl)
  have hfg : V.FG := Submodule.fg_span ((Finsupp.finite_of_degree_le (σ := σ) M).image _)
  letI : Module.Finite K B := ⟨hV ▸ hfg⟩
  let e : B →ₐ[K] A := Ideal.Quotient.liftₐ I (aeval x) (by
    intro f hf
    have hle : I ≤ RingHom.ker (aeval x).toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      simp [g, RingHom.mem_ker, hred j])
    exact hle hf)
  have he : e (q (X i)) = x i := by
    change aeval x (X i) = x i
    rw [aeval_X]
  simpa only [he] using (IsIntegral.of_finite K (q (X i))).map e

/-- At a fixed level of one homogeneous generator, velocity coordinates
    are integral if all monomials of one degree lie in the homogeneous
    ideal. The other generators vanish at the velocity. -/
theorem isIntegral_of_homogeneous_span_and_slice {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : κ → MvPolynomial σ K) (degree : κ → ℕ)
    (hf : ∀ j, (f j).IsHomogeneous (degree j))
    {D : ℕ} (hD : 0 < D)
    (hspan : ∀ d : σ →₀ ℕ, d.degree = D →
      monomial d (1 : K) ∈ Ideal.span (Set.range f))
    (z : κ) (hz : 0 < degree z) (level : K) (x : σ → A)
    (hx : ∀ j, aeval x (f j) = if j = z then algebraMap K A level else 0) (i : σ) :
    IsIntegral K (x i) := by
  have hcomb (j : σ) :
      ∃ a : κ → MvPolynomial σ K, X j ^ D = ∑ l, a l * f l ∧
        ∀ l, (a l).IsHomogeneous (D - degree l) := by
    have hd : (Finsupp.single j D).degree = D := Finsupp.degree_single _ _
    have he := hspan (Finsupp.single j D) hd
    rw [← X_pow_eq_monomial] at he
    have hh : (X j ^ D : MvPolynomial σ K).IsHomogeneous D := by
      rw [X_pow_eq_monomial]
      exact isHomogeneous_monomial 1 hd
    obtain ⟨g, hg, hdeg, _⟩ := exists_homogeneous_combination f degree hf hh he
    exact ⟨g, hg, hdeg⟩
  choose a ha using hcomb
  let p (j : σ) := C level * a j z
  apply isIntegral_of_coordinate_power_reductions x D p ?_ ?_ i
  · intro j
    have he := totalDegree_mul (C level) (a j z)
    simp only [totalDegree_C, zero_add] at he
    exact (he.trans ((ha j).2 z).totalDegree_le).trans_lt (by omega)
  · intro j
    have he := congrArg (aeval x) (ha j).1
    simp only [map_pow, aeval_X, map_sum, map_mul, hx] at he
    rw [Finset.sum_eq_single z] at he
    · simpa [p, mul_comm] using he
    · intro l _ hne
      simp [hne]
    · simp

end
end SaariVerification
