import Saari.EqualMassDimBound
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Equal-Mass (`no_dim_two`): the forced-tangency quadric obstruction (`0 sorry`)

`saari_equal_mass.tex` Section 4.6, `sec:d2-forced-tangency`. If the three complementary partial potentials
`C_j = 1/p_j + 1/q_j` of a dimension-two orbit were all constant, then the sums `s_j = p_j + q_j` would
lie on the quadric `∑ (s_j - c_j)² = 4 + ∑ c_j²` (`c_j = 1/C_j`). The planar Gram equation makes
`∏ (p_j - q_j)` rational in the `s_j`, so `∏ s_j (s_j - 4 c_j)` would be a square in the function field
of the quadric. It is not.

The algebra is done in `K2 = ℂ[U][V]` with `U = s₁ - c₁`, `V = s₂ - c₂`, and `y = s₀ - c₀`,
`y² = R = K₀ - U² - V²`. The norm from `K2[y]` to `K2` reduces the claim to:
`(c₀² - R)(9c₀² - R)` is not a square in `ℂ[U][V]` when `c₀ ≠ 0`.
-/

namespace Saari.EqualMass
namespace DimTwoQuadric

open Polynomial

/-- `ℂ[U][V]`, with `U = C X` and `V = X`. -/
abbrev K2 : Type := Polynomial (Polynomial ℂ)

/-- Constants of `K2`. -/
noncomputable abbrev cK (z : ℂ) : K2 := C (C z)

/-- The quadric right-hand side `K₀ - U² - V²`. -/
noncomputable def quadR (K0 : ℂ) : K2 := C (C K0 - X ^ 2) - X ^ 2

/-! ## 1. Squares in `ℂ[U][V]` -/

lemma exists_sq_of_frac_sq {p : K2} {x : FractionRing K2}
    (hx : x ^ 2 = algebraMap K2 (FractionRing K2) p) : ∃ h : K2, h ^ 2 = p := by
  have hint : IsIntegral K2 x := by
    refine ⟨X ^ 2 - C p, monic_X_pow_sub_C p two_ne_zero, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C, hx]
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨h, IsFractionRing.injective K2 (FractionRing K2) ?_⟩
  rw [map_pow, hh, hx]

lemma exists_sq_of_mul_sq {p m n : K2} (hn : n ≠ 0) (h : p * n ^ 2 = m ^ 2) :
    ∃ g : K2, g ^ 2 = p := by
  have hn' : algebraMap K2 (FractionRing K2) n ≠ 0 := by
    intro h0
    exact hn (IsFractionRing.injective K2 (FractionRing K2)
      (h0.trans (map_zero (algebraMap K2 (FractionRing K2))).symm))
  refine exists_sq_of_frac_sq
    (x := algebraMap K2 (FractionRing K2) m / algebraMap K2 (FractionRing K2) n) ?_
  rw [div_pow, ← map_pow, ← map_pow, ← h, map_mul, map_pow]
  field_simp

section Coeffs

variable {R : Type*} [CommRing R]

lemma coeff_eq_of_quad {a b c a' b' c' : R}
    (h : C a * X ^ 2 + C b * X + C c = C a' * X ^ 2 + C b' * X + C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have e2 := congrArg (fun f : R[X] => f.coeff 2) h
  have e1 := congrArg (fun f : R[X] => f.coeff 1) h
  have e0 := congrArg (fun f : R[X] => f.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e2 e1 e0
  norm_num at e2 e1 e0
  exact ⟨e2, e1, e0⟩

lemma coeff_eq_of_quartic {a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : R}
    (h : C a4 * X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 =
      C b4 * X ^ 4 + C b3 * X ^ 3 + C b2 * X ^ 2 + C b1 * X + C b0) :
    a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have e4 := congrArg (fun f : R[X] => f.coeff 4) h
  have e3 := congrArg (fun f : R[X] => f.coeff 3) h
  have e2 := congrArg (fun f : R[X] => f.coeff 2) h
  have e1 := congrArg (fun f : R[X] => f.coeff 1) h
  have e0 := congrArg (fun f : R[X] => f.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e4 e3 e2 e1 e0
  norm_num at e4 e3 e2 e1 e0
  exact ⟨e4, e3, e2, e1, e0⟩

end Coeffs

lemma sq_expand_one (a1 a0 : Polynomial ℂ) :
    (C a1 * X + C a0 : K2) ^ 2 = C (a1 ^ 2) * X ^ 2 + C (2 * a1 * a0) * X + C (a0 ^ 2) := by
  simp only [C_mul, C_pow, C_ofNat]; ring

lemma quadR_form (K0 : ℂ) :
    quadR K0 = C (-1) * X ^ 2 + C 0 * X + C (C K0 - X ^ 2) := by
  simp only [quadR, map_neg, map_one, map_zero]; ring

lemma X_sq_sub_ne (K0 : ℂ) : (C K0 - X ^ 2 : Polynomial ℂ) ≠ 0 := by
  intro h0
  have := congrArg (fun f : Polynomial ℂ => f.coeff 2) h0
  simp only [coeff_sub, coeff_C, coeff_X_pow, coeff_zero] at this
  norm_num at this

lemma quadR_not_sq (K0 : ℂ) (h : K2) : h ^ 2 ≠ quadR K0 := by
  intro hh
  have hR : (quadR K0).natDegree = 2 := by
    unfold quadR; compute_degree!
  have hdeg : h.natDegree = 1 := by
    have := congrArg natDegree hh
    rw [natDegree_pow, hR] at this; omega
  have hform := eq_X_add_C_of_natDegree_le_one hdeg.le
  rw [hform, sq_expand_one, quadR_form] at hh
  obtain ⟨e2, e1, e0⟩ := coeff_eq_of_quad hh
  have ha1 : h.coeff 1 ≠ 0 := by
    intro h0; rw [h0] at e2; norm_num at e2
  have ha0 : h.coeff 0 = 0 := by
    have : (2 * h.coeff 1) * h.coeff 0 = 0 := by rw [e1]
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero two_ne_zero ha1)
    · exact h'
  rw [ha0] at e0
  exact X_sq_sub_ne K0 (by rw [← e0]; ring)

lemma sq_expand_two (h2 h1 h0 : Polynomial ℂ) :
    (C h2 * X ^ 2 + C h1 * X + C h0 : K2) ^ 2 =
      C (h2 ^ 2) * X ^ 4 + C (2 * h2 * h1) * X ^ 3 + C (h1 ^ 2 + 2 * h2 * h0) * X ^ 2 +
        C (2 * h1 * h0) * X + C (h0 ^ 2) := by
  simp only [C_mul, C_pow, C_add, C_ofNat]; ring

lemma quartic_expand (e1 e2 : Polynomial ℂ) :
    ((X ^ 2 + C e1) * (X ^ 2 + C e2) : K2) =
      C 1 * X ^ 4 + C 0 * X ^ 3 + C (e1 + e2) * X ^ 2 + C 0 * X + C (e1 * e2) := by
  simp only [C_mul, C_add, map_one, map_zero]; ring

lemma quartic_not_sq {e1 e2 : Polynomial ℂ} (hne : e1 ≠ e2) (h : K2) :
    h ^ 2 ≠ (X ^ 2 + C e1) * (X ^ 2 + C e2) := by
  intro hh
  have hP : ((X ^ 2 + C e1) * (X ^ 2 + C e2) : K2).natDegree = 4 := by
    have : ((X ^ 2 + C e1) * (X ^ 2 + C e2) : K2) = X ^ 4 + C (e1 + e2) * X ^ 2 + C (e1 * e2) := by
      simp only [C_mul, C_add]; ring
    rw [this]; compute_degree!
  have hdeg : h.natDegree = 2 := by
    have := congrArg natDegree hh
    rw [natDegree_pow, hP] at this; omega
  have hform : h = C (h.coeff 2) * X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0) := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' h (n := 3) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add]
    ring
  rw [hform, sq_expand_two, quartic_expand] at hh
  obtain ⟨c4, c3, c2, _, c0⟩ := coeff_eq_of_quartic hh
  set a := h.coeff 2
  set b := h.coeff 1
  set d := h.coeff 0
  have ha : a ≠ 0 := by intro h0; rw [h0] at c4; norm_num at c4
  have hb : b = 0 := by
    have : (2 * a) * b = 0 := by rw [c3]
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero two_ne_zero ha)
    · exact h'
  rw [hb] at c2
  have hsq : (e1 - e2) ^ 2 = 0 := by
    linear_combination (-(e1 + e2 + 2 * a * d)) * c2 + 4 * c0 + 4 * d ^ 2 * c4
  exact hne (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq))

/-- `(c² - R)(9c² - R)` is not a square in `ℂ[U][V]` for `c ≠ 0`. -/
lemma norm_not_sq (K0 c : ℂ) (hc : c ≠ 0) (h : K2) :
    h ^ 2 ≠ (cK c ^ 2 - quadR K0) * (9 * cK c ^ 2 - quadR K0) := by
  have hform : (cK c ^ 2 - quadR K0) * (9 * cK c ^ 2 - quadR K0) =
      (X ^ 2 + C (X ^ 2 + C (c ^ 2 - K0))) * (X ^ 2 + C (X ^ 2 + C (9 * c ^ 2 - K0))) := by
    simp only [quadR, cK, C_sub, C_add, C_mul, C_pow, C_ofNat]; ring
  rw [hform]
  refine quartic_not_sq ?_ h
  intro heq
  have h1 : C (c ^ 2 - K0) = C (9 * c ^ 2 - K0) := by
    have := congrArg (fun f : Polynomial ℂ => f - X ^ 2) heq
    simpa using this
  have h2 : c ^ 2 - K0 = 9 * c ^ 2 - K0 := C_injective h1
  have h8 : c ^ 2 = 0 := by linear_combination -(1 / 8 : ℂ) * h2
  exact hc (pow_eq_zero_iff two_ne_zero |>.mp h8)

lemma cK_sq_sub_quadR_ne_zero (K0 c : ℂ) : cK c ^ 2 - quadR K0 ≠ 0 := by
  intro h0
  have hform : cK c ^ 2 - quadR K0 = C 1 * X ^ 2 + C 0 * X + C (X ^ 2 + C (c ^ 2 - K0)) := by
    simp only [quadR, cK, C_sub, C_add, C_pow, map_one, map_zero]; ring
  rw [hform] at h0
  have h0' : C 1 * X ^ 2 + C 0 * X + C (X ^ 2 + C (c ^ 2 - K0)) =
      (C 0 * X ^ 2 + C 0 * X + C 0 : K2) := by rw [h0]; simp
  exact one_ne_zero (coeff_eq_of_quad h0').1

/-- The norm computation: no `a, b` with `(a + b y)² = W (c + y)³ (y - 3c)` in `K2[y]/(y² - R)`. -/
theorem no_norm_solution (K0 c : ℂ) (hc : c ≠ 0) {a b W : K2} (hW : W ≠ 0)
    (h0 : a ^ 2 + b ^ 2 * quadR K0 =
      W * (quadR K0 ^ 2 - 6 * cK c ^ 2 * quadR K0 - 3 * cK c ^ 4))
    (h1 : 2 * a * b = W * (-8 * cK c ^ 3)) : False := by
  set R := quadR K0
  have hid : (cK c ^ 2 - R) * (9 * cK c ^ 2 - R) * (W * (cK c ^ 2 - R)) ^ 2 =
      (a ^ 2 - b ^ 2 * R) ^ 2 := by
    linear_combination (-(a ^ 2 + b ^ 2 * R + W * (R ^ 2 - 6 * cK c ^ 2 * R - 3 * cK c ^ 4))) * h0 +
      R * (2 * a * b + W * (-8 * cK c ^ 3)) * h1
  have hn : W * (cK c ^ 2 - R) ≠ 0 := mul_ne_zero hW (cK_sq_sub_quadR_ne_zero K0 c)
  obtain ⟨g, hg⟩ := exists_sq_of_mul_sq hn hid
  exact norm_not_sq K0 c hc g hg

/-! ## 2. The Gram cubic in complementary-pair coordinates -/

/-- Even part of the cleared Gram cubic: `4 · Gram = 2 δ₀δ₁δ₂ - gramE σ δ²`, with `σ_j`, `δ_j`
the sum and difference of the two squared lengths of the complementary pair `j`. -/
def gramE {R : Type*} [CommRing R] (σ0 σ1 σ2 D0 D1 D2 : R) : R :=
  D0 * (σ1 + σ2 - σ0) + D1 * (σ0 + σ2 - σ1) + D2 * (σ0 + σ1 - σ2) +
    σ0 ^ 3 + σ1 ^ 3 + σ2 ^ 3 - σ0 ^ 2 * σ1 - σ0 ^ 2 * σ2 - σ1 ^ 2 * σ0 - σ1 ^ 2 * σ2 -
    σ2 ^ 2 * σ0 - σ2 ^ 2 * σ1 + 2 * σ0 * σ1 * σ2

/-- `σ = p² + q²` in terms of `s = p + q` when `p q = c s`. -/
def sig {R : Type*} [CommRing R] (c s : R) : R := s ^ 2 - 2 * c * s

/-- `δ² = (p² - q²)²` in terms of `s = p + q` when `p q = c s`. -/
def dsq {R : Type*} [CommRing R] (c s : R) : R := s ^ 2 * (s ^ 2 - 4 * c * s)

section MapLemmas

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

lemma map_gramE (σ0 σ1 σ2 D0 D1 D2 : R) :
    f (gramE σ0 σ1 σ2 D0 D1 D2) = gramE (f σ0) (f σ1) (f σ2) (f D0) (f D1) (f D2) := by
  simp only [gramE, map_add, map_sub, map_mul, map_pow, map_ofNat]

lemma map_sig (c s : R) : f (sig c s) = sig (f c) (f s) := by
  simp only [sig, map_sub, map_mul, map_pow, map_ofNat]

lemma map_dsq (c s : R) : f (dsq c s) = dsq (f c) (f s) := by
  simp only [dsq, map_sub, map_mul, map_pow, map_ofNat]

end MapLemmas

/-- The planar Gram relation, written with complementary pairs `(p_j, q_j)` (edges `{0,5}`,
`{1,4}`, `{2,3}`). -/
lemma gram_pairs {L : Type*} [Field L] [Algebra ℂ L] (p q : Fin 3 → L)
    (hgram : MvPolynomial.aeval ![p 0 ^ 2, p 1 ^ 2, p 2 ^ 2, q 2 ^ 2, q 1 ^ 2, q 0 ^ 2]
      planarGramClearedMvPoly6 = 0) :
    2 * ((p 0 ^ 2 - q 0 ^ 2) * (p 1 ^ 2 - q 1 ^ 2) * (p 2 ^ 2 - q 2 ^ 2)) =
      gramE (p 0 ^ 2 + q 0 ^ 2) (p 1 ^ 2 + q 1 ^ 2) (p 2 ^ 2 + q 2 ^ 2)
        ((p 0 ^ 2 - q 0 ^ 2) ^ 2) ((p 1 ^ 2 - q 1 ^ 2) ^ 2) ((p 2 ^ 2 - q 2 ^ 2) ^ 2) := by
  set Z : Fin 6 → L := ![p 0 ^ 2, p 1 ^ 2, p 2 ^ 2, q 2 ^ 2, q 1 ^ 2, q 0 ^ 2] with hZ
  have z0 : Z 0 = p 0 ^ 2 := rfl
  have z1 : Z 1 = p 1 ^ 2 := rfl
  have z2 : Z 2 = p 2 ^ 2 := rfl
  have z3 : Z 3 = q 2 ^ 2 := rfl
  have z4 : Z 4 = q 1 ^ 2 := rfl
  have z5 : Z 5 = q 0 ^ 2 := rfl
  have h := hgram
  simp only [planarGramClearedMvPoly6, map_add, map_sub, map_mul, map_ofNat,
    MvPolynomial.aeval_X, z0, z1, z2, z3, z4, z5] at h
  unfold gramE
  linear_combination 4 * h

/-! ## 3. Nonvanishing in `K2` -/

/-- `s₁ = U + c₁` in `K2`. -/
noncomputable abbrev sU (c : ℂ) : K2 := C X + cK c

/-- `s₂ = V + c₂` in `K2`. -/
noncomputable abbrev sV (c : ℂ) : K2 := X + cK c

lemma dsq_eq {R : Type*} [CommRing R] (c s : R) : dsq c s = s ^ 3 * (s - 4 * c) := by
  unfold dsq; ring

lemma dsq_sV_ne_zero (c : ℂ) : dsq (cK c) (sV c) ≠ 0 := by
  rw [dsq_eq]
  refine mul_ne_zero (pow_ne_zero _ (X_add_C_ne_zero _)) ?_
  have : sV c - 4 * cK c = X + C (C (-3 * c)) := by
    simp only [sV, cK, C_mul, C_neg, C_ofNat]; ring
  rw [this]; exact X_add_C_ne_zero _

lemma dsq_sU_ne_zero (c : ℂ) : dsq (cK c) (sU c) ≠ 0 := by
  rw [dsq_eq]
  have h1 : sU c = C (X + C c) := by simp only [sU, cK, C_add]
  have h2 : sU c - 4 * cK c = C (X + C (-3 * c)) := by
    simp only [sU, cK, C_add, C_mul, C_neg, C_ofNat]; ring
  rw [h2, h1]
  exact mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr (X_add_C_ne_zero _)))
    (C_ne_zero.mpr (X_add_C_ne_zero _))

/-! ## 4. The obstruction -/

/-- **Quadric obstruction (`saari_equal_mass.tex` Section 4.6, `0 sorry`).**
Let `p_j, q_j` be the signed lengths of the three complementary pairs in a field `L ⊇ ℂ`, with
constant complementary potentials (`p_j q_j = c_j (p_j + q_j)`, i.e. `1/p_j + 1/q_j = 1/c_j`),
unit inertia (`∑ (p_j² + q_j²) = 4`), and the planar Gram relation. If `c₀ ≠ 0` and the shifted
sums `s₁ - c₁`, `s₂ - c₂` are algebraically independent over `ℂ`, this is impossible. -/
theorem quadric_obstruction {L : Type*} [Field L] [Algebra ℂ L]
    (p q : Fin 3 → L) (c : Fin 3 → ℂ)
    (hpi : ∀ j, p j * q j = algebraMap ℂ L (c j) * (p j + q j))
    (hsum : ∑ j, (p j ^ 2 + q j ^ 2) = 4)
    (hgram : MvPolynomial.aeval ![p 0 ^ 2, p 1 ^ 2, p 2 ^ 2, q 2 ^ 2, q 1 ^ 2, q 0 ^ 2]
      planarGramClearedMvPoly6 = 0)
    (hc0 : c 0 ≠ 0)
    (hind : Function.Injective (eval₂RingHom (eval₂RingHom (algebraMap ℂ L)
      (p 1 + q 1 - algebraMap ℂ L (c 1))) (p 2 + q 2 - algebraMap ℂ L (c 2)))) : False := by
  set ι := algebraMap ℂ L with hι
  set φ := eval₂RingHom (eval₂RingHom ι (p 1 + q 1 - ι (c 1))) (p 2 + q 2 - ι (c 2)) with hφdef
  have hφc : ∀ z : ℂ, φ (cK z) = ι z := fun z => by simp [φ, cK]
  have hφU : φ (sU (c 1)) = p 1 + q 1 := by simp [φ, sU, cK]
  have hφV : φ (sV (c 2)) = p 2 + q 2 := by simp [φ, sV, cK]
  set y := p 0 + q 0 - ι (c 0) with hydef
  set K0 : ℂ := 4 + c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 with hK0
  have hφR : φ (quadR K0) =
      ι K0 - (p 1 + q 1 - ι (c 1)) ^ 2 - (p 2 + q 2 - ι (c 2)) ^ 2 := by
    simp [φ, quadR, eval₂_pow]
  have hy : y ^ 2 = φ (quadR K0) := by
    rw [hφR, hK0]
    simp only [map_add, map_pow, map_ofNat]
    rw [Fin.sum_univ_three] at hsum
    linear_combination hsum + 2 * hpi 0 + 2 * hpi 1 + 2 * hpi 2
  -- `1, y` are linearly independent over `φ(K2)`.
  have hlin : ∀ m n : K2, φ m + φ n * y = 0 → m = 0 ∧ n = 0 := by
    intro m n hmn
    by_cases hn : n = 0
    · subst hn
      rw [map_zero, zero_mul, add_zero] at hmn
      exact ⟨hind (hmn.trans (map_zero φ).symm), rfl⟩
    · exfalso
      have hm : φ m = -(φ n * y) := eq_neg_of_add_eq_zero_left hmn
      have h2 : φ (quadR K0 * n ^ 2) = φ (m ^ 2) := by
        rw [map_mul, map_pow, map_pow, hm, ← hy]; ring
      obtain ⟨g, hg⟩ := exists_sq_of_mul_sq hn (hind h2)
      exact quadR_not_sq K0 g hg
  -- Every element of `φ(K2)[y]` is `φ a + φ b y`.
  have hred : ∀ f : Polynomial K2, ∃ a b : K2, f.eval₂ φ y = φ a + φ b * y := by
    intro f
    have hg : (X ^ 2 - C (quadR K0) : Polynomial K2).Monic := monic_X_pow_sub_C _ two_ne_zero
    have hg1 : (X ^ 2 - C (quadR K0) : Polynomial K2) ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      exact two_ne_zero this
    have hψg : (X ^ 2 - C (quadR K0) : Polynomial K2).eval₂ φ y = 0 := by
      simp [eval₂_sub, hy]
    have hr : (f %ₘ (X ^ 2 - C (quadR K0))).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f hg hg1
      rw [natDegree_X_pow_sub_C] at this; omega
    refine ⟨(f %ₘ (X ^ 2 - C (quadR K0))).coeff 0, (f %ₘ (X ^ 2 - C (quadR K0))).coeff 1, ?_⟩
    conv_lhs => rw [← modByMonic_add_div f (X ^ 2 - C (quadR K0)), eq_X_add_C_of_natDegree_le_one hr]
    rw [eval₂_add, eval₂_mul, hψg, zero_mul, add_zero, eval₂_add, eval₂_mul, eval₂_C, eval₂_C,
      eval₂_X]
    ring
  -- Pair identities.
  have hσ : ∀ j, p j ^ 2 + q j ^ 2 = sig (ι (c j)) (p j + q j) := fun j => by
    unfold sig; linear_combination (-2 : L) * hpi j
  have hδ : ∀ j, (p j ^ 2 - q j ^ 2) ^ 2 = dsq (ι (c j)) (p j + q j) := fun j => by
    unfold dsq; linear_combination (-4 * (p j + q j) ^ 2) * hpi j
  have hG := gram_pairs p q hgram
  rw [hσ 0, hσ 1, hσ 2, hδ 0, hδ 1, hδ 2] at hG
  -- The Gram product lies in `φ(K2)[y]`.
  have hs0 : p 0 + q 0 = y + ι (c 0) := by rw [hydef]; ring
  let F : Polynomial K2 :=
    gramE (sig (C (cK (c 0))) (X + C (cK (c 0)))) (sig (C (cK (c 1))) (C (sU (c 1))))
      (sig (C (cK (c 2))) (C (sV (c 2))))
      (dsq (C (cK (c 0))) (X + C (cK (c 0)))) (dsq (C (cK (c 1))) (C (sU (c 1))))
      (dsq (C (cK (c 2))) (C (sV (c 2))))
  have hF : F.eval₂ φ y =
      gramE (sig (ι (c 0)) (p 0 + q 0)) (sig (ι (c 1)) (p 1 + q 1)) (sig (ι (c 2)) (p 2 + q 2))
        (dsq (ι (c 0)) (p 0 + q 0)) (dsq (ι (c 1)) (p 1 + q 1))
        (dsq (ι (c 2)) (p 2 + q 2)) := by
    have h := map_gramE (eval₂RingHom φ y)
      (sig (C (cK (c 0))) (X + C (cK (c 0)))) (sig (C (cK (c 1))) (C (sU (c 1))))
      (sig (C (cK (c 2))) (C (sV (c 2))))
      (dsq (C (cK (c 0))) (X + C (cK (c 0)))) (dsq (C (cK (c 1))) (C (sU (c 1))))
      (dsq (C (cK (c 2))) (C (sV (c 2))))
    simp only [map_sig (R := K2[X]) (S := L) (eval₂RingHom φ y),
      map_dsq (R := K2[X]) (S := L) (eval₂RingHom φ y)] at h
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_X, eval₂_C, hφc, hφU, hφV] at h
    rw [hs0]
    exact h
  obtain ⟨a, b, hab⟩ := hred F
  rw [hF, ← hG] at hab
  -- Square it.
  set W : K2 := 4 * (dsq (cK (c 1)) (sU (c 1)) * dsq (cK (c 2)) (sV (c 2))) with hWdef
  set α0 : K2 := quadR K0 ^ 2 - 6 * cK (c 0) ^ 2 * quadR K0 - 3 * cK (c 0) ^ 4 with hα0
  set α1 : K2 := -8 * cK (c 0) ^ 3 with hα1
  have hD0 : dsq (ι (c 0)) (p 0 + q 0) = φ α0 + φ α1 * y := by
    rw [hs0, hα0, hα1]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_neg, hφc]
    unfold dsq
    linear_combination (y ^ 2 + φ (quadR K0) - 6 * ι (c 0) ^ 2) * hy
  have hφW : φ W = 4 * (dsq (ι (c 1)) (p 1 + q 1) * dsq (ι (c 2)) (p 2 + q 2)) := by
    rw [hWdef]
    simp only [map_mul, map_ofNat, map_dsq (R := K2) (S := L) φ, hφc, hφU, hφV]
  have hkey : (φ a + φ b * y) ^ 2 = φ W * (φ α0 + φ α1 * y) := by
    rw [← hab, ← hD0, hφW, ← hδ 0, ← hδ 1, ← hδ 2]; ring
  have hm : φ (a ^ 2 + b ^ 2 * quadR K0 - W * α0) + φ (2 * a * b - W * α1) * y = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    linear_combination hkey - (φ b) ^ 2 * hy
  obtain ⟨h0, h1⟩ := hlin _ _ hm
  have hWne : W ≠ 0 := by
    rw [hWdef]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (dsq_sU_ne_zero _) (dsq_sV_ne_zero _))
  exact no_norm_solution K0 (c 0) hc0 hWne (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)

end DimTwoQuadric
end Saari.EqualMass
