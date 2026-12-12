import Saari.EqualMassDimTwo.TangentCombined

/-!
# Equal-Mass (`no_dim_two`): tangential divisors at shape infinity (`0 sorry`)

`saari_equal_mass.tex` Section 4.6 (`sec:d2-forced-tangency`), the infinite-shape counterpart of
`no_complementary_pole`, for a flow box `FB : TangentFlowBox C F X`.

`r : Fin 6 → L` are the signed distances (as in `no_complementary_pole`), `N < 0` the minimal order
of their expansions (`-N` = maximal pole order), `(FB.emb (r e)).coeff N` the leading coefficients.

* `gramExpr`: the cleared planar Gram cubic of six squared distances (`= planarGramClearedMvPoly6`).
* `star_of_three_nonzero`: three nonzero leading squares with zero sum and zero Gram cubic form a
  star (Section 8.1 of the TeX, in the `Fin 6` edge numbering, without choosing a permutation).
* `infinite_shape_cases`: inertia + Gram + "the projective distance image is a curve" (`hcurve`)
  exclude zero, one and two maximal poles; three maximal poles form a star.
* `no_complementary_pole_infinite`: no complementary potential has a pole, conditional on the local
  exclusions `hStar` (Sections 4.9-4.10) and `hFourAdj` (Section 4.8). Four maximal poles with
  complementary zeros give no pole by `no_pole_of_others_regular`, so Section 4.7 is not needed here.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

/-! ## The Gram cubic -/

/-- Cleared planar Gram cubic of the six squared distances (edge numbering of `sqDistPair`). -/
def gramExpr {R : Type*} [CommRing R] (Z : Fin 6 → R) : R :=
  Z 0 * (4 * Z 1 * Z 2 - (Z 1 + Z 2 - Z 5) * (Z 1 + Z 2 - Z 5)) -
    Z 2 * ((Z 0 + Z 1 - Z 3) * (Z 0 + Z 1 - Z 3)) -
    Z 1 * ((Z 0 + Z 2 - Z 4) * (Z 0 + Z 2 - Z 4)) +
    (Z 0 + Z 1 - Z 3) * (Z 0 + Z 2 - Z 4) * (Z 1 + Z 2 - Z 5)

lemma map_gramExpr {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (Z : Fin 6 → R) :
    φ (gramExpr Z) = gramExpr fun e => φ (Z e) := by
  simp only [gramExpr, map_add, map_sub, map_mul, map_ofNat]

/-- `gramExpr` is the value of `planarGramClearedMvPoly6`. -/
lemma aeval_planarGram_eq_gramExpr {R : Type*} [CommRing R] [Algebra ℂ R] (Z : Fin 6 → R) :
    MvPolynomial.aeval Z planarGramClearedMvPoly6 = gramExpr Z := by
  simp only [planarGramClearedMvPoly6, gramExpr, map_add, map_sub, map_mul, map_ofNat,
    MvPolynomial.aeval_X]
  ring

/-! ## Edge masks -/

section Masks

private lemma mask_transfer (p : (Fin 6 → Bool) → Prop) (h : ∀ c : Fin 64, p (maskOfCode c))
    (m : Fin 6 → Bool) : p m := by
  have heq : maskOfCode (codeOfMask m) = m := funext (maskOfCode_codeOfMask m)
  rw [← heq]; exact h _

private lemma maskCount_eq_sum_code : ∀ c : Fin 64, maskCount (maskOfCode c) =
    (maskOfCode c 0).toNat + (maskOfCode c 1).toNat + (maskOfCode c 2).toNat +
      (maskOfCode c 3).toNat + (maskOfCode c 4).toNat + (maskOfCode c 5).toNat := by
  decide +kernel

lemma maskCount_eq_sum (m : Fin 6 → Bool) : maskCount m =
    (m 0).toNat + (m 1).toNat + (m 2).toNat + (m 3).toNat + (m 4).toNat + (m 5).toNat :=
  mask_transfer (fun m => maskCount m =
    (m 0).toNat + (m 1).toNat + (m 2).toNat + (m 3).toNat + (m 4).toNat + (m 5).toNat)
    maskCount_eq_sum_code m

private lemma mask_zero_code : ∀ (c : Fin 64), maskCount (maskOfCode c) = 0 →
    ∀ e : Fin 6, maskOfCode c e = false := by
  decide +kernel

lemma mask_zero {m : Fin 6 → Bool} (h : maskCount m = 0) (e : Fin 6) : m e = false :=
  mask_transfer (fun m => maskCount m = 0 → ∀ e : Fin 6, m e = false) mask_zero_code m h e

private lemma mask_one_code : ∀ (c : Fin 64), maskCount (maskOfCode c) = 1 →
    ∃ a : Fin 6, ∀ e : Fin 6, maskOfCode c e = true ↔ e = a := by
  decide +kernel

lemma mask_one {m : Fin 6 → Bool} (h : maskCount m = 1) :
    ∃ a : Fin 6, ∀ e : Fin 6, m e = true ↔ e = a :=
  mask_transfer (fun m => maskCount m = 1 → ∃ a : Fin 6, ∀ e : Fin 6, m e = true ↔ e = a)
    mask_one_code m h

private lemma mask_two_code : ∀ (c : Fin 64), maskCount (maskOfCode c) = 2 →
    ∃ a b : Fin 6, a ≠ b ∧ ∀ e : Fin 6, maskOfCode c e = true ↔ (e = a ∨ e = b) := by
  decide +kernel

lemma mask_two {m : Fin 6 → Bool} (h : maskCount m = 2) :
    ∃ a b : Fin 6, a ≠ b ∧ ∀ e : Fin 6, m e = true ↔ (e = a ∨ e = b) :=
  mask_transfer (fun m => maskCount m = 2 →
    ∃ a b : Fin 6, a ≠ b ∧ ∀ e : Fin 6, m e = true ↔ (e = a ∨ e = b)) mask_two_code m h

private lemma mask_four_code : ∀ (c : Fin 64) (f g : Fin 6), f ≠ g → maskOfCode c f = false →
    maskOfCode c g = false → 4 ≤ maskCount (maskOfCode c) →
    ∀ e : Fin 6, e ≠ f → e ≠ g → maskOfCode c e = true := by
  decide +kernel

/-- Two distinct edges outside a mask with at least four edges: the mask is their complement. -/
lemma mask_four {m : Fin 6 → Bool} {f g : Fin 6} (hfg : f ≠ g) (hf : m f = false)
    (hg : m g = false) (h4 : 4 ≤ maskCount m) (e : Fin 6) (hef : e ≠ f) (heg : e ≠ g) :
    m e = true :=
  mask_transfer (fun m => ∀ f g : Fin 6, f ≠ g → m f = false → m g = false → 4 ≤ maskCount m →
    ∀ e : Fin 6, e ≠ f → e ≠ g → m e = true) mask_four_code m f g hfg hf hg h4 e hef heg

end Masks

/-! ## Three nonzero leading squares form a star -/

/-- **Star of maximal poles** (TeX Section 8.1, used in 4.6/4.9). Six numbers with zero sum and zero
Gram cubic, exactly three of them nonzero: the nonzero ones are the three edges at one vertex. -/
theorem star_of_three_nonzero {K : Type*} [Field K] [CharZero K] {Z : Fin 6 → K}
    [∀ e, Decidable (Z e ≠ 0)] (hsum : ∑ e, Z e = 0) (hgram : gramExpr Z = 0)
    (h3 : maskCount (fun e => decide (Z e ≠ 0)) = 3) :
    ∃ v : Fin 4, ∀ e, Z e ≠ 0 ↔ (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2) := by
  rw [maskCount_eq_sum] at h3
  rw [Fin.sum_univ_six] at hsum
  unfold gramExpr at hgram
  by_cases h0 : Z 0 = 0 <;> by_cases h1 : Z 1 = 0 <;> by_cases h2 : Z 2 = 0 <;>
    by_cases h3' : Z 3 = 0 <;> by_cases h4 : Z 4 = 0 <;> by_cases h5 : Z 5 = 0 <;>
    simp [h0, h1, h2, h3', h4, h5] at h3 <;>
    first
    | (refine ⟨0, fun e => ?_⟩
       (fin_cases e <;> simp [sqDistPair, Matrix.cons_val, h0, h1, h2, h3', h4, h5])
       done)
    | (refine ⟨1, fun e => ?_⟩
       (fin_cases e <;> simp [sqDistPair, Matrix.cons_val, h0, h1, h2, h3', h4, h5])
       done)
    | (refine ⟨2, fun e => ?_⟩
       (fin_cases e <;> simp [sqDistPair, Matrix.cons_val, h0, h1, h2, h3', h4, h5])
       done)
    | (refine ⟨3, fun e => ?_⟩
       (fin_cases e <;> simp [sqDistPair, Matrix.cons_val, h0, h1, h2, h3', h4, h5])
       done)
    | (exfalso
       simp only [h0, h1, h2, h3', h4, h5] at hgram hsum
       first
       | exact mul_ne_zero (mul_ne_zero h0 h1) h3' (by linear_combination -hgram)
       | exact mul_ne_zero (mul_ne_zero h0 h2) h4 (by linear_combination -hgram)
       | exact mul_ne_zero (mul_ne_zero h1 h2) h5 (by linear_combination -hgram)
       | exact mul_ne_zero (mul_ne_zero h3' h4) h5 (by linear_combination -hgram)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h5)
           (by linear_combination hgram + Z 0 * Z 5 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h0 h2) h5)
           (by linear_combination hgram + Z 0 * Z 5 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h0 h3') h5)
           (by linear_combination hgram + Z 0 * Z 5 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h0 h4) h5)
           (by linear_combination hgram + Z 0 * Z 5 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h1 h0) h4)
           (by linear_combination hgram + Z 1 * Z 4 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h4)
           (by linear_combination hgram + Z 1 * Z 4 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h1 h3') h4)
           (by linear_combination hgram + Z 1 * Z 4 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h1 h5) h4)
           (by linear_combination hgram + Z 1 * Z 4 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h2 h0) h3')
           (by linear_combination hgram + Z 2 * Z 3 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) h3')
           (by linear_combination hgram + Z 2 * Z 3 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h2 h4) h3')
           (by linear_combination hgram + Z 2 * Z 3 * hsum)
       | exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h2 h5) h3')
           (by linear_combination hgram + Z 2 * Z 3 * hsum))

/-! ## Leading coefficients of Laurent expansions -/

section Lead

variable {F : Type*} [Field F]

/-- `x` has order at least `m` and `m`-th coefficient `c`. -/
def Lc (m : ℤ) (x : LaurentSeries F) (c : F) : Prop :=
  (m : WithTop ℤ) ≤ x.orderTop ∧ x.coeff m = c

lemma Lc.add {m : ℤ} {x y : LaurentSeries F} {c d : F} (hx : Lc m x c) (hy : Lc m y d) :
    Lc m (x + y) (c + d) :=
  ⟨orderTop_add_ge hx.1 hy.1, by rw [HahnSeries.coeff_add, hx.2, hy.2]⟩

lemma Lc.sub {m : ℤ} {x y : LaurentSeries F} {c d : F} (hx : Lc m x c) (hy : Lc m y d) :
    Lc m (x - y) (c - d) :=
  ⟨orderTop_sub_ge hx.1 hy.1, by rw [HahnSeries.coeff_sub, hx.2, hy.2]⟩

lemma Lc.mul {m n : ℤ} {x y : LaurentSeries F} {c d : F} (hx : Lc m x c) (hy : Lc n y d) :
    Lc (m + n) (x * y) (c * d) :=
  ⟨orderTop_mul_ge hx.1 hy.1, by rw [coeff_mul_at_sum_orderTop hx.1 hy.1, hx.2, hy.2]⟩

lemma Lc.cast {m n : ℤ} {x : LaurentSeries F} {c : F} (h : m = n) (hx : Lc m x c) : Lc n x c :=
  h ▸ hx

lemma Lc.four : Lc 0 (4 : LaurentSeries F) 4 := by
  have h4 : (4 : LaurentSeries F) = HahnSeries.single 0 (4 : F) := (map_ofNat HahnSeries.C 4).symm
  rw [h4]
  exact ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same 0 4⟩

/-- Leading coefficient of the Gram cubic. -/
lemma Lc.gram {m : ℤ} {Z : Fin 6 → LaurentSeries F} {c : Fin 6 → F} (h : ∀ e, Lc m (Z e) (c e)) :
    Lc (m + (m + m)) (gramExpr Z) (gramExpr c) := by
  have G01 := ((h 0).add (h 1)).sub (h 3)
  have G02 := ((h 0).add (h 2)).sub (h 4)
  have G12 := ((h 1).add (h 2)).sub (h 5)
  have t1 := (h 0).mul ((((Lc.four.mul (h 1)).mul (h 2)).cast (by ring : (0 + m) + m = m + m)).sub
    (G12.mul G12))
  have t2 := (h 2).mul (G01.mul G01)
  have t3 := (h 1).mul (G02.mul G02)
  have t4 := ((G01.mul G02).mul G12).cast (by ring : (m + m) + m = m + (m + m))
  exact ((t1.sub t2).sub t3).add t4

end Lead

/-! ## The case analysis at shape infinity -/

section Main

variable {C L F : Type*} [Field C] [CharZero C] [Field L] [Field F] [Algebra C L] [Algebra C F]
variable {X : Derivation C L L}

omit [Field L] [Algebra C L] in
/-- A square root of `-1` is a constant. -/
lemma d_eq_zero_of_sq_eq_neg_one (D : Derivation C F F) {x : F} (h : x ^ 2 = -1) : D x = 0 := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx] at h
    norm_num at h
  have hd := congrArg D h
  rw [pow_two, D.leibniz, smul_eq_mul, map_neg, D.map_one_eq_zero, neg_zero] at hd
  have : 2 * x * D x = 0 := by linear_combination hd
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2F hx0)

omit [CharZero C] in
/-- The leading data of the six signed distances at order `N`. -/
lemma lead_data (FB : TangentFlowBox C F X) (r : Fin 6 → L) (hr0 : ∀ e, r e ≠ 0)
    (N : ℤ) (hmin : ∀ e, N ≤ (FB.emb (r e)).order) (e : Fin 6) :
    Lc N (FB.emb (r e)) ((FB.emb (r e)).coeff N) ∧
      ((FB.emb (r e)).coeff N ≠ 0 ↔ (FB.emb (r e)).order = N) := by
  have hne : FB.emb (r e) ≠ 0 := (_root_.map_ne_zero FB.emb).mpr (hr0 e)
  have hle : (N : WithTop ℤ) ≤ (FB.emb (r e)).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne]; exact_mod_cast hmin e
  refine ⟨⟨hle, rfl⟩, ?_⟩
  constructor
  · intro hc
    exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hle, hc⟩).2
  · intro ho
    exact (order_eq_iff_orderTop_and_coeff.mp ⟨hne, ho⟩).2

omit [CharZero C] in
/-- The maximal pole order exists at infinite shape. -/
lemma exists_maximal_pole_order (FB : TangentFlowBox C F X) (r : Fin 6 → L)
    (hinf : ∃ e, (FB.emb (r e)).order < 0) :
    ∃ N : ℤ, N < 0 ∧ (∀ e, N ≤ (FB.emb (r e)).order) ∧ ∃ e, (FB.emb (r e)).order = N := by
  obtain ⟨e₀, -, he₀⟩ := Finset.exists_min_image (univ : Finset (Fin 6))
    (fun e => (FB.emb (r e)).order) ⟨0, mem_univ _⟩
  obtain ⟨e₁, he₁⟩ := hinf
  exact ⟨_, lt_of_le_of_lt (he₀ e₁ (mem_univ _)) he₁, fun e => he₀ e (mem_univ _), e₀, rfl⟩

/-- **Maximal poles at shape infinity** (Section 4.6, `sec:d2-forced-tangency`). With constant inertia, the
planar Gram relation, and a projective distance image that is a curve (`hcurve`: some ratio of
leading coefficients varies), the edges of maximal pole order are either the three edges of a star,
or at least four in number. -/
theorem infinite_shape_cases (FB : TangentFlowBox C F X) (r : Fin 6 → L) (hr0 : ∀ e, r e ≠ 0)
    (I₀ : C) (hI : ∑ e, r e ^ 2 = algebraMap C L I₀)
    (hgram : gramExpr (fun e => r e ^ 2) = 0)
    (N : ℤ) (hN : N < 0) (hmin : ∀ e, N ≤ (FB.emb (r e)).order)
    (hcurve : ∃ e f, (FB.emb (r f)).coeff N ≠ 0 ∧
      FB.d ((FB.emb (r e)).coeff N / (FB.emb (r f)).coeff N) ≠ 0) :
    (∃ v : Fin 4, ∀ e, (FB.emb (r e)).order = N ↔ (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) ∨
      4 ≤ maskCount (fun e => decide ((FB.emb (r e)).order = N)) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  set a : Fin 6 → LaurentSeries F := fun e => FB.emb (r e) with ha
  set c : Fin 6 → F := fun e => (a e).coeff N with hc
  have hL : ∀ e, Lc N (a e) (c e) := fun e => (lead_data FB r hr0 N hmin e).1
  have hiff : ∀ e, c e ≠ 0 ↔ (a e).order = N := fun e => (lead_data FB r hr0 N hmin e).2
  have hL2 : ∀ e, Lc (N + N) (a e ^ 2) (c e ^ 2) := fun e => by
    rw [pow_two, pow_two]; exact (hL e).mul (hL e)
  -- inertia
  have hsum : ∑ e, c e ^ 2 = 0 := by
    have h1 : ∑ e, a e ^ 2 = HahnSeries.C (algebraMap C F I₀) := by
      rw [← FB.emb_const, ← hI, map_sum]
      exact Finset.sum_congr rfl fun e _ => (map_pow FB.emb (r e) 2).symm
    have h2 := congrArg (fun s : LaurentSeries F => s.coeff (N + N)) h1
    simp only [HahnSeries.coeff_sum] at h2
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun e _ => (hL2 e).2.symm
  -- Gram
  have hg : gramExpr (fun e => c e ^ 2) = 0 := by
    have h1 : gramExpr (fun e => a e ^ 2) = 0 := by
      have := congrArg FB.emb hgram
      rw [map_gramExpr, map_zero] at this
      simpa only [map_pow] using this
    have h2 := (Lc.gram hL2).2
    rw [h1] at h2
    rw [← h2]; rfl
  have hmask : (fun e => decide ((FB.emb (r e)).order = N)) = fun e => decide (c e ^ 2 ≠ 0) := by
    funext e
    exact decide_eq_decide.mpr ((hiff e).symm.trans (pow_ne_zero_iff two_ne_zero).symm)
  rw [hmask]
  set m : Fin 6 → Bool := fun e => decide (c e ^ 2 ≠ 0) with hm
  have hm_iff : ∀ e, m e = true ↔ c e ≠ 0 := fun e => by
    simp only [hm, decide_eq_true_eq]; exact pow_ne_zero_iff two_ne_zero
  obtain ⟨e₁, f₁, hf₁, hvar⟩ := hcurve
  rcases Nat.lt_or_ge (maskCount m) 4 with hlt | hge
  swap
  · exact Or.inr hge
  left
  have hcases : maskCount m = 0 ∨ maskCount m = 1 ∨ maskCount m = 2 ∨ maskCount m = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact absurd ((hm_iff f₁).mpr hf₁) (by rw [mask_zero h0 f₁]; exact Bool.false_ne_true)
  · exfalso
    obtain ⟨p, hp⟩ := mask_one h1
    have hz : ∀ e, e ≠ p → c e ^ 2 = 0 := fun e he => by
      by_contra hne
      exact he ((hp e).mp ((hm_iff e).mpr (fun h0 => hne (by rw [h0]; ring))))
    rw [Finset.sum_eq_single p (fun e _ he => hz e he) (fun h => absurd (mem_univ p) h)] at hsum
    exact ((hm_iff p).mp ((hp p).mpr rfl)) (pow_eq_zero_iff two_ne_zero |>.mp hsum)
  · exfalso
    obtain ⟨p, q, hpq, hp⟩ := mask_two h2
    have hz : ∀ e, e ≠ p → e ≠ q → c e = 0 := fun e he1 he2 => by
      by_contra hne
      rcases (hp e).mp ((hm_iff e).mpr hne) with h | h
      · exact he1 h
      · exact he2 h
    rw [Finset.sum_eq_add p q hpq (fun e _ he => by rw [hz e he.1 he.2]; ring)
      (fun h => absurd (mem_univ p) h) (fun h => absurd (mem_univ q) h)] at hsum
    have hcp : c p ≠ 0 := (hm_iff p).mp ((hp p).mpr (Or.inl rfl))
    have hcq : c q ≠ 0 := (hm_iff q).mp ((hp q).mpr (Or.inr rfl))
    apply hvar
    show FB.d (c e₁ / c f₁) = 0
    have key : ∀ x y : Fin 6, x ≠ y → c x ^ 2 + c y ^ 2 = 0 → c y ≠ 0 → FB.d (c x / c y) = 0 := by
      intro x y _ hxy hy
      apply d_eq_zero_of_sq_eq_neg_one FB.d
      rw [div_pow]; field_simp; linear_combination hxy
    have hf_mem : f₁ = p ∨ f₁ = q := (hp f₁).mp ((hm_iff f₁).mpr hf₁)
    by_cases he0 : c e₁ = 0
    · rw [he0, zero_div, map_zero]
    have he_mem : e₁ = p ∨ e₁ = q := (hp e₁).mp ((hm_iff e₁).mpr he0)
    by_cases hef : e₁ = f₁
    · rw [hef, div_self hf₁]; exact FB.d.map_one_eq_zero
    rcases he_mem with rfl | rfl <;> rcases hf_mem with rfl | rfl
    · exact absurd rfl hef
    · exact key _ _ hef hsum hf₁
    · exact key _ _ hef (by rw [add_comm]; exact hsum) hf₁
    · exact absurd rfl hef
  · obtain ⟨v, hv⟩ := star_of_three_nonzero hsum hg h3
    refine ⟨v, fun e => ?_⟩
    rw [← hv e, ← hiff e]
    exact (pow_ne_zero_iff two_ne_zero).symm

/-- **No tangential divisor at shape infinity carries a pole of a complementary potential**
(Section 4.6, `sec:d2-forced-tangency`), conditional on the local exclusions.

`r` are the signed distances, `N < 0` their minimal order (so `-N` is the maximal pole order).
`hcurve`: the projective distance image is a curve (a ratio of leading coefficients varies along the
divisor). `hStar` is the exclusion of three maximal poles (Sections 4.9-4.10; they form a star by
`infinite_shape_cases`); `hFourAdj` the exclusion of four maximal poles with two adjacent zeros
(Section 4.8). Neither is proved in this file. Section 4.7 (four maximal poles, complementary zeros)
is not needed: that pattern gives no pole by `no_pole_of_others_regular`. -/
theorem no_complementary_pole_infinite (FB : TangentFlowBox C F X) (r : Fin 6 → L)
    (hr0 : ∀ e, r e ≠ 0) (U : C) (hU : ∑ e, (r e)⁻¹ = algebraMap C L U)
    (I₀ : C) (hI : ∑ e, r e ^ 2 = algebraMap C L I₀)
    (hgram : gramExpr (fun e => r e ^ 2) = 0)
    (N : ℤ) (hN : N < 0) (hmin : ∀ e, N ≤ (FB.emb (r e)).order)
    (hcurve : ∃ e f, (FB.emb (r f)).coeff N ≠ 0 ∧
      FB.d ((FB.emb (r e)).coeff N / (FB.emb (r f)).coeff N) ≠ 0)
    (hStar : (∃ v : Fin 4, ∀ e, (FB.emb (r e)).order = N ↔
      (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) → False)
    (hFourAdj : ∀ f g : Fin 6, f ≠ g → f ≠ compEdge g → 0 < (FB.emb (r f)).order →
      0 < (FB.emb (r g)).order → (∀ e, e ≠ f → e ≠ g → (FB.emb (r e)).order = N) → False)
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
  -- positive order of the two vanishing distances
  have hpos : ∀ x : Fin 6, (FB.emb (r x)⁻¹).orderTop < 0 → 0 < (FB.emb (r x)).order := by
    intro x hx
    have hne : FB.emb (r x) ≠ 0 := (_root_.map_ne_zero FB.emb).mpr (hr0 x)
    rw [map_inv₀, ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hne),
      (order_inv_laurent hne).1] at hx
    have : -(FB.emb (r x)).order < 0 := by exact_mod_cast hx
    omega
  have hf0 := hpos f hfz
  have hg0 := hpos g hgz
  rcases infinite_shape_cases FB r hr0 I₀ hI hgram N hN hmin hcurve with hs | h4
  · exact hStar hs
  · refine hFourAdj f g hfg hfgc hf0 hg0 fun x hxf hxg => ?_
    have := mask_four (m := fun e => decide ((FB.emb (r e)).order = N)) hfg
      (decide_eq_false (by omega)) (decide_eq_false (by omega)) h4 x hxf hxg
    exact of_decide_eq_true this

end Main

end DimTwoTangent
end Saari.EqualMass
