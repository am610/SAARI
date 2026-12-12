import Saari.EqualMassDimTwo.TangentPoint
import Saari.EqualMassDimTwo.TangentInertialBox

/-!
# Equal-Mass (`no_dim_two`): formal branches at a point of the flow box (`0 sorry`)

The integration lemma behind the continuation statements of `saari_equal_mass.tex` Section 4.2
("the divided coefficients continue holomorphically to the point"), in purely algebraic form and
for an ABSTRACT coefficient field `P : FlowCoeff C F` (`C` algebraically closed of characteristic
zero).

A *branch at `ξ = x₀`* is the graph `G ⊆ F × C((t))` of a partial differential embedding: a subring
of the product on which the two projections vanish simultaneously, stable under
`(d, d/dt)`, containing the constants and `(ξ, x₀ + t)`.  A Zorn-maximal branch `M` is
* closed under inverses (`IsBranch.inv_mem`),
* closed under integration (`IsBranch.integral_mem`): if `(d q, y) ∈ M` and `g' = y` then
  `(q, g + c) ∈ M` for a constant `c` (an algebraic primitive over a differential field already lies
  in the field up to a constant, a transcendental one can be adjoined),
* closed under square roots (`IsBranch.sqrt_mem`).

`RegRing P x₀` packages the resulting ring `O` of elements that are holomorphic at the point on the
chosen branch: a subring of `F` containing `C[ξ]`, stable under `d`, closed under primitives
(`integ`), under inverses of polynomials not vanishing at `x₀` (`poly_inv`) and under square roots
of units (`sqrt`), together with a `FlowPoint P x₀` whose valuation ring contains `O`.

Main statement: `exists_regRing : Nonempty (RegRing P x₀)`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial Finset

/-! ## Derivations and polynomial evaluation -/

section DEval

variable {R Ω : Type*} [CommRing R] [CommRing Ω]

/-- A derivation given as a bare function (the two derivations used below, `P.d` on the
coefficient field and `d/dt` on `C((t))`, carry different module instances). -/
structure IsDer (D : Ω → Ω) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = a * D b + b * D a

namespace IsDer

variable {D : Ω → Ω} (hD : IsDer D)
include hD

theorem zero : D 0 = 0 := by
  have := hD.add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem one : D 1 = 0 := by
  have := hD.mul 1 1
  rw [mul_one, one_mul] at this
  exact left_eq_add.mp this

theorem natCast (n : ℕ) : D (n : Ω) = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact hD.zero
  | succ n ih => rw [Nat.cast_succ, hD.add, ih, hD.one, add_zero]

theorem pow (a : Ω) (n : ℕ) : D (a ^ n) = (n : Ω) * a ^ (n - 1) * D a := by
  induction n with
  | zero => rw [pow_zero, hD.one, Nat.cast_zero, zero_mul, zero_mul]
  | succ n ih =>
    rw [pow_succ, hD.mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ω) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hD.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hD.add, ih]

end IsDer

theorem isDer_derivation {A : Type*} [CommRing A] [Algebra A Ω] (D : Derivation A Ω Ω) :
    IsDer (fun x => D x) :=
  ⟨fun a b => map_add D a b, fun a b => D.leibniz a b⟩

/-- `D (p(q)) = p^δ(q) + p'(q) D q` for a derivation `D` extending `δ` along `φ`. -/
theorem D_eval₂ {D : Ω → Ω} (hD : IsDer D) (φ : R →+* Ω) (δ : R → R)
    (hδ : ∀ r, D (φ r) = φ (δ r))
    (p : R[X]) (m : ℕ) (hm : p.natDegree ≤ m) (q : Ω) :
    D (eval₂ φ q p) = eval₂ φ q (∑ i ∈ range (m + 1), C (δ (p.coeff i)) * X ^ i) +
      eval₂ φ q (derivative p) * D q := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → R, c = fun i => p.coeff i := ⟨_, rfl⟩
  have hp : p = ∑ i ∈ range (m + 1), monomial i (c i) := by
    rw [hc]; exact as_sum_range' p (m + 1) (by omega)
  have e1 : (∑ i ∈ range (m + 1), C (δ (p.coeff i)) * X ^ i) =
      ∑ i ∈ range (m + 1), C (δ (c i)) * X ^ i := by rw [hc]
  rw [e1, hp]
  simp only [eval₂_finsetSum, derivative_sum, derivative_monomial, eval₂_monomial, eval₂_mul,
    eval₂_C, eval₂_X_pow, Finset.sum_mul]
  rw [hD.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hD.mul, hD.pow, hδ, map_mul, map_natCast]
  ring

/-- **An algebraic primitive lies in the field up to a constant.** `R` is a field-like ring
(`hinv`) embedded in `Ω` by `φ`, stable under the derivation; `q` is a root of a nonzero polynomial
over `R` and `D q = φ f`. Then `D (n q + φ a) = 0` for some `a : R`, `n ≠ 0`. -/
theorem alg_integral [Nontrivial Ω] {D : Ω → Ω} (hD : IsDer D) (φ : R →+* Ω)
    (hφ : Function.Injective φ) (hinv : ∀ a : R, a ≠ 0 → ∃ b, b * a = 1) (δ : R → R)
    (hδ : ∀ r, D (φ r) = φ (δ r)) (q : Ω) (f : R) (hq : D q = φ f)
    (h : ∃ p : R[X], p ≠ 0 ∧ eval₂ φ q p = 0) :
    ∃ (a : R) (n : ℕ), n ≠ 0 ∧ D ((n : Ω) * q + φ a) = 0 := by
  classical
  have hex : ∃ n, ∃ p : R[X], p ≠ 0 ∧ eval₂ φ q p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, h1, h2⟩ := h; exact ⟨_, p, h1, h2, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨p0, hp0, hr0, hd0⟩ := Nat.find_spec hex
  rw [← hn] at hd0
  have hmin : ∀ p : R[X], p ≠ 0 → eval₂ φ q p = 0 → n ≤ p.natDegree := fun p h1 h2 => by
    rw [hn]; exact Nat.find_min' hex ⟨p, h1, h2, rfl⟩
  have hlc : p0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  obtain ⟨b, hb⟩ := hinv _ hlc
  obtain ⟨p, hpdef⟩ : ∃ p, p = C b * p0 := ⟨_, rfl⟩
  have hcn : p.coeff n = 1 := by rw [hpdef, coeff_C_mul, ← hd0, coeff_natDegree, hb]
  have hpdeg : p.natDegree ≤ n := by rw [hpdef, ← hd0]; exact natDegree_C_mul_le _ _
  have hroot : eval₂ φ q p = 0 := by rw [hpdef, eval₂_mul, hr0, mul_zero]
  have hδ1 : δ 1 = 0 := hφ (by rw [← hδ, map_one, hD.one, map_zero])
  have hn0 : n ≠ 0 := by
    intro h0
    have e : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
    rw [← h0, hcn] at e
    rw [e, eval₂_C, map_one] at hroot
    exact one_ne_zero hroot
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ∑ i ∈ range (n + 1), C (δ (p.coeff i)) * X ^ i +
      derivative p * C f := ⟨_, rfl⟩
  have hQroot : eval₂ φ q Q = 0 := by
    have e := D_eval₂ hD φ δ hδ p n hpdeg q
    rw [hroot, hD.zero, hq] at e
    rw [hQdef, eval₂_add, eval₂_mul, eval₂_C]; exact e.symm
  have hQcoeff : ∀ j, Q.coeff j = (if j < n + 1 then δ (p.coeff j) else 0) +
      p.coeff (j + 1) * ((j : R) + 1) * f := by
    intro j
    rw [hQdef, coeff_add, coeff_mul_C, coeff_derivative, finsetSum_coeff]
    congr 1
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hQ0 : Q = 0 := by
    by_contra hne
    have h1 := hmin Q hne hQroot
    have h2 : Q.natDegree ≤ n - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      rw [hQcoeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < N + 1), zero_mul,
        zero_mul, add_zero]
      by_cases hNn : N < n + 1
      · have : N = n := by omega
        simp only [hNn, ↓reduceIte]; rw [this, hcn, hδ1]
      · simp only [hNn, ↓reduceIte]
    omega
  have hc := hQcoeff (n - 1)
  have e1 : n - 1 + 1 = n := by omega
  have e2 : ((n - 1 : ℕ) : R) + 1 = (n : R) := by
    have := congrArg (Nat.cast (R := R)) e1
    push_cast at this; exact this
  have e3 : n - 1 < n + 1 := by omega
  simp only [e3, ↓reduceIte] at hc
  rw [hQ0, coeff_zero, e1, hcn, one_mul, e2] at hc
  refine ⟨p.coeff (n - 1), n, hn0, ?_⟩
  rw [hD.add, hD.mul, hδ, hq, hD.natCast, mul_zero, add_zero]
  have := congrArg φ hc
  rw [map_zero, map_add, map_mul, map_natCast] at this
  rw [add_comm]; exact this.symm

end DEval

/-! ## Branches -/

section Branch

open HahnSeries DimTwoFlowBox

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]


omit [CharZero C] in
theorem isDer_laurent : IsDer (fun x : LaurentSeries C => laurentDeriv C x) :=
  ⟨fun a b => map_add (laurentDeriv C) a b, fun a b => (laurentDeriv C).leibniz a b⟩

/-- the image `x₀ + t` of `ξ`. -/
noncomputable def brX (x₀ : C) : LaurentSeries C := HahnSeries.C x₀ + HahnSeries.single 1 1

/-- **Branch at `ξ = x₀`**: the graph of a partial differential embedding of `F` into `C((t))`. -/
structure IsBranch (P : FlowCoeff C F) (x₀ : C) (G : Subring (F × LaurentSeries C)) : Prop where
  zero_iff : ∀ p ∈ G, p.1 = 0 ↔ p.2 = 0
  diff : ∀ p ∈ G, (P.d p.1, laurentDeriv C p.2) ∈ G
  const : ∀ c : C, (algebraMap C F c, HahnSeries.C c) ∈ G
  xi : (P.ξ, brX x₀) ∈ G

namespace IsBranch

variable {P : FlowCoeff C F} {x₀ : C} {G : Subring (F × LaurentSeries C)}

omit [CharZero C] in
theorem snd_eq (hG : IsBranch P x₀ G) {x : F} {y y' : LaurentSeries C} (h : (x, y) ∈ G)
    (h' : (x, y') ∈ G) : y = y' := by
  have := G.sub_mem h h'
  rw [Prod.mk_sub_mk, sub_self] at this
  exact sub_eq_zero.mp ((hG.zero_iff _ this).mp rfl)

omit [CharZero C] in
theorem fst_eq (hG : IsBranch P x₀ G) {x x' : F} {y : LaurentSeries C} (h : (x, y) ∈ G)
    (h' : (x', y) ∈ G) : x = x' := by
  have := G.sub_mem h h'
  rw [Prod.mk_sub_mk, sub_self] at this
  exact sub_eq_zero.mp ((hG.zero_iff _ this).mpr rfl)

/-- first projection of the graph. -/
noncomputable def φ₁ (G : Subring (F × LaurentSeries C)) : ↥G →+* F :=
  (RingHom.fst F (LaurentSeries C)).comp G.subtype

/-- second projection of the graph. -/
noncomputable def φ₂ (G : Subring (F × LaurentSeries C)) : ↥G →+* LaurentSeries C :=
  (RingHom.snd F (LaurentSeries C)).comp G.subtype

omit [Algebra C F] in
omit [CharZero C] in
theorem eval₂_pair (q : F) (g : LaurentSeries C) (p : (↥G)[X]) :
    eval₂ G.subtype (q, g) p = (eval₂ (φ₁ G) q p, eval₂ (φ₂ G) g p) := by
  refine Prod.ext ?_ ?_
  · exact hom_eval₂ p G.subtype (RingHom.fst F (LaurentSeries C)) (q, g)
  · exact hom_eval₂ p G.subtype (RingHom.snd F (LaurentSeries C)) (q, g)

/-- the derivation on the graph. -/
noncomputable def δ (hG : IsBranch P x₀ G) (r : ↥G) : ↥G := ⟨(P.d r.1.1, laurentDeriv C r.1.2), hG.diff r.1 r.2⟩

omit [CharZero C] in
/-- **Adjoining one element to a branch.** -/
theorem adjoin (hG : IsBranch P x₀ G) (q : F) (g : LaurentSeries C) (S : (↥G)[X])
    (hS1 : P.d q = eval₂ (φ₁ G) q S) (hS2 : laurentDeriv C g = eval₂ (φ₂ G) g S)
    (hz : ∀ p : (↥G)[X], eval₂ (φ₁ G) q p = 0 ↔ eval₂ (φ₂ G) g p = 0) :
    IsBranch P x₀ (eval₂RingHom G.subtype (q, g)).range ∧
      G ≤ (eval₂RingHom G.subtype (q, g)).range ∧
      (q, g) ∈ (eval₂RingHom G.subtype (q, g)).range := by
  have hle : G ≤ (eval₂RingHom G.subtype (q, g)).range := fun x hx =>
    ⟨Polynomial.C ⟨x, hx⟩, by rw [coe_eval₂RingHom, eval₂_C]; rfl⟩
  refine ⟨⟨?_, ?_, fun c => hle (hG.const c), hle hG.xi⟩, hle,
    ⟨Polynomial.X, by rw [coe_eval₂RingHom, eval₂_X]⟩⟩
  · rintro _ ⟨p, rfl⟩
    rw [coe_eval₂RingHom, eval₂_pair]
    exact hz p
  · rintro _ ⟨p, rfl⟩
    rw [coe_eval₂RingHom, eval₂_pair]
    have e1 := D_eval₂ (isDer_derivation P.d) (φ₁ G) hG.δ (fun r => rfl) p p.natDegree le_rfl q
    have e2 := D_eval₂ isDer_laurent (φ₂ G) hG.δ (fun r => rfl) p p.natDegree le_rfl g
    refine ⟨∑ i ∈ range (p.natDegree + 1), Polynomial.C (hG.δ (p.coeff i)) * X ^ i +
      derivative p * S, ?_⟩
    rw [coe_eval₂RingHom, eval₂_pair]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [e1, hS1, eval₂_add, eval₂_mul]
    · dsimp only
      rw [e2, hS2, eval₂_add, eval₂_mul]

end IsBranch

/-! ### The base branch and maximal branches -/

theorem laurentDeriv_brX (x₀ : C) : laurentDeriv C (brX x₀) = 1 := by
  have h0 : laurentDeriv C (HahnSeries.C x₀) = 0 :=
    (laurentDeriv_eq_zero_iff C _).mpr ⟨x₀, rfl⟩
  rw [brX, map_add, h0, zero_add, laurentDeriv_X]

theorem exists_branch (P : FlowCoeff C F) (x₀ : C) :
    ∃ G : Subring (F × LaurentSeries C), IsBranch P x₀ G := by
  let f : C[X] →+* F × LaurentSeries C :=
    RingHom.prod (aeval (R := C) P.ξ).toRingHom (aeval (R := C) (brX x₀)).toRingHom
  have hf : ∀ p : C[X], f p = (aeval P.ξ p, aeval (brX x₀) p) := fun p => rfl
  have htr : Function.Injective (aeval (R := C) (brX x₀)) := by
    have h1 : (laurentFlowCoeff C).d (brX x₀) ≠ 0 := by
      rw [laurentFlowCoeff_d, laurentDeriv_brX]; exact one_ne_zero
    exact transcendental_iff_injective.mp (transcendental_of_derivation_ne_zero _ h1)
  refine ⟨f.range, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    rw [hf]
    constructor
    · intro h
      have h' : aeval P.ξ p = 0 := h
      have : p = 0 := P.aeval_xi_injective (by rw [h', map_zero])
      show aeval (brX x₀) p = 0
      rw [this, map_zero]
    · intro h
      have h' : aeval (brX x₀) p = 0 := h
      have : p = 0 := htr (by rw [h', map_zero])
      show aeval P.ξ p = 0
      rw [this, map_zero]
  · rintro _ ⟨p, rfl⟩
    refine ⟨derivative p, ?_⟩
    rw [hf, hf]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [P.d_aeval]
    · dsimp only
      have e := D_eval₂ isDer_laurent (algebraMap C (LaurentSeries C))
        (fun _ => 0) (fun r => by
          rw [algebraMap_laurent, map_zero]
          exact (laurentDeriv_eq_zero_iff C _).mpr ⟨r, rfl⟩) p p.natDegree le_rfl (brX x₀)
      rw [aeval_def, aeval_def, e, laurentDeriv_brX, mul_one]
      simp

  · intro c
    exact ⟨Polynomial.C c, by rw [hf, aeval_C, aeval_C, algebraMap_laurent]⟩

  · exact ⟨X, by rw [hf, aeval_X, aeval_X]⟩

omit [CharZero C] in
theorem isBranch_sSup {P : FlowCoeff C F} {x₀ : C} {c : Set (Subring (F × LaurentSeries C))}
    (hcs : ∀ G ∈ c, IsBranch P x₀ G) (hc : IsChain (· ≤ ·) c) {G₀ : Subring (F × LaurentSeries C)}
    (h0 : G₀ ∈ c) : IsBranch P x₀ (sSup c) := by
  have hmem : ∀ {x : F × LaurentSeries C}, x ∈ sSup c ↔ ∃ s ∈ c, x ∈ s :=
    Subring.mem_sSup_of_directedOn ⟨G₀, h0⟩ hc.directedOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hs, hps⟩ := hmem.mp hp
    exact (hcs s hs).zero_iff p hps
  · intro p hp
    obtain ⟨s, hs, hps⟩ := hmem.mp hp
    exact hmem.mpr ⟨s, hs, (hcs s hs).diff p hps⟩
  · intro a
    exact hmem.mpr ⟨G₀, h0, (hcs G₀ h0).const a⟩
  · exact hmem.mpr ⟨G₀, h0, (hcs G₀ h0).xi⟩

theorem exists_maximal_branch (P : FlowCoeff C F) (x₀ : C) :
    ∃ M : Subring (F × LaurentSeries C), Maximal (IsBranch P x₀) M := by
  obtain ⟨G₀, hG₀⟩ := exists_branch P x₀
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {G | IsBranch P x₀ G}
    (fun c hcs hc y hy => ⟨sSup c, isBranch_sSup hcs hc hy, fun z hz => le_sSup hz⟩) G₀ hG₀
  exact ⟨M, hM⟩

end Branch

/-! ## Maximal branches -/

section Maximal

open HahnSeries DimTwoFlowBox

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {x₀ : C}

theorem IsDer.div {K : Type*} [Field K] {D : K → K} (hD : IsDer D) (a : K) {b : K} (hb : b ≠ 0) :
    D (a / b) = (b * D a - a * D b) / (b * b) := by
  have h := hD.mul (a / b) b
  have hab : a / b * b = a := div_mul_cancel₀ a hb
  rw [hab] at h
  rw [eq_div_iff (mul_ne_zero hb hb)]
  linear_combination (-b) * h - D b * hab

/-- the fraction closure of a branch. -/
def fracRing (G : Subring (F × LaurentSeries C)) (hG : IsBranch P x₀ G) :
    Subring (F × LaurentSeries C) where
  carrier := {x | ∃ a ∈ G, ∃ b ∈ G, b.1 ≠ 0 ∧ x = (a.1 / b.1, a.2 / b.2)}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    refine ⟨a * a', G.mul_mem ha ha', b * b', G.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_⟩
    exact Prod.ext (div_mul_div_comm _ _ _ _) (div_mul_div_comm _ _ _ _)
  one_mem' := ⟨1, G.one_mem, 1, G.one_mem, one_ne_zero, Prod.ext (div_one _).symm (div_one _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    have h2 : b.2 ≠ 0 := fun h => hb0 ((hG.zero_iff b hb).mpr h)
    have h2' : b'.2 ≠ 0 := fun h => hb0' ((hG.zero_iff b' hb').mpr h)
    refine ⟨a * b' + b * a', G.add_mem (G.mul_mem ha hb') (G.mul_mem hb ha'), b * b',
      G.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_⟩
    exact Prod.ext (div_add_div _ _ hb0 hb0') (div_add_div _ _ h2 h2')
  zero_mem' := ⟨0, G.zero_mem, 1, G.one_mem, one_ne_zero, Prod.ext (div_one _).symm (div_one _).symm⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    exact ⟨-a, G.neg_mem ha, b, hb, hb0, Prod.ext (neg_div _ _).symm (neg_div _ _).symm⟩

omit [CharZero C] in
theorem le_fracRing (G : Subring (F × LaurentSeries C)) (hG : IsBranch P x₀ G) :
    G ≤ fracRing G hG := fun x hx =>
  ⟨x, hx, 1, G.one_mem, one_ne_zero, Prod.ext (div_one _).symm (div_one _).symm⟩

omit [CharZero C] in
theorem isBranch_fracRing (G : Subring (F × LaurentSeries C)) (hG : IsBranch P x₀ G) :
    IsBranch P x₀ (fracRing G hG) := by
  refine ⟨?_, ?_, fun c => le_fracRing G hG (hG.const c), le_fracRing G hG hG.xi⟩
  · rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    have h2 : b.2 ≠ 0 := fun h => hb0 ((hG.zero_iff b hb).mpr h)
    dsimp only
    rw [div_eq_zero_iff, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl ((hG.zero_iff a ha).mp h)
      · exact absurd h hb0
    · rintro (h | h)
      · exact Or.inl ((hG.zero_iff a ha).mpr h)
      · exact absurd h h2
  · rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    have h2 : b.2 ≠ 0 := fun h => hb0 ((hG.zero_iff b hb).mpr h)
    refine ⟨b * (P.d a.1, laurentDeriv C a.2) - a * (P.d b.1, laurentDeriv C b.2),
      G.sub_mem (G.mul_mem hb (hG.diff a ha)) (G.mul_mem ha (hG.diff b hb)), b * b,
      G.mul_mem hb hb, mul_ne_zero hb0 hb0, ?_⟩
    exact Prod.ext ((isDer_derivation P.d).div a.1 hb0) (isDer_laurent.div a.2 h2)

variable {M : Subring (F × LaurentSeries C)}

omit [CharZero C] in
/-- a maximal branch is closed under inverses. -/
theorem inv_mem_of_maximal (hM : Maximal (IsBranch P x₀) M) {p : F × LaurentSeries C}
    (hp : p ∈ M) (h0 : p.1 ≠ 0) : (p.1⁻¹, p.2⁻¹) ∈ M :=
  hM.le_of_ge (isBranch_fracRing M hM.prop) (le_fracRing M hM.prop)
    ⟨1, M.one_mem, p, hp, h0, Prod.ext (one_div _).symm (one_div _).symm⟩

omit [CharZero C] in
theorem div_mem_of_maximal (hM : Maximal (IsBranch P x₀) M) {a b : F × LaurentSeries C}
    (ha : a ∈ M) (hb : b ∈ M) (h0 : b.1 ≠ 0) : (a.1 / b.1, a.2 / b.2) ∈ M := by
  have := M.mul_mem ha (inv_mem_of_maximal hM hb h0)
  rwa [show a * (b.1⁻¹, b.2⁻¹) = (a.1 / b.1, a.2 / b.2) from
    Prod.ext (div_eq_mul_inv _ _).symm (div_eq_mul_inv _ _).symm] at this

private lemma mem_of_const (hM : Maximal (IsBranch P x₀) M) {q : F} {a : F × LaurentSeries C}
    (ha : a ∈ M) {n : ℕ} (hn : n ≠ 0) (h : P.d ((n : F) * q + a.1) = 0) :
    ∃ y₁, (q, y₁) ∈ M := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨c, hc⟩ := P.const _ h
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmem := M.mul_mem (hM.prop.const ((n : C)⁻¹)) (M.sub_mem (hM.prop.const c) ha)
  have e : algebraMap C F ((n : C)⁻¹) * (algebraMap C F c - a.1) = q := by
    rw [hc, map_inv₀, map_natCast]
    field_simp
    ring
  exact ⟨_, by
    have h2 : (algebraMap C F ((n : C)⁻¹), HahnSeries.C ((n : C)⁻¹)) *
        ((algebraMap C F c, HahnSeries.C c) - a) =
        (q, HahnSeries.C ((n : C)⁻¹) * (HahnSeries.C c - a.2)) := Prod.ext e rfl
    rw [h2] at hmem; exact hmem⟩

/-- **A maximal branch is closed under integration.** -/
theorem integral_mem_of_maximal (hM : Maximal (IsBranch P x₀) M) {q : F}
    {y g : LaurentSeries C} (hq : (P.d q, y) ∈ M) (hg : laurentDeriv C g = y) :
    ∃ c : C, (q, g + HahnSeries.C c) ∈ M := by
  have hB := hM.prop
  have fin : ∀ y₁, (q, y₁) ∈ M → ∃ c : C, (q, g + HahnSeries.C c) ∈ M := by
    intro y₁ h1
    have h2 := hB.diff _ h1
    have h3 : laurentDeriv C y₁ = y := hB.snd_eq h2 hq
    have h4 : laurentDeriv C (y₁ - g) = 0 := by rw [map_sub, h3, hg, sub_self]
    obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff C _).mp h4
    exact ⟨c, by rw [← hc, add_sub_cancel]; exact h1⟩
  have hφ₁ : Function.Injective (IsBranch.φ₁ M) := (injective_iff_map_eq_zero _).mpr fun a ha =>
    Subtype.ext (Prod.ext ha ((hB.zero_iff a.1 a.2).mp ha))
  have hφ₂ : Function.Injective (IsBranch.φ₂ M) := (injective_iff_map_eq_zero _).mpr fun a ha =>
    Subtype.ext (Prod.ext ((hB.zero_iff a.1 a.2).mpr ha) ha)
  have hinv : ∀ a : ↥M, a ≠ 0 → ∃ b, b * a = 1 := by
    intro a ha
    have h1 : a.1.1 ≠ 0 := fun h => ha (hφ₁ (by rw [map_zero]; exact h))
    have h2 : a.1.2 ≠ 0 := fun h => h1 ((hB.zero_iff a.1 a.2).mpr h)
    exact ⟨⟨_, inv_mem_of_maximal hM a.2 h1⟩,
      Subtype.ext (Prod.ext (inv_mul_cancel₀ h1) (inv_mul_cancel₀ h2))⟩
  by_cases hF : ∃ p : (↥M)[X], p ≠ 0 ∧ eval₂ (IsBranch.φ₁ M) q p = 0
  · obtain ⟨a, n, hn, h⟩ := alg_integral (isDer_derivation P.d) (IsBranch.φ₁ M) hφ₁ hinv hB.δ
      (fun r => rfl) q ⟨_, hq⟩ rfl hF
    obtain ⟨y₁, h1⟩ := mem_of_const hM a.2 hn h
    exact fin y₁ h1
  · by_cases hE : ∃ p : (↥M)[X], p ≠ 0 ∧ eval₂ (IsBranch.φ₂ M) g p = 0
    · obtain ⟨a, n, hn, h⟩ := alg_integral isDer_laurent (IsBranch.φ₂ M) hφ₂ hinv hB.δ
        (fun r => rfl) g ⟨_, hq⟩ hg hE
      have he : (n : F × LaurentSeries C) * (P.d q, y) +
          (P.d a.1.1, laurentDeriv C a.1.2) ∈ M :=
        M.add_mem (M.mul_mem (natCast_mem M n) hq) (hB.diff _ a.2)
      have h2 : ((n : F × LaurentSeries C) * (P.d q, y) +
          (P.d a.1.1, laurentDeriv C a.1.2)).2 = 0 := by
        have h' : laurentDeriv C ((n : LaurentSeries C) * g + a.1.2) = 0 := h
        rw [isDer_laurent.add, isDer_laurent.mul, isDer_laurent.natCast, mul_zero, add_zero,
          hg] at h'
        exact h'
      have h1 := (hB.zero_iff _ he).mpr h2
      have h3 : P.d ((n : F) * q + a.1.1) = 0 := by
        rw [(isDer_derivation P.d).add, (isDer_derivation P.d).mul,
          (isDer_derivation P.d).natCast, mul_zero, add_zero]
        exact h1
      obtain ⟨y₁, h4⟩ := mem_of_const hM a.2 hn h3
      exact fin y₁ h4
    · push Not at hF hE
      have hz : ∀ p : (↥M)[X], eval₂ (IsBranch.φ₁ M) q p = 0 ↔
          eval₂ (IsBranch.φ₂ M) g p = 0 := fun p => by
        constructor
        · intro h; by_contra h'
          exact hF p (fun h0 => h' (by rw [h0, eval₂_zero])) h
        · intro h; by_contra h'
          exact hE p (fun h0 => h' (by rw [h0, eval₂_zero])) h
      obtain ⟨hbr, hle, hmem⟩ := hB.adjoin q g (Polynomial.C ⟨_, hq⟩)
        (by rw [eval₂_C]; rfl) (by rw [eval₂_C]; exact hg) hz
      exact ⟨0, by rw [map_zero, add_zero]; exact hM.le_of_ge hbr hle hmem⟩

private lemma sqrt_logder {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x : K} (hx : x ≠ 0) (d : K) :
    d = (x ^ 2 + x ^ 2)⁻¹ * (((2 : ℕ) : K) * x ^ (2 - 1) * d) * x := by
  have h3 : x ^ 2 + x ^ 2 ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero h2 (pow_ne_zero 2 hx)
  have e : (x ^ 2 + x ^ 2)⁻¹ * (((2 : ℕ) : K) * x ^ (2 - 1) * d) * x =
      (x ^ 2 + x ^ 2)⁻¹ * (x ^ 2 + x ^ 2) * d := by
    norm_num; ring
  rw [e, inv_mul_cancel₀ h3, one_mul]

/-- **A maximal branch is closed under square roots.** -/
theorem sqrt_mem_of_maximal (hM : Maximal (IsBranch P x₀) M) {ρ : F} {y g : LaurentSeries C}
    (hρ : (ρ ^ 2, y) ∈ M) (hρ0 : ρ ≠ 0) (hg : g ^ 2 = y) : (ρ, g) ∈ M ∨ (ρ, -g) ∈ M := by
  have hB := hM.prop
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have : CharZero (LaurentSeries C) :=
    charZero_of_injective_algebraMap (algebraMap C (LaurentSeries C)).injective
  have hsq : ∀ y₁, (ρ, y₁) ∈ M → (ρ, g) ∈ M ∨ (ρ, -g) ∈ M := by
    intro y₁ h1
    have h2 : (ρ ^ 2, y₁ ^ 2) ∈ M := M.pow_mem h1 2
    have h3 : y₁ ^ 2 = g ^ 2 := by rw [hg]; exact hB.snd_eq h2 hρ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
    · left; rw [← h]; exact h1
    · right; rw [← h]; exact h1
  by_cases h : ∃ y₁, (ρ, y₁) ∈ M
  · obtain ⟨y₁, h1⟩ := h; exact hsq y₁ h1
  · exfalso; apply h
    have hy0 : y ≠ 0 := fun h0 => pow_ne_zero 2 hρ0 ((hB.zero_iff _ hρ).mpr h0)
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hg]; exact zero_pow two_ne_zero)
    have h2a : (ρ ^ 2 + ρ ^ 2, y + y) ∈ M := M.add_mem hρ hρ
    have hne : ρ ^ 2 + ρ ^ 2 ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hρ0)
    have hi := inv_mem_of_maximal hM h2a hne
    obtain ⟨a, ha⟩ : ∃ a : ↥M, a = ⟨_, hρ⟩ := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ↥M, e = ⟨_, M.mul_mem hi (hB.diff _ hρ)⟩ := ⟨_, rfl⟩
    have hS1 : P.d ρ = eval₂ (IsBranch.φ₁ M) ρ (Polynomial.C e * X) := by
      rw [eval₂_mul, eval₂_C, eval₂_X, he]
      show P.d ρ = (ρ ^ 2 + ρ ^ 2)⁻¹ * P.d (ρ ^ 2) * ρ
      rw [(isDer_derivation P.d).pow]
      exact sqrt_logder two_ne_zero hρ0 _
    have hS2 : laurentDeriv C g = eval₂ (IsBranch.φ₂ M) g (Polynomial.C e * X) := by
      rw [eval₂_mul, eval₂_C, eval₂_X, he]
      show laurentDeriv C g = (y + y)⁻¹ * laurentDeriv C y * g
      rw [← hg, isDer_laurent.pow]
      exact sqrt_logder two_ne_zero hg0 _
    have hm : (X ^ 2 - Polynomial.C a : (↥M)[X]).Monic := monic_X_pow_sub_C a (by norm_num)
    have hroot1 : eval₂ (IsBranch.φ₁ M) ρ (X ^ 2 - Polynomial.C a) = 0 := by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ha]; exact sub_self _
    have hroot2 : eval₂ (IsBranch.φ₂ M) g (X ^ 2 - Polynomial.C a) = 0 := by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ha]
      show g ^ 2 - y = 0
      rw [hg, sub_self]
    have hred : ∀ p : (↥M)[X], ∃ u v : ↥M,
        eval₂ (IsBranch.φ₁ M) ρ p = v.1.1 * ρ + u.1.1 ∧
        eval₂ (IsBranch.φ₂ M) g p = v.1.2 * g + u.1.2 := by
      intro p
      have hdeg : (p %ₘ (X ^ 2 - Polynomial.C a)).natDegree ≤ 1 := by
        have h1 : (X ^ 2 - Polynomial.C a : (↥M)[X]) ≠ 1 := fun h1 => by
          have := congrArg natDegree h1
          rw [natDegree_X_pow_sub_C, natDegree_one] at this
          omega
        have := natDegree_modByMonic_lt p hm h1
        rw [natDegree_X_pow_sub_C] at this; omega
      have hr := eq_X_add_C_of_natDegree_le_one hdeg
      have hp := modByMonic_add_div p (q := X ^ 2 - Polynomial.C a)
      refine ⟨(p %ₘ (X ^ 2 - Polynomial.C a)).coeff 0, (p %ₘ (X ^ 2 - Polynomial.C a)).coeff 1,
        ?_, ?_⟩
      · have e1 : eval₂ (IsBranch.φ₁ M) ρ p =
            eval₂ (IsBranch.φ₁ M) ρ (p %ₘ (X ^ 2 - Polynomial.C a)) := by
          conv_lhs => rw [← hp]
          rw [eval₂_add, eval₂_mul, hroot1, zero_mul, add_zero]
        rw [e1]
        conv_lhs => rw [hr]
        rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]; rfl
      · have e1 : eval₂ (IsBranch.φ₂ M) g p =
            eval₂ (IsBranch.φ₂ M) g (p %ₘ (X ^ 2 - Polynomial.C a)) := by
          conv_lhs => rw [← hp]
          rw [eval₂_add, eval₂_mul, hroot2, zero_mul, add_zero]
        rw [e1]
        conv_lhs => rw [hr]
        rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]; rfl
    have hz : ∀ p : (↥M)[X], eval₂ (IsBranch.φ₁ M) ρ p = 0 ↔
        eval₂ (IsBranch.φ₂ M) g p = 0 := by
      intro p
      obtain ⟨u, v, e1, e2⟩ := hred p
      rw [e1, e2]
      constructor
      · intro h0
        by_cases hv : v.1.1 = 0
        · have hv2 := (hB.zero_iff _ v.2).mp hv
          rw [hv, zero_mul, zero_add] at h0
          rw [hv2, zero_mul, zero_add]; exact (hB.zero_iff _ u.2).mp h0
        · exfalso; apply h
          have hd := div_mem_of_maximal hM (M.neg_mem u.2) v.2 hv
          have hρe : ρ = (-u.1).1 / v.1.1 := by
            rw [eq_div_iff hv]
            show ρ * v.1.1 = -u.1.1
            linear_combination h0
          exact ⟨_, by rw [hρe]; exact hd⟩
      · intro h0
        by_cases hv : v.1.2 = 0
        · have hv1 := (hB.zero_iff _ v.2).mpr hv
          rw [hv, zero_mul, zero_add] at h0
          rw [hv1, zero_mul, zero_add]; exact (hB.zero_iff _ u.2).mpr h0
        · exfalso; apply h
          have hv1 : v.1.1 ≠ 0 := fun h' => hv ((hB.zero_iff _ v.2).mp h')
          have hd := div_mem_of_maximal hM (M.neg_mem u.2) v.2 hv1
          have hge : (-u.1).2 / v.1.2 = g := by
            rw [div_eq_iff hv]
            show -u.1.2 = g * v.1.2
            linear_combination -h0
          rw [hge] at hd
          have h2 : (((-u.1).1 / v.1.1) ^ 2, g ^ 2) ∈ M := M.pow_mem hd 2
          have hρ' : (ρ ^ 2, g ^ 2) ∈ M := by rw [hg]; exact hρ
          have h3 := hB.fst_eq h2 hρ'
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with e | e
          · exact ⟨g, by rw [← e]; exact hd⟩
          · refine ⟨-g, ?_⟩
            have := M.neg_mem hd
            rw [Prod.neg_mk, e, neg_neg] at this
            exact this
    obtain ⟨hbr, hle, hmem⟩ := hB.adjoin ρ g (Polynomial.C e * X) hS1 hS2 hz
    exact ⟨g, hM.le_of_ge hbr hle hmem⟩

end Maximal

/-! ## Formal power series: primitives and square roots -/

section PS

variable {C : Type*} [Field C] [CharZero C]

/-- the primitive of a power series with zero constant term. -/
noncomputable def psInt (y : PowerSeries C) : PowerSeries C :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) y / n

theorem derivative_psInt (y : PowerSeries C) :
    PowerSeries.derivative (R := C) (psInt y) = y := by
  ext n
  rw [PowerSeries.coeff_derivative, psInt, PowerSeries.coeff_mk]
  have h1 : ((n : C) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  field_simp

theorem ps_ode_unique (a f : PowerSeries C) (h : PowerSeries.derivative (R := C) f = a * f)
    (h0 : PowerSeries.constantCoeff f = 0) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h0
    · have e := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at e
      have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 a * PowerSeries.coeff p.2 f = 0 := fun p hp => by
        have hle : p.2 ≤ n := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
        rw [ih p.2 (Nat.lt_succ_of_le hle), mul_zero]
      rw [Finset.sum_eq_zero hs] at e
      have h1 : ((n : C) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.mp e).resolve_right h1

theorem ps_sqrt [IsAlgClosed C] (y : PowerSeries C) (hy : PowerSeries.constantCoeff y ≠ 0) :
    ∃ g : PowerSeries C, g ^ 2 = y := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff y) (n := 2)
    (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b, b = PowerSeries.derivative (R := C) y * y⁻¹ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = DimTwoFlowBox.odeSol (PowerSeries.C (2⁻¹ : C) * b) := ⟨_, rfl⟩
  have hw' : PowerSeries.derivative (R := C) w = PowerSeries.C (2⁻¹ : C) * b * w := by
    rw [hw]; exact DimTwoFlowBox.derivative_odeSol _
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    rw [hw]; exact DimTwoFlowBox.constantCoeff_odeSol _
  have hyinv : y * y⁻¹ = 1 := PowerSeries.mul_inv_cancel y hy
  have h2 : PowerSeries.C (2⁻¹ : C) + PowerSeries.C (2⁻¹ : C) = 1 := by
    rw [← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  refine ⟨PowerSeries.C c * w, ?_⟩
  have key : (PowerSeries.C c * w) ^ 2 - y = 0 := by
    refine ps_ode_unique b _ ?_ ?_
    · have e1 : PowerSeries.derivative (R := C) ((PowerSeries.C c * w) ^ 2) =
          b * (PowerSeries.C c * w) ^ 2 := by
        have e : (PowerSeries.C c * w) ^ 2 = PowerSeries.C (c ^ 2) * (w * w) := by
          rw [map_pow]; ring
        rw [e, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C, hw']
        simp only [smul_eq_mul, mul_zero, add_zero]
        linear_combination (b * PowerSeries.C (c ^ 2) * w * w) * h2
      have e2 : PowerSeries.derivative (R := C) y = b * y := by
        rw [hb]; linear_combination (-(PowerSeries.derivative (R := C) y)) * hyinv
      rw [map_sub, e1, e2]; ring
    · rw [map_sub, map_pow, map_mul, PowerSeries.constantCoeff_C, hw0, mul_one, hc, sub_self]
  exact sub_eq_zero.mp key

end PS

/-! ## The ring of elements holomorphic at the point -/

section Reg

open HahnSeries DimTwoFlowBox

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **Regular ring at `ξ = x₀`**: the elements of the coefficient field that are holomorphic at the
point on one chosen formal branch, with the closure properties of TeX Section 4.2. -/
structure RegRing (P : FlowCoeff C F) (x₀ : C) where
  O : Subring F
  pt : FlowPoint P x₀
  le_one : ∀ x ∈ O, pt.v x ≤ 1
  const : ∀ c : C, algebraMap C F c ∈ O
  xi : P.ξ ∈ O
  deriv : ∀ x ∈ O, P.d x ∈ O
  /-- primitives of holomorphic elements are holomorphic. -/
  integ : ∀ q : F, P.d q ∈ O → q ∈ O
  /-- inverses of units are holomorphic. -/
  inv : ∀ x ∈ O, pt.v x = 1 → x⁻¹ ∈ O
  /-- square roots of units are holomorphic. -/
  sqrt : ∀ ρ : F, ρ ^ 2 ∈ O → (ρ ^ 2)⁻¹ ∈ O → ρ ∈ O

namespace RegRing

variable {P : FlowCoeff C F} {x₀ : C} (R : RegRing P x₀)

omit [CharZero C] in
theorem aeval_mem (p : C[X]) : aeval P.ξ p ∈ R.O := by
  rw [aeval_eq_sum_range]
  refine R.O.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact R.O.mul_mem (R.const _) (R.O.pow_mem R.xi i)

omit [CharZero C] in
/-- inverses of polynomials not vanishing at the point. -/
theorem poly_inv {p : C[X]} (hp : p.eval x₀ ≠ 0) : (aeval P.ξ p)⁻¹ ∈ R.O :=
  R.inv _ (R.aeval_mem p) (R.pt.v_aeval_eq_one hp)

omit [CharZero C] in
/-- twice integration. -/
theorem integ2 {q : F} (h : P.d (P.d q) ∈ R.O) : q ∈ R.O := R.integ q (R.integ _ h)

end RegRing

/-- **Existence of a regular ring at every point** (`C` algebraically closed). -/
theorem exists_regRing [IsAlgClosed C] (P : FlowCoeff C F) (x₀ : C) : Nonempty (RegRing P x₀) := by
  obtain ⟨M, hM⟩ := exists_maximal_branch P x₀
  have hB := hM.prop
  obtain ⟨ofPS, hofPS⟩ : ∃ f : PowerSeries C →+* LaurentSeries C,
      f = HahnSeries.ofPowerSeries ℤ C := ⟨_, rfl⟩
  have hinj : Function.Injective ofPS := by rw [hofPS]; exact HahnSeries.ofPowerSeries_injective
  have hX : ofPS PowerSeries.X = HahnSeries.single 1 1 := by
    rw [hofPS]; exact HahnSeries.ofPowerSeries_X
  have hC : ∀ c : C, ofPS (PowerSeries.C c) = HahnSeries.C c := fun c => by
    rw [hofPS]; exact HahnSeries.ofPowerSeries_C c
  have hder : ∀ y : PowerSeries C,
      laurentDeriv C (ofPS y) = ofPS (PowerSeries.derivative (R := C) y) := fun y => by
    rw [hofPS]; exact laurentDeriv_ofPowerSeries C y
  let O : Subring F :=
    { carrier := {x | ∃ y : PowerSeries C, (x, ofPS y) ∈ M}
      mul_mem' := by
        rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
        exact ⟨y * y', by rw [map_mul]; exact M.mul_mem hy hy'⟩
      one_mem' := ⟨1, by rw [map_one]; exact M.one_mem⟩
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
        exact ⟨y + y', by rw [map_add]; exact M.add_mem hy hy'⟩
      zero_mem' := ⟨0, by rw [map_zero]; exact M.zero_mem⟩
      neg_mem' := by
        rintro a ⟨y, hy⟩
        exact ⟨-y, by rw [map_neg]; exact M.neg_mem hy⟩ }
  have hOmem : ∀ x : F, x ∈ O ↔ ∃ y : PowerSeries C, (x, ofPS y) ∈ M := fun x => Iff.rfl
  -- the local coordinate
  have htM : (P.ξ - algebraMap C F x₀, ofPS PowerSeries.X) ∈ M := by
    have := M.sub_mem hB.xi (hB.const x₀)
    rw [Prod.mk_sub_mk, brX, add_sub_cancel_left] at this
    rw [hX]; exact this
  have htO : P.ξ - algebraMap C F x₀ ∈ O := ⟨PowerSeries.X, htM⟩
  have ht0 : P.ξ - algebraMap C F x₀ ≠ 0 := by
    intro h
    have h1 : ofPS PowerSeries.X = 0 := (hB.zero_iff _ htM).mp h
    rw [hX] at h1
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp h1)
  let I : Ideal O := Ideal.span {⟨_, htO⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨⟨a, y, hy⟩, ha⟩
    have h1 : a * (P.ξ - algebraMap C F x₀) = 1 := congrArg Subtype.val ha
    have h2 : (a * (P.ξ - algebraMap C F x₀), ofPS (y * PowerSeries.X)) ∈ M := by
      rw [map_mul]; exact M.mul_mem hy htM
    rw [h1] at h2
    have h3 : ofPS (y * PowerSeries.X) = ofPS 1 := by
      rw [map_one]; exact hB.snd_eq h2 M.one_mem
    have h4 := congrArg PowerSeries.constantCoeff (hinj h3)
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero, map_one] at h4
    exact zero_ne_one h4
  obtain ⟨V, hOV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have htV : (P.ξ - algebraMap C F x₀) ∈ V.nonunits :=
    hIV ⟨⟨_, htO⟩, Ideal.subset_span rfl, rfl⟩
  have hconst : ∀ c : C, algebraMap C F c ∈ O := fun c =>
    ⟨PowerSeries.C c, by rw [hC]; exact hB.const c⟩
  have hxi : P.ξ ∈ O := ⟨PowerSeries.C x₀ + PowerSeries.X, by
    rw [map_add, hC, hX]; exact hB.xi⟩
  let pt : FlowPoint P x₀ :=
    ⟨V, fun a => hOV (hconst a), hOV hxi, V.mem_nonunits_iff.mp htV⟩
  refine ⟨⟨O, pt, fun x hx => (V.valuation_le_one_iff x).mpr (hOV hx), hconst, hxi, ?_, ?_, ?_, ?_⟩⟩
  · rintro x ⟨y, hy⟩
    exact ⟨PowerSeries.derivative (R := C) y, by rw [← hder]; exact hB.diff _ hy⟩
  · rintro q ⟨y, hy⟩
    obtain ⟨c, hc⟩ := integral_mem_of_maximal hM hy
      (g := ofPS (psInt y)) (by rw [hder, derivative_psInt])
    exact ⟨psInt y + PowerSeries.C c, by rw [map_add, hC]; exact hc⟩
  · rintro x ⟨y, hy⟩ hv
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv; exact zero_ne_one hv
    by_cases hy0 : PowerSeries.constantCoeff y = 0
    · exfalso
      obtain ⟨y', hy'⟩ := PowerSeries.X_dvd_iff.mpr hy0
      have h1 := div_mem_of_maximal hM hy htM ht0
      have h2 : ofPS y / ofPS PowerSeries.X = ofPS y' := by
        have hXne : ofPS PowerSeries.X ≠ 0 := fun h => ht0 ((hB.zero_iff _ htM).mpr h)
        rw [div_eq_iff hXne, hy', map_mul, mul_comm]
      dsimp only at h1
      rw [h2] at h1
      have h3 : pt.v (x / (P.ξ - algebraMap C F x₀)) ≤ 1 :=
        (V.valuation_le_one_iff _).mpr (hOV ⟨y', h1⟩)
      have h4 : pt.v x = pt.v (x / (P.ξ - algebraMap C F x₀)) * pt.v (P.ξ - algebraMap C F x₀) := by
        rw [← map_mul, div_mul_cancel₀ x ht0]
      have h5 : pt.v x < 1 := by
        rw [h4]
        exact lt_of_le_of_lt (mul_le_mul' h3 le_rfl) (by rw [one_mul]; exact pt.ht)
      exact absurd hv (ne_of_lt h5)
    · have h1 := inv_mem_of_maximal hM hy hx0
      have h2 : (ofPS y)⁻¹ = ofPS y⁻¹ := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← map_mul, PowerSeries.mul_inv_cancel y hy0, map_one]
      dsimp only at h1
      rw [h2] at h1
      exact ⟨y⁻¹, h1⟩
  · rintro ρ ⟨y, hy⟩ ⟨y', hy'⟩
    by_cases hρ0 : ρ = 0
    · rw [hρ0]; exact O.zero_mem
    · have h1 : (ρ ^ 2 * (ρ ^ 2)⁻¹, ofPS (y * y')) ∈ M := by
        rw [map_mul]; exact M.mul_mem hy hy'
      rw [mul_inv_cancel₀ (pow_ne_zero 2 hρ0)] at h1
      have h2 : ofPS (y * y') = ofPS 1 := by rw [map_one]; exact hB.snd_eq h1 M.one_mem
      have h3 := congrArg PowerSeries.constantCoeff (hinj h2)
      rw [map_mul, map_one] at h3
      have hy0 : PowerSeries.constantCoeff y ≠ 0 := left_ne_zero_of_mul_eq_one h3
      obtain ⟨g, hg⟩ := ps_sqrt y hy0
      rcases sqrt_mem_of_maximal hM hy hρ0 (g := ofPS g) (by rw [← map_pow, hg]) with h | h
      · exact ⟨g, h⟩
      · exact ⟨-g, by rw [map_neg]; exact h⟩

end Reg

end DimTwoTangent
end Saari.EqualMass
