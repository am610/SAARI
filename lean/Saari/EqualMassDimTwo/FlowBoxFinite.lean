import Saari.EqualMassDimTwo.FlowBoxSpec
import Mathlib

/-!
# Equal-Mass (`no_dim_two`): construction of the algebraic flow-box data

Main result `exists_flowBoxData`: from a tangential divisorial place `P` of a finitely generated
field `L / K` (`K` algebraically closed, characteristic zero) with `P.T = {τ}` (residue field of
transcendence degree one), construct `FlowBoxData K X` (see `Saari.EqualMassDimTwo.FlowBoxSpec`).

Intermediate results:
* (a) `exists_normalized_tangential`: `G = ϖ ^ m u X` with `G w = 1`, `G 𝔪 ⊆ 𝔪`, `G ϖ = ϖ a`;
* (b) `exists_derivation_X_eq_one`, `not_isTangential_of_vanish`: a derivation killing `K(τ)` is
  transverse;
* (c) `exists_essFinite_over_field`, `essFinite_descent`: `O` is essentially of finite type;
* (d) `exists_stable_subalgebra`: a finitely generated subalgebra stable under `G` and `Y`;
* (e) `exists_point_of_finiteType`: a `K`-point on the divisor;
* (f) `exists_residue_relation`, `exists_iterate_ne_zero`: injectivity of the Taylor expansion
  along `G` modulo `𝔪`.
-/

open scoped BigOperators Polynomial nonZeroDivisors

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Saari.EqualMass

namespace DimTwoFlowBox

universe u v

/-! ## Generic lemmas on derivations -/

/-- A derivation of a characteristic-zero field extension vanishes on algebraic elements. -/
theorem derivation_eq_zero_of_isAlgebraic {k κ : Type*} [Field k] [CharZero k] [Field κ]
    [Algebra k κ] (D : Derivation k κ κ) {x : κ} (hx : IsAlgebraic k x) : D x = 0 := by
  let E := IntermediateField.adjoin k {x}
  haveI : Algebra.IsAlgebraic k E := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  haveI : Algebra.IsSeparable k E := Algebra.IsSeparable.of_integral k E
  haveI : Algebra.FormallyUnramified k E := Algebra.FormallyUnramified.of_isSeparable k E
  let D' : Derivation k E κ := D.compAlgebraMap E
  have h := D'.liftKaehlerDifferential_comp_D ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  rw [Subsingleton.elim (KaehlerDifferential.D k E _) 0, map_zero] at h
  exact h.symm

/-- A derivation killing the image of `F` is `F`-linear. -/
def derivationOfVanish {R F κ : Type*} [CommRing R] [CommRing F] [CommRing κ] [Algebra R κ]
    [Algebra F κ] (D : Derivation R κ κ) (h : ∀ c : F, D (algebraMap F κ c) = 0) :
    Derivation F κ κ where
  toFun := D
  map_add' := D.map_add
  map_smul' c x := by
    simp [Algebra.smul_def, D.leibniz, h]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

@[simp] lemma derivationOfVanish_apply {R F κ : Type*} [CommRing R] [CommRing F] [CommRing κ]
    [Algebra R κ] [Algebra F κ] (D : Derivation R κ κ) (h : ∀ c : F, D (algebraMap F κ c) = 0)
    (x : κ) : derivationOfVanish D h x = D x := rfl

/-- Restriction of a derivation to a stable subalgebra. -/
def restrictSubalgebra {K O : Type*} [CommSemiring K] [CommRing O] [Algebra K O]
    (D : Derivation K O O) (B : Subalgebra K O) (h : ∀ b ∈ B, D b ∈ B) : Derivation K B B where
  toFun b := ⟨D b, h b b.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

@[simp] lemma coe_restrictSubalgebra {K O : Type*} [CommSemiring K] [CommRing O] [Algebra K O]
    (D : Derivation K O O) (B : Subalgebra K O) (h : ∀ b ∈ B, D b ∈ B) (b : B) :
    ((restrictSubalgebra D B h b : B) : O) = D (b : O) := rfl

/-- A derivation maps `adjoin K S` into a subalgebra containing `S` and `D S`. -/
theorem deriv_mem_of_generators {K O : Type*} [CommSemiring K] [CommRing O] [Algebra K O]
    (D : Derivation K O O) (B : Subalgebra K O) (S : Set O) (hS : S ⊆ B)
    (hD : ∀ s ∈ S, D s ∈ B) : ∀ x ∈ Algebra.adjoin K S, D x ∈ B := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact hD s hs
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (Algebra.adjoin_le hS hx') hy)
      (B.mul_mem (Algebra.adjoin_le hS hy') hx)

/-- **(d) Stable finitely generated subalgebra.** -/
theorem exists_stable_subalgebra {K O : Type*} [Field K] [CommRing O] [IsLocalRing O]
    [Algebra K O] (S₀ : Finset O)
    (hEFT : ∀ x : O, ∃ b ∈ Algebra.adjoin K (S₀ : Set O), ∃ h ∈ Algebra.adjoin K (S₀ : Set O),
      h ∉ IsLocalRing.maximalIdeal O ∧ h * x = b)
    (G Y : Derivation K O O) (S₂ : Finset O) :
    ∃ B : Subalgebra K O, B.FG ∧ (S₀ : Set O) ⊆ B ∧ (S₂ : Set O) ⊆ B ∧
      (∀ b ∈ B, G b ∈ B) ∧ (∀ b ∈ B, Y b ∈ B) := by
  classical
  let S₁ : Finset O := S₀ ∪ S₂
  choose bG hbG hG hhG hGu hGeq using fun x => hEFT (G x)
  choose bY hbY hY hhY hYu hYeq using fun x => hEFT (Y x)
  let h : O := ∏ s ∈ S₁, hG s * hY s
  have hunit : IsUnit h := by
    refine Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one fun s _ => ?_
    exact (IsLocalRing.notMem_maximalIdeal.mp (hGu s)).mul
      (IsLocalRing.notMem_maximalIdeal.mp (hYu s))
  obtain ⟨hu, hhu⟩ := hunit
  let hi : O := ((hu⁻¹ : Oˣ) : O)
  have hhi : hi * h = 1 := by rw [← hhu]; exact Units.inv_mul hu
  let B : Subalgebra K O := Algebra.adjoin K ((insert hi S₁ : Finset O) : Set O)
  have hS₁B : (S₁ : Set O) ⊆ B := fun s hs =>
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs))
  have hB₀ : Algebra.adjoin K (S₀ : Set O) ≤ B :=
    Algebra.adjoin_le fun s hs => hS₁B (Finset.mem_coe.mpr (Finset.mem_union_left _ hs))
  have hB₁ : Algebra.adjoin K (S₁ : Set O) ≤ B := Algebra.adjoin_le hS₁B
  have hiB : hi ∈ B := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hh₁ : h ∈ Algebra.adjoin K (S₁ : Set O) :=
    Subalgebra.prod_mem _ fun s _ => Subalgebra.mul_mem _
      (Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) (hhG s))
      (Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) (hhY s))
  have hdiv : ∀ a a' z b : O, a' ∈ B → b ∈ B → a * a' = h → a * z = b → z ∈ B := by
    intro a a' z b ha' hb hah hz
    have : z = hi * a' * b := by
      rw [← hz]
      calc z = hi * h * z := by rw [hhi, one_mul]
        _ = hi * a' * (a * z) := by rw [← hah]; ring
    rw [this]
    exact B.mul_mem (B.mul_mem hiB ha') hb
  have hgen : ∀ s ∈ S₁, G s ∈ B ∧ Y s ∈ B := by
    intro s hs
    have hprod : (hG s * hY s) * ∏ t ∈ S₁.erase s, hG t * hY t = h :=
      Finset.mul_prod_erase S₁ (fun t => hG t * hY t) hs
    have hrest : ∏ t ∈ S₁.erase s, hG t * hY t ∈ B :=
      Subalgebra.prod_mem _ fun t _ => B.mul_mem (hB₀ (hhG t)) (hB₀ (hhY t))
    refine ⟨hdiv (hG s) (hY s * ∏ t ∈ S₁.erase s, hG t * hY t) _ _
        (B.mul_mem (hB₀ (hhY s)) hrest) (hB₀ (hbG s)) (by rw [← hprod]; ring) (hGeq s),
      hdiv (hY s) (hG s * ∏ t ∈ S₁.erase s, hG t * hY t) _ _
        (B.mul_mem (hB₀ (hhG s)) hrest) (hB₀ (hbY s)) (by rw [← hprod]; ring) (hYeq s)⟩
  have hstable : ∀ D : Derivation K O O, (∀ s ∈ S₁, D s ∈ B) → ∀ b ∈ B, D b ∈ B := by
    intro D hD
    have hDh : D h ∈ B := deriv_mem_of_generators D B S₁ hS₁B hD h hh₁
    have hDhi : D hi = -(hi * hi * D h) := by
      have h1 : D (hi * h) = 0 := by rw [hhi, D.map_one_eq_zero]
      rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h1
      calc D hi = (hi * h) * D hi := by rw [hhi, one_mul]
        _ = hi * (h * D hi) := by ring
        _ = hi * (-(hi * D h)) := by rw [eq_neg_of_add_eq_zero_right h1]
        _ = -(hi * hi * D h) := by ring
    refine deriv_mem_of_generators D B _ (fun s hs => Algebra.subset_adjoin hs) ?_
    intro s hs
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs
    · rw [hDhi]; exact B.neg_mem (B.mul_mem (B.mul_mem hiB hiB) hDh)
    · exact hD s hs
  exact ⟨B, Subalgebra.fg_adjoin_finset _,
    fun s hs => hS₁B (Finset.mem_coe.mpr (Finset.mem_union_left _ hs)),
    fun s hs => hS₁B (Finset.mem_coe.mpr (Finset.mem_union_right _ hs)),
    hstable G fun s hs => (hgen s hs).1, hstable Y fun s hs => (hgen s hs).2⟩

/-- **(e) Point.** A proper ideal of a finitely generated algebra over an algebraically closed
field is killed by a `K`-point. -/
theorem exists_point_of_finiteType {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ ρ : A →ₐ[K] K, ∀ a ∈ I, ρ a = 0 := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  haveI := hM
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  haveI : Module.Finite K (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ M)
  have hbij : Function.Bijective (algebraMap K (A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : K ≃ₐ[K] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId K _) hbij
  refine ⟨(e.symm : (A ⧸ M) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K M), fun a ha => ?_⟩
  have : Ideal.Quotient.mkₐ K M a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM ha)
  rw [AlgHom.comp_apply, this, map_zero]

/-! ## (f) Injectivity of the Taylor expansion along `G` -/

lemma deriv_aeval_of_eq_one {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (G : Derivation K B B) {w : B} (hw : G w = 1) (q : K[X]) :
    G (Polynomial.aeval w q) = Polynomial.aeval w (Polynomial.derivative q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, G.leibniz,
      G.map_algebraMap, G.leibniz_pow, hw, smul_eq_mul, nsmul_eq_mul, map_natCast]
    simp only [Algebra.algebraMap_eq_smul_one]
    simp

theorem eq_zero_of_iterate_aeval {K B : Type*} [Field K] [CharZero K] [CommRing B] [Algebra K B]
    (G : Derivation K B B) (ρ : B →ₐ[K] K) {w : B} (hw : G w = 1) (q : K[X])
    (h : ∀ n, ρ (G^[n] (Polynomial.aeval w q)) = 0) : q = 0 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    have hd : Polynomial.derivative q = 0 := by
      by_cases h0 : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      · refine ih _ (hn ▸ Polynomial.natDegree_derivative_lt h0) _ (fun k => ?_) rfl
        have := h (k + 1)
        rwa [Function.iterate_succ_apply, deriv_aeval_of_eq_one G hw] at this
    have hq : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd)
    have h0 := h 0
    rw [hq] at h0 ⊢
    simp only [Function.iterate_zero, id_eq, Polynomial.aeval_C, AlgHom.commutes] at h0
    have : q.coeff 0 = 0 := by simpa using h0
    rw [this, map_zero]

/-- **(f) Taylor injectivity.** -/
theorem exists_iterate_ne_zero {K B : Type*} [Field K] [CharZero K] [CommRing B] [Algebra K B]
    (G : Derivation K B B) (ρ : B →ₐ[K] K) {w : B} (hw : G w = 1) (I : Ideal B)
    (hρ : ∀ b ∈ I, ρ b = 0) (hGI : ∀ b ∈ I, G b ∈ I)
    (halg : ∀ b : B, b ∉ I → ∃ (d : ℕ) (q : ℕ → K[X]), q 0 ≠ 0 ∧
      ∑ i ∈ Finset.range (d + 1), Polynomial.aeval w (q i) * b ^ i ∈ I) :
    ∀ b : B, b ∉ I → ∃ n : ℕ, ρ (G^[n] b) ≠ 0 := by
  intro b hb
  by_contra hcon
  push Not at hcon
  let T := DimTwoDivisor.taylorAlgHom G ρ
  have hT0 : ∀ x : B, (∀ n, ρ (G^[n] x) = 0) → T x = 0 := fun x hx => by
    ext n
    rw [DimTwoDivisor.coeff_taylorAlgHom, hx n, mul_zero, map_zero]
  have hT0' : ∀ x : B, T x = 0 → ∀ n, ρ (G^[n] x) = 0 := fun x hx n => by
    have h1 := DimTwoDivisor.coeff_taylorAlgHom G ρ x n
    change PowerSeries.coeff n (T x) = _ at h1
    rw [hx, map_zero] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact absurd (inv_eq_zero.mp h2) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    · exact h2
  have hiter : ∀ (n : ℕ) (x : B), x ∈ I → G^[n] x ∈ I := by
    intro n
    induction n with
    | zero => exact fun x hx => hx
    | succ n ih => exact fun x hx => by rw [Function.iterate_succ_apply]; exact ih _ (hGI x hx)
  have hTI : ∀ x ∈ I, T x = 0 := fun x hx => hT0 x fun n => hρ _ (hiter n x hx)
  have hTb : T b = 0 := hT0 b hcon
  obtain ⟨d, q, hq0, hsum⟩ := halg b hb
  have h1 := hTI _ hsum
  rw [Finset.sum_range_succ', map_add, map_sum] at h1
  rw [Finset.sum_eq_zero (fun i _ => by rw [map_mul, map_pow, hTb, pow_succ, mul_zero, mul_zero]),
    zero_add, pow_zero, mul_one] at h1
  exact hq0 (eq_zero_of_iterate_aeval G ρ hw (q 0) (hT0' _ h1))

/-! ## The curve `L / F(X)`: a derivation with `E X = 1` and essential finiteness of `O` -/

section Curve

variable {F : Type v} {L : Type u} [Field F] [CharZero F] [Field L] [Algebra F L]
  [Algebra F[X] L] [Algebra (FractionRing F[X]) L]
  [IsScalarTower F F[X] L] [IsScalarTower F[X] (FractionRing F[X]) L]
  [FiniteDimensional (FractionRing F[X]) L]

/-- An additive map satisfying the Leibniz rule, as a `ℤ`-derivation. -/
def intDerivation {R : Type*} [CommRing R] (d : R →+ R)
    (h : ∀ a b : R, d (a * b) = a • d b + b • d a) : Derivation ℤ R R :=
  Derivation.mk' d.toIntLinearMap h

/-- **(b), existence.** `d/dX` on `F(X)` extends to an `F`-derivation of the finite extension
`L`. -/
theorem exists_derivation_X_eq_one :
    ∃ E : Derivation F L L, E (algebraMap F[X] L Polynomial.X) = 1 := by
  let K0 := FractionRing F[X]
  let d0 : Derivation F K0 K0 := fractionRingDerivation (Polynomial.derivative' (R := F))
  letI : Differential K0 := ⟨intDerivation (d0 : K0 →ₗ[F] K0).toAddMonoidHom d0.leibniz⟩
  letI : Differential L := Differential.differentialFiniteDimensional K0 L
  haveI : DifferentialAlgebra K0 L := Differential.differentialAlgebraFiniteDimensional
  let E0 : Derivation ℤ L L := Differential.deriv
  have hE0 : ∀ p : F[X], E0 (algebraMap F[X] L p) =
      algebraMap F[X] L (Polynomial.derivative p) := by
    intro p
    rw [IsScalarTower.algebraMap_apply F[X] K0 L, IsScalarTower.algebraMap_apply F[X] K0 L]
    refine (DifferentialAlgebra.deriv_algebraMap (A := K0) (B := L) _).trans ?_
    congr 1
    change d0 (algebraMap F[X] K0 p) = _
    exact fractionRingDerivation_algebraMap (Polynomial.derivative' (R := F)) p
  refine ⟨derivationOfVanish E0 fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F F[X] L, Polynomial.algebraMap_eq, hE0,
      Polynomial.derivative_C, map_zero]
  · rw [derivationOfVanish_apply, hE0, Polynomial.derivative_X, map_one]

set_option maxHeartbeats 1600000 in
/-- **(c) Essential finiteness over `F`.** A DVR `O ⊇ F` of the curve `L / F(X)` with `X ∈ 𝔪` is
the localisation of the integral closure of `F[X]` at a maximal ideal; hence every element of `O`
is a quotient of elements of a finitely generated `F`-subalgebra, with denominator a unit. -/
theorem exists_essFinite_over_field {O : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra F O] [Algebra O L] [IsScalarTower F O L]
    [IsFractionRing O L] {g₀ : O} (hg₀ : g₀ ∈ IsLocalRing.maximalIdeal O)
    (hg₀X : algebraMap O L g₀ = algebraMap F[X] L Polynomial.X) :
    ∃ S₀ : Finset O, g₀ ∈ S₀ ∧ ∀ x : O, ∃ b ∈ Algebra.adjoin F (S₀ : Set O),
      ∃ h ∈ Algebra.adjoin F (S₀ : Set O), h ∉ IsLocalRing.maximalIdeal O ∧ h * x = b := by
  classical
  let K0 := FractionRing F[X]
  let A := integralClosure F[X] L
  haveI : CharZero K0 := charZero_of_injective_algebraMap (algebraMap F K0).injective
  haveI : Algebra.IsIntegral K0 L := Algebra.IsIntegral.of_finite K0 L
  haveI : Algebra.IsSeparable K0 L := Algebra.IsSeparable.of_integral K0 L
  haveI : IsDedekindDomain A := inferInstance
  haveI : IsFractionRing A L :=
    integralClosure.isFractionRing_of_finite_extension (A := F[X]) K0 L
  haveI : Module.Finite F[X] A := IsIntegralClosure.finite F[X] K0 L A
  have hPL_inj : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] K0 L]
    exact (algebraMap K0 L).injective.comp (IsFractionRing.injective F[X] K0)
  have hAL_inj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  -- `F[X] → O`
  let ψ : F[X] →+* O := Polynomial.eval₂RingHom (algebraMap F O) g₀
  have hψc : (algebraMap O L).comp ψ = algebraMap F[X] L := by
    apply Polynomial.ringHom_ext
    · intro c
      change algebraMap O L (Polynomial.eval₂ (algebraMap F O) g₀ (Polynomial.C c)) = _
      rw [Polynomial.eval₂_C, ← IsScalarTower.algebraMap_apply F O L, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] L]
    · change algebraMap O L (Polynomial.eval₂ (algebraMap F O) g₀ Polynomial.X) = _
      rw [Polynomial.eval₂_X, hg₀X]
  have hψ : ∀ p, algebraMap O L (ψ p) = algebraMap F[X] L p := fun p => RingHom.congr_fun hψc p
  -- `A ⊆ O`
  have hAO : ∀ a : A, ∃ y : O, algebraMap O L y = (a : L) := by
    intro a
    obtain ⟨q, hq_monic, hq⟩ := a.2
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine ⟨q.map ψ, hq_monic.map ψ, ?_⟩
    rw [Polynomial.eval₂_map, hψc]
    exact hq
  choose j hj using hAO
  let jr : A →+* O :=
    { toFun := j
      map_one' := hinj (by rw [hj, map_one]; rfl)
      map_mul' := fun a b => hinj (by rw [map_mul, hj, hj, hj]; rfl)
      map_zero' := hinj (by rw [hj, map_zero]; rfl)
      map_add' := fun a b => hinj (by rw [map_add, hj, hj, hj]; rfl) }
  have hjr : ∀ a : A, algebraMap O L (jr a) = (a : L) := hj
  let Q : Ideal A := Ideal.comap jr (IsLocalRing.maximalIdeal O)
  haveI : Q.IsPrime := Ideal.comap_isPrime jr _
  let XA : A := algebraMap F[X] A Polynomial.X
  have hXA : jr XA = g₀ := hinj (by
    rw [hjr, hg₀X]; exact (IsScalarTower.algebraMap_apply F[X] A L Polynomial.X).symm)
  have hXA_mem : XA ∈ Q := by
    change jr XA ∈ IsLocalRing.maximalIdeal O
    rw [hXA]; exact hg₀
  have hQ_ne : Q ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hXA_mem
    have h1 := congrArg (algebraMap A L) hXA_mem
    rw [← IsScalarTower.algebraMap_apply F[X] A L, map_zero] at h1
    exact Polynomial.X_ne_zero (hPL_inj (h1.trans (map_zero _).symm))
  obtain ⟨V, _, _, _, -⟩ : ∃ (V : Type u) (_ : CommRing V) (_ : Algebra A V)
      (_ : IsLocalization.AtPrime V Q), True :=
    ⟨Localization.AtPrime Q, inferInstance, inferInstance, inferInstance, trivial⟩
  haveI : IsDomain V := IsLocalization.isDomain_of_atPrime V Q
  haveI : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hQ_ne V
  let hunit_L : ∀ y : Q.primeCompl, IsUnit (algebraMap A L y.1) := fun y =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap A L) hAL_inj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (Q.primeCompl_le_nonZeroDivisors y.2)))
  let ιVL : V →+* L := IsLocalization.lift hunit_L
  letI : Algebra V L := ιVL.toAlgebra
  have htower : ∀ x : A, algebraMap V L (algebraMap A V x) = (x : L) :=
    fun x => IsLocalization.lift_eq hunit_L x
  haveI : IsScalarTower A V L := IsScalarTower.of_algebraMap_eq fun x => (htower x).symm
  haveI : IsFractionRing V L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl V L
  -- `O` is the localisation of `A` at `Q`
  have hloc : ∀ x : O, ∃ a s : A, s ∉ Q ∧ algebraMap O L x * (s : L) = (a : L) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, 1, (Ideal.ne_top_iff_one Q).mp (Ideal.IsPrime.ne_top inferInstance),
        by rw [hx, map_zero, zero_mul]; rfl⟩
    have hx' : algebraMap O L x ≠ 0 := (map_ne_zero_iff _ hinj).mpr hx
    rcases ValuationRing.isInteger_or_isInteger V (algebraMap O L x) with ⟨v, hv⟩ | ⟨v, hv⟩
    · obtain ⟨⟨a, s⟩, hvs⟩ := IsLocalization.surj Q.primeCompl v
      dsimp only at hvs
      refine ⟨a, s.1, s.2, ?_⟩
      rw [← hv, ← htower a, ← hvs, map_mul, htower]
    · obtain ⟨⟨a, s⟩, hvs⟩ := IsLocalization.surj Q.primeCompl v
      dsimp only at hvs
      have h2 : (algebraMap O L x)⁻¹ * (s.1 : L) = (a : L) := by
        rw [← hv, ← htower a, ← hvs, map_mul, htower]
      have h3 : algebraMap O L x * (a : L) = (s.1 : L) := by
        rw [← h2, ← mul_assoc, mul_inv_cancel₀ hx', one_mul]
      refine ⟨s.1, a, fun ha => ?_, h3⟩
      have h4 : jr s.1 = x * jr a := hinj (by rw [map_mul, hjr, hjr, h3])
      exact s.2 (show jr s.1 ∈ IsLocalRing.maximalIdeal O by
        rw [h4]; exact Ideal.mul_mem_left _ _ ha)
  -- generators
  obtain ⟨s_mod, hs_mod⟩ := Module.Finite.fg_top (R := F[X]) (M := A)
  let S₀ : Finset O := insert g₀ (s_mod.image jr)
  have hψB : ∀ p : F[X], ψ p ∈ Algebra.adjoin F (S₀ : Set O) := fun p => by
    have h1 : ψ p = Polynomial.aeval g₀ p := rfl
    rw [h1]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) (Polynomial.aeval_mem_adjoin_singleton F g₀)
  have hjB : ∀ a : A, jr a ∈ Algebra.adjoin F (S₀ : Set O) := by
    intro a
    have ha : a ∈ Submodule.span F[X] (s_mod : Set A) := by rw [hs_mod]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))))
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul p x _ hx =>
      have h1 : jr (p • x) = ψ p * jr x := hinj (by
        rw [map_mul, hjr, hjr, hψ, Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] A L]
        rfl)
      rw [h1]
      exact Subalgebra.mul_mem _ (hψB p) hx
  refine ⟨S₀, Finset.mem_insert_self _ _, fun x => ?_⟩
  obtain ⟨a, s, hs, h⟩ := hloc x
  exact ⟨jr a, hjB a, jr s, hjB s, hs, hinj (by rw [map_mul, hjr, hjr, mul_comm]; exact h)⟩

end Curve

/-! ## Residue field arguments -/

section Residue

variable {K : Type v} {F O : Type u} [Field K] [CharZero K] [Field F] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra K O] [Algebra F O]

lemma isAlgebraic_residue (hres : ∀ x : O, ∃ p : F[X], p.Monic ∧
      Polynomial.aeval x p ∈ IsLocalRing.maximalIdeal O) (x : O) :
    IsAlgebraic F (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) x) := by
  obtain ⟨p, hp, hpm⟩ := hres x
  refine ⟨p, hp.ne_zero, ?_⟩
  have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ F (IsLocalRing.maximalIdeal O)) x p
  rw [Ideal.Quotient.mkₐ_eq_mk] at h1
  rw [h1]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm

/-- **(b), transversality.** A derivation killing `F` cannot be tangential when the residue
field is algebraic over `F`. -/
theorem not_isTangential_of_vanish [CharZero F] {L : Type*} [Field L] [Algebra K L]
    [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (hres : ∀ x : O, ∃ p : F[X], p.Monic ∧ Polynomial.aeval x p ∈ IsLocalRing.maximalIdeal O)
    {E : Derivation K L L} (hE : ∀ c : F, E (algebraMap O L (algebraMap F O c)) = 0) :
    ¬ DimTwoDivisor.IsTangential O E := by
  intro hT
  obtain ⟨c, D₀, hc, hspec, hmem, -, ⟨δ, hδ, hδmk⟩, -⟩ := hT.exists_normalized
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  have hD₀F : ∀ a : F, D₀ (algebraMap F O a) = 0 := fun a =>
    hinj (by rw [hspec, hE, mul_zero, map_zero])
  let m := IsLocalRing.maximalIdeal O
  letI : Field (O ⧸ m) := Ideal.Quotient.field m
  have hδF : ∀ a : F, δ (algebraMap F (O ⧸ m) a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply F O (O ⧸ m), Ideal.Quotient.algebraMap_eq, hδmk, hD₀F,
      map_zero]
  apply hδ
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact derivation_eq_zero_of_isAlgebraic (derivationOfVanish δ hδF) (isAlgebraic_residue hres x)

lemma exists_annihilator_coeff_zero_ne {A κ : Type*} [CommRing A] [IsDomain A] [Field κ]
    [Algebra A κ] {x : κ} (hx : x ≠ 0) (h : IsAlgebraic A x) :
    ∃ p : A[X], p.coeff 0 ≠ 0 ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨p, hp0, hp⟩ := h
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero] at hpq hq
  refine ⟨q, fun h0 => hq (Polynomial.X_dvd_iff.mpr h0), ?_⟩
  rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hx)

/-- **(f), algebraic input.** If `F` has transcendence degree at most one over `K`, the residue
field is algebraic over `F`, and a derivation `G` preserving `𝔪` has `G w = 1`, then every unit of
`O` satisfies modulo `𝔪` a polynomial relation over `K[w]` with nonzero constant term. -/
theorem exists_residue_relation [Algebra K F] [IsScalarTower K F O]
    (htr : Algebra.trdeg K F ≤ 1)
    (hres : ∀ x : O, ∃ p : F[X], p.Monic ∧ Polynomial.aeval x p ∈ IsLocalRing.maximalIdeal O)
    (G : Derivation K O O)
    (hGm : ∀ f ∈ IsLocalRing.maximalIdeal O, G f ∈ IsLocalRing.maximalIdeal O)
    {w : O} (hw : G w = 1) :
    ∀ x : O, x ∉ IsLocalRing.maximalIdeal O → ∃ (d : ℕ) (q : ℕ → K[X]), q 0 ≠ 0 ∧
      ∑ i ∈ Finset.range (d + 1), Polynomial.aeval w (q i) * x ^ i ∈
        IsLocalRing.maximalIdeal O := by
  classical
  let m := IsLocalRing.maximalIdeal O
  letI : Field (O ⧸ m) := Ideal.Quotient.field m
  let mk : O →ₐ[K] (O ⧸ m) := Ideal.Quotient.mkₐ K m
  haveI : Algebra.IsAlgebraic F (O ⧸ m) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact isAlgebraic_residue hres x⟩
  let Gbar : Derivation K (O ⧸ m) (O ⧸ m) := quotientDerivation G m hGm
  have hGbar : Gbar (mk w) = 1 := by
    change quotientDerivation G m hGm (Ideal.Quotient.mk m w) = 1
    rw [quotientDerivation_mk, hw, map_one]
  have hwtr : Transcendental K (mk w) := fun halg => by
    have := derivation_eq_zero_of_isAlgebraic Gbar halg
    rw [hGbar] at this
    exact one_ne_zero this
  have htrκ : Algebra.trdeg K (O ⧸ m) ≤ 1 := by
    rw [← trdeg_add_eq K F (A := O ⧸ m), trdeg_eq_zero (R := F), add_zero]
    exact htr
  have hind : AlgebraicIndepOn K id ({mk w} : Set (O ⧸ m)) :=
    (algebraicIndependent_singleton_iff (⟨mk w, rfl⟩ : ({mk w} : Set (O ⧸ m)))).mpr hwtr
  have hbasis := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [Cardinal.mk_singleton]; exact htrκ)
  let s : Set (O ⧸ m) := Set.range fun i : ({mk w} : Set (O ⧸ m)) => id (i : O ⧸ m)
  have hs : s = {mk w} := Subtype.range_coe
  have halg : ∀ y : O ⧸ m, IsAlgebraic (Algebra.adjoin K s) y :=
    fun y => hbasis.isAlgebraic.isAlgebraic y
  have hcoef' : ∀ c : Algebra.adjoin K s, ∃ q : K[X], Polynomial.aeval (mk w) q = (c : O ⧸ m) := by
    rintro ⟨c, hc⟩
    rw [hs, Algebra.adjoin_singleton_eq_range_aeval] at hc
    exact hc
  intro x hx
  have hx0 : mk x ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨p, hp0, hp⟩ := exists_annihilator_coeff_zero_ne hx0 (halg (mk x))
  choose q hq using fun i : ℕ => hcoef' (p.coeff i)
  refine ⟨p.natDegree, q, fun h0 => hp0 (Subtype.ext ?_), ?_⟩
  · rw [← hq 0, h0, map_zero]; rfl
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change mk _ = 0
    rw [map_sum, ← hp, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, hq, Algebra.smul_def]
    rfl

end Residue

/-! ## (a) Normalised tangential derivation -/

section Normalised

variable {K O L : Type*} [Field K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field L] [Algebra K O] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]

/-- Every nonzero element of `Frac O` is `ϖ ^ m * u` with `u` a unit of `O`. -/
theorem exists_zpow_mul_unit {ϖ : O} (hϖ : Irreducible ϖ) {c : L} (hc : c ≠ 0) :
    ∃ (m : ℤ) (u : Oˣ), c = algebraMap O L ϖ ^ m * algebraMap O L (u : O) := by
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors O) c
  dsimp only at hx
  have hs0 : (s : O) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hιs : algebraMap O L (s : O) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs0
  have ha0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at hx
    exact (mul_ne_zero hc hιs) hx
  obtain ⟨n, ua, ha⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨k, us, hs⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
  have hιϖ : algebraMap O L ϖ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
  have hιus : algebraMap O L (us : O) ≠ 0 := (map_ne_zero_iff _ hinj).mpr us.ne_zero
  have hinv : algebraMap O L ((us⁻¹ : Oˣ) : O) = (algebraMap O L (us : O))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  refine ⟨(n : ℤ) - k, ua * us⁻¹, ?_⟩
  rw [zpow_sub₀ hιϖ, zpow_natCast, zpow_natCast, Units.val_mul, map_mul, hinv,
    eq_div_of_mul_eq hιs hx, ha, hs]
  simp only [map_mul, map_pow]
  field_simp

/-- **(a) Normalised tangential derivation.** For tangential `X` there are a derivation `G` of
`O` preserving `𝔪` with `G w = 1`, `G ϖ = ϖ a` and `G = ϖ ^ m u X` on `O`. -/
theorem exists_normalized_tangential {X : Derivation K L L}
    (hX : DimTwoDivisor.IsTangential O X) {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ (G : Derivation K O O) (w a : O) (m : ℤ) (u : Oˣ), G w = 1 ∧
      (∀ f ∈ IsLocalRing.maximalIdeal O, G f ∈ IsLocalRing.maximalIdeal O) ∧ G ϖ = ϖ * a ∧
      ∀ f : O, algebraMap O L (G f) =
        algebraMap O L ϖ ^ m * algebraMap O L (u : O) * X (algebraMap O L f) := by
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  obtain ⟨c, D₀, hc, hspec, hmem, ⟨w, hw⟩, -, hirr⟩ := hX.exists_normalized
  obtain ⟨a, ha, -, -⟩ := hirr ϖ hϖ
  obtain ⟨v, hv⟩ := hw
  let vi : O := ((v⁻¹ : Oˣ) : O)
  let G : Derivation K O O := vi • D₀
  have hG : ∀ f, G f = vi * D₀ f := fun f => rfl
  have hc₁ : algebraMap O L vi * c ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ hinj).mpr (v⁻¹).ne_zero) hc
  obtain ⟨m, u, hmu⟩ := exists_zpow_mul_unit hϖ hc₁
  refine ⟨G, w, vi * a, m, u, ?_, ?_, ?_, ?_⟩
  · rw [hG, ← hv]; exact Units.inv_mul v
  · intro f hf; rw [hG]; exact Ideal.mul_mem_left _ _ (hmem f hf)
  · rw [hG, ha]; ring
  · intro f; rw [hG, map_mul, hspec, ← mul_assoc, hmu]

end Normalised

/-! ## Descent of essential finiteness from `F = K(τ)` to `K` -/

/-- **(c), descent.** If every element of the field `F ⊆ O` is a quotient of elements of `K[t₀]`
with unit denominator, essential finiteness over `F` gives essential finiteness over `K`. -/
theorem essFinite_descent {K F O : Type*} [Field K] [Field F] [CommRing O] [IsLocalRing O]
    [Algebra K O] [Algebra F O] (t₀ : O)
    (hF : ∀ c : F, ∃ d ∈ Algebra.adjoin K ({t₀} : Set O), d ∉ IsLocalRing.maximalIdeal O ∧
      d * algebraMap F O c ∈ Algebra.adjoin K ({t₀} : Set O))
    (S₀ : Set O)
    (hEFT : ∀ x : O, ∃ b ∈ Algebra.adjoin F S₀, ∃ h ∈ Algebra.adjoin F S₀,
      h ∉ IsLocalRing.maximalIdeal O ∧ h * x = b) :
    ∀ x : O, ∃ b ∈ Algebra.adjoin K (insert t₀ S₀), ∃ h ∈ Algebra.adjoin K (insert t₀ S₀),
      h ∉ IsLocalRing.maximalIdeal O ∧ h * x = b := by
  have hmul : ∀ a b : O, a ∉ IsLocalRing.maximalIdeal O → b ∉ IsLocalRing.maximalIdeal O →
      a * b ∉ IsLocalRing.maximalIdeal O := fun a b ha hb h =>
    ((IsLocalRing.maximalIdeal.isMaximal O).isPrime.mem_or_mem h).elim ha hb
  let BK := Algebra.adjoin K (insert t₀ S₀)
  have ht₀ : Algebra.adjoin K ({t₀} : Set O) ≤ BK :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hdesc : ∀ b ∈ Algebra.adjoin F S₀, ∃ d ∈ BK, d ∉ IsLocalRing.maximalIdeal O ∧
      d * b ∈ BK := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem s hs =>
      exact ⟨1, BK.one_mem, fun h => (IsLocalRing.maximalIdeal.isMaximal O).ne_top
        ((Ideal.eq_top_iff_one _).mpr h), by
          rw [one_mul]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hs)⟩
    | algebraMap c =>
      obtain ⟨d, hd, hdm, hdc⟩ := hF c
      exact ⟨d, ht₀ hd, hdm, ht₀ hdc⟩
    | add x y _ _ hx hy =>
      obtain ⟨d₁, hd₁, hm₁, hx⟩ := hx
      obtain ⟨d₂, hd₂, hm₂, hy⟩ := hy
      refine ⟨d₁ * d₂, BK.mul_mem hd₁ hd₂, hmul _ _ hm₁ hm₂, ?_⟩
      have : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
      rw [this]
      exact BK.add_mem (BK.mul_mem hd₂ hx) (BK.mul_mem hd₁ hy)
    | mul x y _ _ hx hy =>
      obtain ⟨d₁, hd₁, hm₁, hx⟩ := hx
      obtain ⟨d₂, hd₂, hm₂, hy⟩ := hy
      refine ⟨d₁ * d₂, BK.mul_mem hd₁ hd₂, hmul _ _ hm₁ hm₂, ?_⟩
      have : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
      rw [this]
      exact BK.mul_mem hx hy
  intro x
  obtain ⟨b, hb, h, hh, hhm, hhx⟩ := hEFT x
  obtain ⟨d₁, hd₁, hm₁, hb'⟩ := hdesc b hb
  obtain ⟨d₂, hd₂, hm₂, hh'⟩ := hdesc h hh
  refine ⟨d₂ * (d₁ * b), BK.mul_mem hd₂ hb', d₁ * (d₂ * h), BK.mul_mem hd₁ hh',
    hmul _ _ hm₁ (hmul _ _ hm₂ hhm), ?_⟩
  rw [← hhx]; ring

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- `K(T)` has transcendence degree at most one when `T` has at most one element. -/
theorem trdeg_adjoin_le_one {K : Type v} {L : Type u} [Field K] [Field L] [Algebra K L]
    {T : Set L} (hT : T.Subsingleton) : Algebra.trdeg K (IntermediateField.adjoin K T) ≤ 1 := by
  let A := Algebra.adjoin K T
  let s' : Set A := (↑) ⁻¹' T
  have htop : Algebra.adjoin K s' = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K s') A :=
    ⟨fun y => isAlgebraic_algebraMap (⟨y, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin K s')⟩
  have h1 : Algebra.trdeg K A ≤ 1 :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk K s').trans
      (Cardinal.mk_le_one_iff_set_subsingleton.mpr fun x hx y hy => Subtype.ext (hT hx hy))
  rw [← trdeg_add_eq K A (A := IntermediateField.adjoin K T), trdeg_eq_zero (R := A), add_zero]
  exact h1

/-! ## Main theorem -/

set_option maxHeartbeats 1600000 in
open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Algebraic flow-box data at a tangential divisorial place.** Let `P` be a
divisorial place of a finitely generated field `L / K` (`K` algebraically closed of characteristic
zero) whose residue field has transcendence degree one (`P.T = {τ}`), and `X` a `K`-derivation of
`L` tangential to `P`. Then `FlowBoxData K X` exists. -/
theorem exists_flowBoxData {K : Type v} {L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K L]
    (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) :
    Nonempty (FlowBoxData K (O := P.O) X) := by
  classical
  obtain ⟨S, hSfin, hS⟩ := hfg
  let F := IntermediateField.adjoin K P.T
  have hinj : Function.Injective (algebraMap P.O L) := IsFractionRing.injective P.O L
  -- `F ⊆ O`
  have hFO : ∀ c : F, ∃ w : P.O, algebraMap P.O L w = (c : L) := by
    intro c
    by_cases hc : (c : L) = 0
    · exact ⟨0, by rw [map_zero, hc]⟩
    · obtain ⟨w, -, hw⟩ := P.hT_units c c.2 hc
      exact ⟨w, hw⟩
  choose fO hfO using hFO
  let φO : F →+* P.O :=
    { toFun := fO
      map_one' := hinj (by rw [hfO, map_one]; rfl)
      map_mul' := fun a b => hinj (by rw [map_mul, hfO, hfO, hfO]; rfl)
      map_zero' := hinj (by rw [hfO, map_zero]; rfl)
      map_add' := fun a b => hinj (by rw [map_add, hfO, hfO, hfO]; rfl) }
  letI : Algebra F P.O := φO.toAlgebra
  have hφO : ∀ c : F, algebraMap P.O L (algebraMap F P.O c) = (c : L) := hfO
  haveI : IsScalarTower F P.O L := IsScalarTower.of_algebraMap_eq fun c => (hφO c).symm
  haveI : IsScalarTower K F P.O := IsScalarTower.of_algebraMap_eq fun k => hinj (by
    rw [hφO, ← IsScalarTower.algebraMap_apply K P.O L]; rfl)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨g₀, hg₀, hg₀g⟩ := P.hg_mem
  -- `P.g` is transcendental over `F` and `L` is algebraic over `K[g, T]`
  have htr : Transcendental F P.g := by
    have h1 := P.hbasis.1.transcendental_adjoin
      (s := {i : ↥(insert P.g P.T) | (i : L) ≠ P.g}) (i := ⟨P.g, Set.mem_insert _ _⟩) (by simp)
    have himg : (Subtype.val '' {i : ↥(insert P.g P.T) | (i : L) ≠ P.g}) = P.T := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hne, rfl⟩
        exact hy.resolve_left hne
      · intro hx
        exact ⟨⟨x, Set.mem_insert_of_mem _ hx⟩, fun h => P.hg_notMem (h ▸ hx), rfl⟩
    rw [himg] at h1
    intro halgF
    exact h1 ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K P.T)
      (IntermediateField.adjoin K P.T) L).mpr halgF)
  have halg : ∀ y : L, IsAlgebraic (Algebra.adjoin K (insert P.g P.T)) y := by
    intro y
    have h1 : IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : ↥(insert P.g P.T) → L))) y :=
      P.hbasis.isAlgebraic.isAlgebraic y
    refine h1.tower_top_of_subalgebra_le (Algebra.adjoin_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact i.2
  -- the curve `L / F(g)`
  let φ : F[X] →ₐ[F] L := Polynomial.aeval P.g
  letI : Algebra F[X] L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower F F[X] L := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hφ_inj : Function.Injective (algebraMap F[X] L) := transcendental_iff_injective.mp htr
  let K0 := FractionRing F[X]
  let ιK0 : K0 →+* L := IsFractionRing.lift hφ_inj
  letI : Algebra K0 L := ιK0.toAlgebra
  haveI : IsScalarTower F[X] K0 L := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hφ_inj p).symm
  have hφX : algebraMap F[X] L Polynomial.X = P.g := Polynomial.aeval_X _
  have hφC : ∀ c : F, algebraMap F[X] L (Polynomial.C c) = (c : L) := fun c =>
    Polynomial.aeval_C _ c
  haveI : FiniteDimensional K0 L := by
    have halgFX : ∀ y : L, IsAlgebraic F[X] y := by
      intro y
      let φK : F[X] →ₐ[K] L := φ.restrictScalars K
      have hle : Algebra.adjoin K (insert P.g P.T) ≤ φK.range := by
        refine Algebra.adjoin_le ?_
        rintro x (rfl | hx)
        · exact ⟨Polynomial.X, hφX⟩
        · exact ⟨Polynomial.C ⟨x, IntermediateField.subset_adjoin K P.T hx⟩, hφC _⟩
      have h2 : IsAlgebraic φK.range y := (halg y).tower_top_of_subalgebra_le hle
      exact IsAlgebraic.of_ringHom_of_comp_eq (f := φK.rangeRestrict) (g := RingHom.id L)
        (a := y) h2 φK.rangeRestrict_surjective Function.injective_id (by ext <;> rfl)
    have hint : ∀ y : L, IsIntegral K0 y := fun y =>
      isAlgebraic_iff_isIntegral.mp ((IsFractionRing.isAlgebraic_iff F[X] K0 L).mp (halgFX y))
    haveI : Finite S := hSfin.to_subtype
    haveI : FiniteDimensional K0 (IntermediateField.adjoin K0 S) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => hint y
    have hall : ∀ y ∈ IntermediateField.adjoin K S, y ∈ IntermediateField.adjoin K0 S := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
      | algebraMap c =>
        have hc : algebraMap K L c =
            algebraMap K0 L (algebraMap F[X] K0 (Polynomial.C (algebraMap K F c))) := by
          rw [← IsScalarTower.algebraMap_apply F[X] K0 L, hφC]
          rfl
        rw [hc]
        exact IntermediateField.algebraMap_mem _ _
      | add x y _ _ hx hy => exact add_mem hx hy
      | inv x _ hx => exact inv_mem hx
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have htop : IntermediateField.adjoin K0 S = ⊤ :=
      eq_top_iff.mpr fun y _ => hall y (hS ▸ IntermediateField.mem_top)
    haveI : FiniteDimensional K0 ↥(⊤ : IntermediateField K0 L) := htop ▸ inferInstance
    exact LinearEquiv.finiteDimensional
      (IntermediateField.topEquiv (F := K0) (E := L)).toLinearEquiv
  have hgX : algebraMap P.O L g₀ = algebraMap F[X] L Polynomial.X := hg₀g.trans hφX.symm
  -- residue field algebraic over `F`
  have hres : ∀ x : P.O, ∃ p : F[X], p.Monic ∧
      Polynomial.aeval x p ∈ IsLocalRing.maximalIdeal P.O := by
    intro x
    obtain ⟨p, hp, y, hy, hyp⟩ := P.hres_alg x
    refine ⟨p, hp, ?_⟩
    have : Polynomial.aeval x p = y := hinj (by
      rw [hyp]; exact (Polynomial.aeval_algebraMap_apply L x p).symm)
    rw [this]; exact hy
  -- (c) essential finiteness over `F`, then over `K`
  obtain ⟨S₀, -, hEFT_F⟩ := exists_essFinite_over_field (F := F) (L := L) hg₀ hgX
  have hτF : τ ∈ F := IntermediateField.subset_adjoin K P.T (hT ▸ Set.mem_singleton τ)
  let t₀ : P.O := algebraMap F P.O ⟨τ, hτF⟩
  have ht₀ : algebraMap P.O L t₀ = τ := hφO ⟨τ, hτF⟩
  have hιaeval : ∀ p : K[X], algebraMap P.O L (Polynomial.aeval t₀ p) = Polynomial.aeval τ p :=
    fun p => by rw [← Polynomial.aeval_algebraMap_apply, ht₀]
  have hF : ∀ c : F, ∃ d ∈ Algebra.adjoin K ({t₀} : Set P.O),
      d ∉ IsLocalRing.maximalIdeal P.O ∧
      d * algebraMap F P.O c ∈ Algebra.adjoin K ({t₀} : Set P.O) := by
    intro c
    have hc : (c : L) ∈ IntermediateField.adjoin K ({τ} : Set L) := hT ▸ c.2
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp hc
    by_cases hs0 : s = 0
    · have hc0 : c = 0 := Subtype.ext (by rw [hrs, hs0, div_zero]; rfl)
      refine ⟨1, Subalgebra.one_mem _, fun h => (IsLocalRing.maximalIdeal.isMaximal P.O).ne_top
        ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [hc0, map_zero, mul_zero]; exact Subalgebra.zero_mem _
    · rw [Algebra.adjoin_singleton_eq_range_aeval] at hr hs
      obtain ⟨pr, hpr⟩ := hr
      obtain ⟨ps, hps⟩ := hs
      have hsF : s ∈ IntermediateField.adjoin K P.T := by
        rw [hT, ← hps]
        exact IntermediateField.algebra_adjoin_le_adjoin K _
          (Polynomial.aeval_mem_adjoin_singleton K τ)
      obtain ⟨w', hw'u, hw'⟩ := P.hT_units s hsF hs0
      have hd : Polynomial.aeval t₀ ps = w' := hinj (by rw [hιaeval, hw']; exact hps)
      refine ⟨Polynomial.aeval t₀ ps, Polynomial.aeval_mem_adjoin_singleton K t₀,
        fun h => (IsLocalRing.mem_maximalIdeal _).mp h (hd ▸ hw'u), ?_⟩
      have : Polynomial.aeval t₀ ps * algebraMap F P.O c = Polynomial.aeval t₀ pr := hinj (by
        rw [map_mul, hιaeval, hιaeval, hφO, hrs]
        rw [show (Polynomial.aeval τ) ps = s from hps, show (Polynomial.aeval τ) pr = r from hpr,
          mul_div_cancel₀ _ hs0])
      rw [this]; exact Polynomial.aeval_mem_adjoin_singleton K t₀
  have hEFT_K := essFinite_descent (K := K) (F := F) t₀ hF (S₀ : Set P.O) hEFT_F
  rw [← Finset.coe_insert] at hEFT_K
  -- (b) transverse derivation
  obtain ⟨E, hEX⟩ := exists_derivation_X_eq_one (F := F) (L := L)
  let EK : Derivation K L L := E.restrictScalars K
  have hEK : ∀ x : L, EK x = E x := fun x => rfl
  have hEKne : EK ≠ 0 := fun h => by
    have h1 := hEK (algebraMap F[X] L Polynomial.X)
    rw [h, hEX] at h1
    exact zero_ne_one h1
  have hEKF : ∀ c : F, EK (algebraMap P.O L (algebraMap F P.O c)) = 0 := fun c => by
    rw [hφO, hEK]
    exact E.map_algebraMap c
  have hTr : DimTwoDivisor.IsTransverse P.O EK :=
    (P.transverse_or_tangential hEKne).resolve_right (not_isTangential_of_vanish hres hEKF)
  obtain ⟨c', -, Y, -, hYunit⟩ := hTr.forall_irreducible
  -- (a) normalised tangential derivation
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  obtain ⟨G, w, a, m, u, hGw, hGm, hGϖ, hGX⟩ := exists_normalized_tangential hX hϖ
  obtain ⟨yu, hyu⟩ := hYunit ϖ hϖ
  -- (d) stable finitely generated subalgebra
  let S₂ : Finset P.O :=
    {ϖ, w, a, (u : P.O), ((u⁻¹ : P.Oˣ) : P.O), (yu : P.O), ((yu⁻¹ : P.Oˣ) : P.O)}
  obtain ⟨B, hBfg, hS₀B, hS₂B, hGB, hYB⟩ :=
    exists_stable_subalgebra (insert t₀ S₀) hEFT_K G Y S₂
  have hϖB : ϖ ∈ B := hS₂B (by simp [S₂])
  have hwB : w ∈ B := hS₂B (by simp [S₂])
  have haB : a ∈ B := hS₂B (by simp [S₂])
  have huB : (u : P.O) ∈ B := hS₂B (by simp [S₂])
  have huiB : ((u⁻¹ : P.Oˣ) : P.O) ∈ B := hS₂B (by simp [S₂])
  have hyuB : (yu : P.O) ∈ B := hS₂B (by simp [S₂])
  have hyuiB : ((yu⁻¹ : P.Oˣ) : P.O) ∈ B := hS₂B (by simp [S₂])
  let GB : Derivation K B B := restrictSubalgebra G B hGB
  let YB : Derivation K B B := restrictSubalgebra Y B hYB
  -- (e) point
  haveI : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType B).mp hBfg
  let I : Ideal B := Ideal.comap B.val (IsLocalRing.maximalIdeal P.O)
  have hI : I ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal P.O).ne_top
    ((Ideal.eq_top_iff_one _).mpr (show B.val 1 ∈ _ from (Ideal.eq_top_iff_one I).mp h))
  obtain ⟨ρ, hρ⟩ := exists_point_of_finiteType (K := K) I hI
  -- (f) Taylor injectivity
  have htrF : Algebra.trdeg K F ≤ 1 :=
    trdeg_adjoin_le_one (hT ▸ Set.subsingleton_singleton)
  have hrel := exists_residue_relation (K := K) (F := F) htrF hres G hGm hGw
  have hGBw : GB ⟨w, hwB⟩ = 1 := Subtype.ext hGw
  have hinjB : ∀ b : B, b ∉ I → ∃ n : ℕ, ρ (GB^[n] b) ≠ 0 := by
    refine exists_iterate_ne_zero GB ρ hGBw I hρ (fun b hb => hGm _ hb) fun b hb => ?_
    obtain ⟨d, q, hq0, hsum⟩ := hrel (b : P.O) hb
    refine ⟨d, q, hq0, ?_⟩
    change B.val _ ∈ IsLocalRing.maximalIdeal P.O
    simp only [map_sum, map_mul, map_pow, ← Polynomial.aeval_algHom_apply]
    exact hsum
  -- (g) assemble
  have hYBϖ : ρ (YB ⟨ϖ, hϖB⟩) ≠ 0 := by
    have h1 : YB ⟨ϖ, hϖB⟩ * ⟨((yu⁻¹ : P.Oˣ) : P.O), hyuiB⟩ = 1 :=
      Subtype.ext (by
        change Y ϖ * ((yu⁻¹ : P.Oˣ) : P.O) = 1
        rw [← hyu]; exact Units.mul_inv yu)
    have h2 := congrArg ρ h1
    rw [map_mul, map_one] at h2
    exact left_ne_zero_of_mul_eq_one h2
  exact ⟨{
    B := B, G := G, Y := Y, GB := GB, YB := YB
    hGB := fun b => rfl
    hYB := fun b => rfl
    ϖ := ⟨ϖ, hϖB⟩
    hϖ := hϖ
    a := ⟨a, haB⟩
    hGϖ := Subtype.ext hGϖ
    m := m
    u := ⟨u, huB⟩
    uinv := ⟨((u⁻¹ : P.Oˣ) : P.O), huiB⟩
    hu := Subtype.ext (Units.mul_inv u)
    hGX := hGX
    hGm := hGm
    ρ := ρ
    hρm := fun b hb => hρ b hb
    hYϖ := hYBϖ
    hEFT := fun x => by
      obtain ⟨b, hb, h, hh, hhm, hhx⟩ := hEFT_K x
      exact ⟨⟨b, Algebra.adjoin_le hS₀B hb⟩, ⟨h, Algebra.adjoin_le hS₀B hh⟩, hhm, hhx⟩
    hinj := fun b hb => hinjB b hb }⟩

end DimTwoFlowBox

end Saari.EqualMass
