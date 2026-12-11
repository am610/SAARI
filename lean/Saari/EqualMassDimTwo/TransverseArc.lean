import Saari.EqualMassDimTwo.DivisorModel
import Saari.EqualMassDimTwo.Transverse
import Saari.EqualMassDimTwo.Indep

/-!
# Equal-Mass (`no_dim_two`, D2.3 → D2.4): Laurent phase arcs at transverse divisors

* `DimTwoSurfaceModel.laurentArcOfHom`: an injective ring hom `φ : M.L →+* κ((X))` that is
  compatible with constants and satisfies the chain rule `φ (D f) = φ t * d/dX (φ f)` yields a
  `LaurentPhaseArc κ` (the dimension-two copy of `DimOneCurveModel.laurentArc`).
* `DimTwoSurfaceModel.exists_laurentPhaseArc_of_transverse`: a DVR `O` of `M.L` at which `M.D`
  is transverse carries such an arc over an algebraically closed coefficient field.
* `DimTwoSurfaceModel.compPot_regular_of_transverse`: under the named hypothesis
  `NoThreeOrMoreZeros κ` (for algebraically closed characteristic-zero `κ ⊇ ℂ`), every
  complementary potential lies in the valuation ring of every transverse divisorial place.
* `DimTwoSurfaceModel.exists_tangential_pole_place`: some complementary potential has a pole at a
  divisorial place at which `M.D` is tangential (forced tangency).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

set_option linter.unusedSectionVars false

namespace Saari.EqualMass

open DimTwoDivisor DimTwoIndep DimTwoBridge

namespace DimTwoSurfaceModel

/-! ## 1. The arc of a compatible Laurent embedding -/

section Arc

variable (M : DimTwoSurfaceModel) {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- A ring hom into `κ((X))` compatible with constants commutes with polynomial evaluation. -/
lemma map_aeval_of_const {n : ℕ} (φ : M.L →+* LaurentSeries κ)
    (hC : ∀ c : ℂ, φ (algebraMap ℂ M.L c) = HahnSeries.C (algebraMap ℂ κ c))
    (x : Fin n → M.L) (P : MvPolynomial (Fin n) ℂ) :
    φ (MvPolynomial.aeval x P) =
      MvPolynomial.aeval (fun i => φ (x i)) (MvPolynomial.map (algebraMap ℂ κ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C, hC,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X,
      MvPolynomial.aeval_X]

/-- **Laurent phase arc of a compatible embedding (`0 sorry`).** The dimension-two analogue of
`DimOneCurveModel.laurentArc`: `τ_inv = φ t` where `φ (D f) = φ t * d/dX (φ f)`. -/
noncomputable def laurentArcOfHom (φ : M.L →+* LaurentSeries κ)
    (hinj : Function.Injective φ)
    (hC : ∀ c : ℂ, φ (algebraMap ℂ M.L c) = HahnSeries.C (algebraMap ℂ κ c))
    (t : M.L) (hchain : ∀ f : M.L, φ (M.D f) = φ t * derivLaurent (φ f)) :
    LaurentPhaseArc κ where
  U0 := M.U0
  L0 := M.L0
  hU0_sq := M.hU0_sq
  hUL_pos := M.hUL_pos
  τ_inv := φ t
  hτ_ne := fun h0 => M.D_ne_zero (Derivation.ext fun f => hinj (by
    rw [hchain, h0, zero_mul]; simp))
  x := fun k => φ (M.x k)
  Z := fun e => φ (M.Z e)
  r := fun e => φ (M.r e)
  hZ_def := fun e => by rw [M.hZ_def e, M.map_aeval_of_const φ hC]
  hr_def := fun e => by rw [M.hr_def e]
  hZr_inv := fun e => by rw [← map_pow, ← map_mul, M.hZr_inv e, map_one]
  hZ_sum := by rw [← map_sum, M.hZ_sum, map_ofNat]
  hZ_gram := by rw [← M.map_aeval_of_const φ hC, M.hZ_gram, map_zero]
  hr_sum := by rw [← map_sum, M.hr_sum, hC]
  hx0_r13 := by rw [← map_mul, M.hx0_r13, map_one]
  hKin := by
    rw [← MvPolynomial.map_map, ← M.map_aeval_of_const φ hC, M.hKin, hC]
  hAng := by
    rw [← MvPolynomial.map_map, ← M.map_aeval_of_const φ hC, M.hAng, hC]
  hODE := fun k => by rw [← hchain, M.hODE k, M.map_aeval_of_const φ hC]

end Arc

/-! ## 2. Transverse discrete valuation rings -/

section Transverse

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (M : DimTwoSurfaceModel) {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra ℂ O] [Algebra O M.L] [IsScalarTower ℂ O M.L]
  [IsFractionRing O M.L]

/-- **Transverse divisor ⇒ Laurent phase arc (`0 sorry`).** If the Newtonian derivation is
transverse to the DVR `O` of the phase field, then for every uniformizer `ϖ` there are an
algebraically closed characteristic-zero coefficient field `κ ⊇ O ⧸ 𝔪`, an injective ring hom
`φ : M.L →+* κ((X))` with `φ ϖ = X`, orders equal to valuations on `O`, the chain rule, and a
`LaurentPhaseArc κ` whose coordinates are the `φ`-images of those of `M`. -/
theorem exists_laurentPhaseArc_of_transverse (hT : IsTransverse O M.D) {ϖ : O}
    (hϖ : Irreducible ϖ) :
    ∃ (κ : Type) (_ : Field κ) (_ : CharZero κ) (_ : IsAlgClosed κ) (_ : Algebra ℂ κ)
      (ρ : O →ₐ[ℂ] κ) (φ : M.L →+* LaurentSeries κ) (A : LaurentPhaseArc κ),
      (∀ x : O, ρ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal O) ∧
      Function.Injective φ ∧
      (∀ c : ℂ, φ (algebraMap ℂ M.L c) = HahnSeries.C (algebraMap ℂ κ c)) ∧
      φ (algebraMap O M.L ϖ) = HahnSeries.single (1 : ℤ) (1 : κ) ∧
      (∀ f : O, ∃ g : PowerSeries κ,
        φ (algebraMap O M.L f) = HahnSeries.ofPowerSeries ℤ κ g ∧
        PowerSeries.constantCoeff g = ρ f ∧
        g.order = IsDiscreteValuationRing.addVal O f) ∧
      (∀ f : M.L, φ (M.D f) = φ (M.D (algebraMap O M.L ϖ)) * derivLaurent (φ f)) ∧
      A.U0 = M.U0 ∧ A.L0 = M.L0 ∧
      A.τ_inv = φ (M.D (algebraMap O M.L ϖ)) ∧
      (∀ k : Fin 17, A.x k = φ (M.x k)) ∧
      (∀ e : Fin 6, A.Z e = φ (M.Z e)) ∧
      (∀ e : Fin 6, A.r e = φ (M.r e)) := by
  obtain ⟨κ, iF, iC, iA, iAlg, ρ, ψ, hρ, hψ_inj, hψ_ϖ, hψ_val, hψ_chain⟩ :=
    hT.exists_algClosed_laurent_embedding hϖ
  let φ : M.L →+* LaurentSeries κ :=
    ((fracPSToLaurentAlgEquiv (κ := κ)).toRingEquiv.toRingHom).comp (ψ : M.L →+* _)
  have hφ : ∀ f : M.L, φ f = fracPSToLaurentAlgEquiv (ψ f) := fun _ => rfl
  have hinj : Function.Injective φ := fun a b hab =>
    hψ_inj (fracPSToLaurentAlgEquiv.injective (by rw [← hφ, ← hφ, hab]))
  have hC : ∀ c : ℂ, φ (algebraMap ℂ M.L c) = HahnSeries.C (algebraMap ℂ κ c) := by
    intro c
    rw [hφ, ψ.commutes,
      IsScalarTower.algebraMap_apply ℂ (PowerSeries κ) (FractionRing (PowerSeries κ)),
      fracPSToLaurentAlgEquiv_algebraMap, PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C]
  have hchain : ∀ f : M.L,
      φ (M.D f) = φ (M.D (algebraMap O M.L ϖ)) * derivLaurent (φ f) := by
    intro f
    rw [hφ, hφ, hφ, hψ_chain f, map_mul, fracPSToLaurentAlgEquiv_derivFracPS]
  refine ⟨κ, iF, iC, iA, iAlg, ρ, φ,
    M.laurentArcOfHom φ hinj hC (M.D (algebraMap O M.L ϖ)) hchain,
    hρ, hinj, hC, ?_, ?_, hchain, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · rw [hφ, hψ_ϖ, fracPSToLaurentAlgEquiv_algebraMap, HahnSeries.ofPowerSeries_X]
  · intro f
    obtain ⟨g, hg, hg0, hgo⟩ := hψ_val f
    exact ⟨g, by rw [hφ, hg, fracPSToLaurentAlgEquiv_algebraMap], hg0, hgo⟩

omit [IsScalarTower ℂ O M.L] in
/-- **Sign compatibility of the valuation with the arc order.** If `φ` sends the maximal ideal
of `O` into power series without constant term, then every `f` whose image has nonnegative
order lies in `O`. -/
theorem mem_of_orderTop_nonneg {κ : Type*} [Field κ] (φ : M.L →+* LaurentSeries κ)
    (hval : ∀ f : O, f ∈ IsLocalRing.maximalIdeal O → ∃ g : PowerSeries κ,
      φ (algebraMap O M.L f) = HahnSeries.ofPowerSeries ℤ κ g ∧
      PowerSeries.constantCoeff g = 0)
    (f : M.L) (hf : ((0 : ℤ) : WithTop ℤ) ≤ (φ f).orderTop) :
    ∃ y : O, algebraMap O M.L y = f := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [map_zero, hf0]⟩
  rcases ValuationRing.isInteger_or_isInteger O f with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨y, hy⟩
  by_cases hu : IsUnit y
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨((u⁻¹ : Oˣ) : O), ?_⟩
    have h1 : algebraMap O M.L (u : O) * algebraMap O M.L ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [← inv_eq_of_mul_eq_one_right h1, hy, inv_inv]
  · exfalso
    obtain ⟨g, hg, hg0⟩ := hval y ((IsLocalRing.mem_maximalIdeal y).mpr hu)
    have hf' : (0 : WithTop ℤ) ≤ (φ f).orderTop := hf
    obtain ⟨h, hh⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hf'
    have hmul : φ f * φ (algebraMap O M.L y) = 1 := by
      rw [hy, ← map_mul, mul_inv_cancel₀ hf0, map_one]
    rw [hh, hg, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ κ)] at hmul
    have hgh : h * g = 1 := HahnSeries.ofPowerSeries_injective hmul
    have hc := congrArg PowerSeries.constantCoeff hgh
    rw [map_mul, hg0, mul_zero, map_one] at hc
    exact zero_ne_one hc

/-- The complementary edge of the first edge of pair `j` is the second edge of pair `j`. -/
lemma complEdge_pairEdgeA (j : Fin 3) : complEdge (pairEdgeA j) = pairEdgeB j := by
  fin_cases j <;> rfl

/-- **D2.4 on the surface model, DVR form (`0 sorry`).** Under `NoThreeOrMoreZeros κ` for
algebraically closed characteristic-zero `κ ⊇ ℂ`, every complementary potential
`C_j = compPot M j` lies in every DVR `O` of the phase field at which the Newtonian derivation
is transverse (nonnegative valuation). -/
theorem compPot_mem_of_transverse
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (hT : IsTransverse O M.D) (j : Fin 3) :
    ∃ y : O, algebraMap O M.L y = compPot M j := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨κ, iF, iC, iA, iAlg, ρ, φ, A, hρ, -, -, -, hval, -, -, -, -, -, -, hr⟩ :=
    M.exists_laurentPhaseArc_of_transverse hT hϖ
  have hreg := transverse_potential_regular_of_embedding (@H3 κ iF iC iA iAlg) φ M.r A
    (fun e => (hr e).symm) (pairEdgeA j)
  rw [complEdge_pairEdgeA] at hreg
  refine M.mem_of_orderTop_nonneg φ (fun f hf => ?_) _ hreg
  obtain ⟨g, hg, hg0, -⟩ := hval f
  exact ⟨g, hg, by rw [hg0]; exact (hρ f).mpr hf⟩

end Transverse

/-! ## 3. Divisorial places: regularity at transverse places and forced tangency -/

section Places

variable (M : DimTwoSurfaceModel)

/-- **Complementary potentials are regular at transverse divisorial places (`0 sorry`).** -/
theorem compPot_regular_of_transverse
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (P : DivisorialPlace ℂ M.L) (hT : IsTransverse P.O M.D) (j : Fin 3) :
    ∃ y : P.O, algebraMap P.O M.L y = compPot M j :=
  M.compPot_mem_of_transverse H3 hT j

/-- A divisorial place at which some complementary potential has a pole is not transverse. -/
theorem not_transverse_of_compPot_pole
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (P : DivisorialPlace ℂ M.L) (j : Fin 3)
    (hpole : ∀ y : P.O, algebraMap P.O M.L y ≠ compPot M j) :
    ¬ IsTransverse P.O M.D := fun hT => by
  obtain ⟨y, hy⟩ := M.compPot_regular_of_transverse H3 P hT j
  exact hpole y hy

/-- **Forced tangency (`0 sorry`).** If the phase field is generated by the jet coordinates,
then under `NoThreeOrMoreZeros` some complementary potential `C_j` has a pole at a divisorial
place (`P.g = C_j⁻¹ ∈ 𝔪_P`, `C_j ∉ P.O`) at which the Newtonian derivation is tangential. -/
theorem exists_tangential_pole_place
    (hfg : IntermediateField.adjoin ℂ (Set.range M.x) = ⊤)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ) :
    ∃ (j : Fin 3) (P : DivisorialPlace ℂ M.L),
      Transcendental ℂ (compPot M j) ∧
      P.g = (compPot M j)⁻¹ ∧
      (∀ y : P.O, algebraMap P.O M.L y ≠ compPot M j) ∧
      ¬ IsTransverse P.O M.D ∧
      IsTangential P.O M.D := by
  obtain ⟨j, hj⟩ := exists_compPot_nonconst M
  obtain ⟨P, hPg, hP⟩ := M.exists_divisorialPlace hfg (compPot M j) hj
  have hpole : ∀ y : P.O, algebraMap P.O M.L y ≠ compPot M j := by
    intro y hy
    refine P.inv_g_notMem y ?_
    rw [hPg, inv_inv, hy]
  have hnT := M.not_transverse_of_compPot_pole H3 P j hpole
  exact ⟨j, P, transcendental_of_ne_algebraMap _ hj, hPg, hpole, hnT, hP.resolve_left hnT⟩

/-- **Forced tangency with the normalized-derivation data (`0 sorry`).** The place of
`exists_tangential_pole_place` together with the conclusion of `IsTangential.exists_normalized`:
`D₀ = c • D` preserves `P.O` and `𝔪`, induces a nonzero residue derivation `δ`, and acts on the
`j`-th graded piece as `δ + j ā`. -/
theorem exists_tangential_pole_place_normalized
    (hfg : IntermediateField.adjoin ℂ (Set.range M.x) = ⊤)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ) :
    ∃ (j : Fin 3) (P : DivisorialPlace ℂ M.L),
      P.g = (compPot M j)⁻¹ ∧
      (∀ y : P.O, algebraMap P.O M.L y ≠ compPot M j) ∧
      IsTangential P.O M.D ∧
      ∃ (c : M.L) (D₀ : Derivation ℂ P.O P.O), c ≠ 0 ∧
        (∀ f : P.O, algebraMap P.O M.L (D₀ f) = c * M.D (algebraMap P.O M.L f)) ∧
        (∀ f ∈ IsLocalRing.maximalIdeal P.O, D₀ f ∈ IsLocalRing.maximalIdeal P.O) ∧
        (∃ f : P.O, IsUnit (D₀ f)) ∧
        (∃ δ : Derivation ℂ (P.O ⧸ IsLocalRing.maximalIdeal P.O)
            (P.O ⧸ IsLocalRing.maximalIdeal P.O),
          δ ≠ 0 ∧ ∀ f : P.O, δ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (D₀ f)) ∧
        ∀ ϖ : P.O, Irreducible ϖ → ∃ a : P.O, D₀ ϖ = ϖ * a ∧
          (∀ (n : ℕ) (f : P.O), D₀ (ϖ ^ n * f) = ϖ ^ n * (D₀ f + (n : P.O) * a * f)) ∧
          ∀ (n : ℤ) (x : M.L), c * M.D (algebraMap P.O M.L ϖ ^ n * x) =
            algebraMap P.O M.L ϖ ^ n * (c * M.D x + (n : M.L) * algebraMap P.O M.L a * x) := by
  obtain ⟨j, P, -, hPg, hpole, -, hT⟩ := M.exists_tangential_pole_place hfg H3
  exact ⟨j, P, hPg, hpole, hT, hT.exists_normalized⟩

/-- **Forced tangency on the finitely generated core `ℂ(x)` (no generation hypothesis).** -/
theorem exists_tangential_pole_place_core
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ) :
    ∃ (j : Fin 3) (P : DivisorialPlace ℂ M.core.L),
      Transcendental ℂ (compPot M.core j) ∧
      P.g = (compPot M.core j)⁻¹ ∧
      (∀ y : P.O, algebraMap P.O M.core.L y ≠ compPot M.core j) ∧
      ¬ IsTransverse P.O M.core.D ∧
      IsTangential P.O M.core.D :=
  M.core.exists_tangential_pole_place M.core_fg H3

/-- The complementary potentials of the core are those of the model. -/
lemma coe_compPot_core (j : Fin 3) :
    M.coreField.val (compPot M.core j) = compPot M j := rfl

end Places

end DimTwoSurfaceModel

end Saari.EqualMass
