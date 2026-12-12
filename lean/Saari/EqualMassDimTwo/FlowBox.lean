import Saari.EqualMassDimTwo.FlowBoxTaylor
import Saari.EqualMassDimTwo.FlowBoxFinite
import Saari.EqualMassDimTwo.TangentFlowBox
import Saari.EqualMassDimTwo.Trdeg

/-!
# Equal-Mass (`no_dim_two`): the tangential flow box at a divisorial place (`0 sorry`)

`saari_equal_mass.tex` Section 4.2. At a tangential divisorial place `P` of a finitely generated field
`L / K` of transcendence degree two (`P.T = {τ}`), the physical-time derivation `X` has an exact formal
flow box: an embedding `emb : L → K((ξ))((z))` with `X = z^{-m} ∂_ξ` coefficientwise and
`z`-order = divisorial valuation. This instantiates `DimTwoTangent.TangentFlowBox K (LaurentSeries K) X`
(coefficient field `F = K((ξ))`, `d = d/dξ`, constants `K`).

NOTE on the field `κ` of `TangentFlowBox`: it is instantiated by `⊥` (the constants). The image of the
residue field of the divisor in `K((ξ))` is in general NOT stable under `∂_ξ` when `m ≠ 0`
(`∂_ξ = θ · (algebraic derivation)` with `θ' = θ² r(u G(u⁻¹) - m a)`, a holonomy factor that is usually
transcendental); the precise leading-coefficient statement is clause 4 of
`FlowBoxData.exists_flowBox`, re-exported in `exists_tangentFlowBox_leading`.
-/

namespace Saari.EqualMass

namespace DimTwoFlowBox

open DimTwoTangent

universe u v

section Generic

variable {K : Type v} {L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]

omit [CharZero K] in
lemma algebraMap_laurent (c : K) :
    algebraMap K (LaurentSeries K) c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

/-- The coefficient field `K((ξ))` with `d = d/dξ` (the function `laurentDeriv K`, repackaged for
the `Algebra`-induced module structure used by `FlowCoeff`). -/
noncomputable def laurentFlowCoeff (K : Type v) [Field K] [CharZero K] :
    FlowCoeff K (LaurentSeries K) where
  d := @Derivation.mk K (LaurentSeries K) (LaurentSeries K) _ _ _ _ _ Algebra.toModule
    (@LinearMap.mk K K _ _ (RingHom.id K) (LaurentSeries K) (LaurentSeries K) _ _
      Algebra.toModule Algebra.toModule
      ⟨fun f => laurentDeriv K f, fun f g => (laurentDeriv K).map_add f g⟩
      (fun c f => by
        have h0 : laurentDeriv K (HahnSeries.C c) = 0 :=
          (laurentDeriv_eq_zero_iff K _).mpr ⟨c, rfl⟩
        simp only [Algebra.smul_def, algebraMap_laurent, RingHom.id_apply]
        rw [(laurentDeriv K).leibniz, h0]
        simp))
    (laurentDeriv K).map_one_eq_zero
    (fun a b => (laurentDeriv K).leibniz a b)
  ξ := HahnSeries.single 1 1
  d_ξ := laurentDeriv_X K
  const := fun x hx => by
    obtain ⟨c, rfl⟩ := (laurentDeriv_eq_zero_iff K x).mp hx
    exact ⟨c, algebraMap_laurent c⟩

lemma laurentFlowCoeff_d (f : LaurentSeries K) :
    (laurentFlowCoeff K).d f = laurentDeriv K f := rfl

/-- A `TangentFlowBox` from an embedding with `X = z^{-m} ∂_ξ` (with `κ = ⊥`). -/
noncomputable def tangentFlowBoxOfEmb {X : Derivation K L L} (m : ℤ)
    (emb : L →+* LaurentSeries (LaurentSeries K))
    (hc : ∀ c : K, emb (algebraMap K L c) = HahnSeries.C (HahnSeries.C c))
    (hX : ∀ (f : L) (n : ℤ), (emb (X f)).coeff n = laurentDeriv K ((emb f).coeff (n + m))) :
    TangentFlowBox K (LaurentSeries K) X where
  toFlowCoeff := laurentFlowCoeff K
  m := m
  emb := emb
  emb_const := fun c => by rw [hc, algebraMap_laurent]
  emb_X := fun f n => by
    rw [laurentFlowCoeff_d]
    exact hX f n
  κ := ⊥
  κ_d := fun x hx => by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    have : (laurentFlowCoeff K).d (algebraMap K (LaurentSeries K) c) = 0 := by
      rw [laurentFlowCoeff_d, algebraMap_laurent]
      exact (laurentDeriv_eq_zero_iff K _).mpr ⟨c, rfl⟩
    rw [this]; exact zero_mem _
  κ_alg := fun x hx y _ hdx => by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    refine absurd ?_ hdx
    rw [laurentFlowCoeff_d, algebraMap_laurent]
    exact (laurentDeriv_eq_zero_iff K _).mpr ⟨c, rfl⟩

variable [IsAlgClosed K]

/-- **Tangential flow box (`0 sorry`).** At a tangential divisorial place of a finitely generated
field of transcendence degree two. -/
theorem exists_tangentFlowBox (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) :
    ∃ FB : TangentFlowBox K (LaurentSeries K) X,
      (∀ g, FB.d g = laurentDeriv K g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      ∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O L f)).orderTop = ((k : ℤ) : WithTop ℤ) := by
  obtain ⟨FD⟩ := exists_flowBoxData P hfg hT hX
  obtain ⟨emb, hc, hXe, hord, -⟩ := FD.exists_flowBox
  exact ⟨tangentFlowBoxOfEmb FD.m emb hc hXe, fun g => laurentFlowCoeff_d g, rfl, rfl, hord⟩

/-- The same flow box together with the leading-coefficient description (clause 4 of
`FlowBoxData.exists_flowBox`): on the finitely generated subalgebra `B ⊆ P.O` the `z⁰`-coefficient is a
ring hom `r : B → K⟦ξ⟧` with `r(b)(0) = ρ b` and `∂_ξ r(b) = θ · r(G b)`, `G = ϖ^m u X`. -/
theorem exists_tangentFlowBox_leading (P : DimTwoDivisor.DivisorialPlace K L)
    (hfg : ∃ S : Set L, S.Finite ∧ IntermediateField.adjoin K S = ⊤)
    {τ : L} (hT : P.T = {τ})
    {X : Derivation K L L} (hX : DimTwoDivisor.IsTangential P.O X) :
    ∃ (FD : FlowBoxData K (O := P.O) X) (FB : TangentFlowBox K (LaurentSeries K) X),
      (∀ g, FB.d g = laurentDeriv K g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.m = FD.m ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      ∃ (r : FD.B →+* PowerSeries K) (θ : (PowerSeries K)ˣ),
        (∀ b : FD.B, (FB.emb (algebraMap P.O L (b : P.O))).coeff 0 =
          HahnSeries.ofPowerSeries ℤ K (r b)) ∧
        (∀ b : FD.B, PowerSeries.constantCoeff (r b) = FD.ρ b) ∧
        (∀ b : FD.B, PowerSeries.derivative (R := K) (r b) = (θ : PowerSeries K) * r (FD.GB b)) := by
  obtain ⟨FD⟩ := exists_flowBoxData P hfg hT hX
  obtain ⟨emb, hc, hXe, hord, r, θ, h1, h2, h3, -⟩ := FD.exists_flowBox
  exact ⟨FD, tangentFlowBoxOfEmb FD.m emb hc hXe, fun g => laurentFlowCoeff_d g, rfl, rfl, hord, r, θ, h1, h2, h3⟩

end Generic

end DimTwoFlowBox

/-- **Tangential flow box of a surface model (`0 sorry`).** Every tangential divisorial place of the
core phase field `ℂ(x)` of a `DimTwoSurfaceModel` carries an exact flow box for the Newtonian
derivation: `emb : ℂ(x) → ℂ((ξ))((z))`, `D = z^{-m} ∂_ξ`, `z`-order = divisorial valuation. -/
theorem DimTwoSurfaceModel.exists_tangentFlowBox (M : DimTwoSurfaceModel)
    (P : DimTwoDivisor.DivisorialPlace ℂ M.core.L)
    (hX : DimTwoDivisor.IsTangential P.O M.core.D) :
    ∃ FB : DimTwoTangent.TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      ∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O M.core.L f)).orderTop = ((k : ℤ) : WithTop ℤ) := by
  obtain ⟨τ, hT⟩ := M.divisorialPlace_T_singleton P
  exact DimTwoFlowBox.exists_tangentFlowBox P
    ⟨Set.range M.core.x, Set.finite_range _, M.core_fg⟩ hT hX

end Saari.EqualMass
