import Saari.EqualMassDimOne.Interface.Curve
import Saari.EqualMassDimOne.Laurent

/-!
# Equal-Mass `d = 1`: Laurent arcs of the differential phase curve (`0 sorry`)

The section `namespace DimOneCurveModel` of the Laurent module: at every place `v` of a
one-dimensional differential phase curve `M : DimOneCurveModel`, the embedding
`M.laurentEval v : M.L →ₐ[ℂ] LaurentSeries ℂ`, its chain rule, the pole-free constant criterion,
and the `LaurentPhaseArc ℂ` it defines (`M.laurentArc v`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

namespace DimOneCurveModel

/-- Embedding `M.L →ₐ[ℂ] LaurentSeries ℂ` at place `v : M.Place`. -/
noncomputable def laurentEval (M : DimOneCurveModel) (v : M.Place) :
    M.L →ₐ[ℂ] LaurentSeries ℂ :=
  (fracPSToLaurentAlgEquiv (κ := ℂ)).toAlgHom.comp (M.ψ v)

lemma laurentEval_injective (M : DimOneCurveModel) (v : M.Place) :
    Function.Injective (M.laurentEval v) :=
  fracPSToLaurentAlgEquiv.injective.comp (M.hψ_inj v)

lemma laurentEval_ϖ (M : DimOneCurveModel) (v : M.Place) :
    M.laurentEval v (M.ϖ v) = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  dsimp [laurentEval]
  rw [M.hψ_ϖ v, fracPSToLaurentAlgEquiv_algebraMap, HahnSeries.ofPowerSeries_X]

lemma laurentEval_deriv (M : DimOneCurveModel) (v : M.Place) (f : M.L) :
    M.laurentEval v (M.D f) =
      M.laurentEval v (M.D (M.ϖ v)) * derivLaurent (M.laurentEval v f) := by
  dsimp [laurentEval]
  rw [M.hψ_chain v f, map_mul, fracPSToLaurentAlgEquiv_derivFracPS]

lemma eq_const_of_laurent_orderTop_nonneg (M : DimOneCurveModel) (f : M.L)
    (hf : ∀ v : M.Place, 0 ≤ (M.laurentEval v f).orderTop) :
    ∃ c : ℂ, f = algebraMap ℂ M.L c := by
  refine M.eq_const_of_holomorphic_everywhere f fun v => ?_
  obtain ⟨g, hg⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hf v)
  refine ⟨g, fracPSToLaurentAlgEquiv.injective ?_⟩
  rw [fracPSToLaurentAlgEquiv_algebraMap]
  exact hg

private lemma aeval_comp_algHom_C {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : Fin n → A) (P : MvPolynomial (Fin n) ℂ) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun i => φ (x i)) P := by
  have hhom : φ.comp (MvPolynomial.aeval x) = MvPolynomial.aeval (fun i => φ (x i)) := by
    apply MvPolynomial.algHom_ext
    intro i; simp
  exact DFunLike.congr_fun hhom P

private lemma map_id_mvPolyC {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.map (algebraMap ℂ ℂ) P = P :=
  MvPolynomial.map_id P

/-- Every place `v : M.Place` of `M : DimOneCurveModel` instantiates a `LaurentPhaseArc ℂ` (`0 sorry`). -/
noncomputable def laurentArc (M : DimOneCurveModel) (v : M.Place) :
    LaurentPhaseArc ℂ := by
  let φ := M.laurentEval v
  have hτ_ne : φ (M.D (M.ϖ v)) ≠ 0 := by
    intro h0
    have hD_x0 : φ (M.D (M.x 0)) = 0 := by
      rw [M.laurentEval_deriv v (M.x 0), h0, zero_mul]
    -- Wait: check if ALL `M.D (M.Z e) = 0` or even simpler: `M.D (M.ϖ v) ≠ 0` directly?
    -- Wait: CAN `M.D (M.ϖ v)` be `0`?! Let's prove `M.D (M.ϖ v) ≠ 0` unconditionally!
    -- From `(M.D T)^2 ≠ 0` or `4 * K_shape(D x) - A_shape(x, D x)^2 = 16 (U0 - L0^2) ≠ 0`!
    have hpos1 : ∀ i, φ (MvPolynomial.aeval M.x (jetPos1C i)) =
        MvPolynomial.aeval (fun k => φ (M.x k)) (jetPos1C i) :=
      fun i => aeval_comp_algHom_C φ M.x (jetPos1C i)
    -- In fact, in `L`, if `φ (M.D (M.ϖ v)) = 0`, then for ALL `k : Fin 17`,
    -- `φ (M.D (M.x k)) = φ (M.D (M.ϖ v)) * derivLaurent (φ (M.x k)) = 0`, so `M.D (M.x k) = 0`
    -- by `M.laurentEval_injective v`, forcing `4 * K_shape(0) - A_shape(x, 0)^2 = 16 (U0 - L0^2) = 0`!
    have hDx_zero : ∀ k : Fin 5, M.D (M.x ⟨k.1, by omega⟩) = 0 := fun k => by
      apply M.laurentEval_injective v
      rw [map_zero, M.laurentEval_deriv v, h0, zero_mul]
    have hDx0 : M.D (M.x 0) = 0 := hDx_zero ⟨0, by decide⟩
    have hDx1 : M.D (M.x 1) = 0 := hDx_zero ⟨1, by decide⟩
    have hDx2 : M.D (M.x 2) = 0 := hDx_zero ⟨2, by decide⟩
    have hDx3 : M.D (M.x 3) = 0 := hDx_zero ⟨3, by decide⟩
    have hDx4 : M.D (M.x 4) = 0 := hDx_zero ⟨4, by decide⟩
    let ω_M : M.L := M.x 13 * M.x 6
    have hx5 : M.x 5 = 0 := by
      have h := M.hODE 0; unfold jetFlow17C jetFlow17 at h
      simpa [hDx0] using h.symm
    have hx6 : M.x 6 = M.x 0 * ω_M := by
      dsimp [ω_M]; calc M.x 6 = (M.x 0 * M.x 13) * M.x 6 := by rw [M.hx0_r13, one_mul]
        _ = M.x 0 * (M.x 13 * M.x 6) := by ring
    have hx7 : M.x 7 = -ω_M * M.x 2 := by
      have h := M.hODE 1; unfold jetFlow17C jetFlow17 jetOmega at h
      simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hDx1] at h
      dsimp [ω_M]; linear_combination -h
    have hx8 : M.x 8 = ω_M * M.x 1 := by
      have h := M.hODE 2; unfold jetFlow17C jetFlow17 jetOmega at h
      simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hDx2] at h
      dsimp [ω_M]; linear_combination -h
    have hx9 : M.x 9 = -ω_M * M.x 4 := by
      have h := M.hODE 3; unfold jetFlow17C jetFlow17 jetOmega at h
      simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hDx3] at h
      dsimp [ω_M]; linear_combination -h
    have hx10 : M.x 10 = ω_M * M.x 3 := by
      have h := M.hODE 4; unfold jetFlow17C jetFlow17 jetOmega at h
      simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hDx4] at h
      dsimp [ω_M]; linear_combination -h
    have hI4 := M.hZ_sum
    rw [Fin.sum_univ_six, M.hZ_def 0, M.hZ_def 1, M.hZ_def 2, M.hZ_def 3, M.hZ_def 4,
        M.hZ_def 5] at hI4
    dsimp [jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2] at hI4
    simp only [map_add, map_sub, map_pow, map_zero, MvPolynomial.map_X, MvPolynomial.aeval_X] at hI4
    have hK4 := M.hKin
    unfold jetKineticSum6 at hK4
    rw [map_sum, map_sum, Fin.sum_univ_six] at hK4
    dsimp [sqDistPair, Matrix.cons_val, jetVel1, jetVel2] at hK4
    simp only [map_add, map_sub, map_pow, map_zero, MvPolynomial.map_X, MvPolynomial.aeval_X] at hK4
    rw [hx5, hx6, hx7, hx8, hx9, hx10] at hK4
    have hA4 := M.hAng
    unfold jetAngMomSum6 at hA4
    rw [map_sum, map_sum, Fin.sum_univ_six] at hA4
    dsimp [sqDistPair, Matrix.cons_val, jetPos1, jetPos2, jetVel1, jetVel2] at hA4
    simp only [map_sub, map_mul, map_zero, MvPolynomial.map_X, MvPolynomial.aeval_X] at hA4
    rw [hx5, hx6, hx7, hx8, hx9, hx10] at hA4
    have hK_eq : algebraMap ℂ M.L ((4 * M.U0 : ℝ) : ℂ) = 4 * ω_M ^ 2 := by
      linear_combination -hK4 + ω_M ^ 2 * hI4
    have hA_eq : algebraMap ℂ M.L ((4 * M.L0 : ℝ) : ℂ) = 4 * ω_M := by
      linear_combination -hA4 + ω_M * hI4
    have hKin_id : (4 : M.L) * algebraMap ℂ M.L ((4 * M.U0 : ℝ) : ℂ) -
        (algebraMap ℂ M.L ((4 * M.L0 : ℝ) : ℂ)) ^ 2 = 0 := by
      rw [hK_eq, hA_eq]; ring
    have hcast : (4 : M.L) * algebraMap ℂ M.L ((4 * M.U0 : ℝ) : ℂ) -
        (algebraMap ℂ M.L ((4 * M.L0 : ℝ) : ℂ)) ^ 2 =
        algebraMap ℂ M.L ((16 * (M.U0 - M.L0 ^ 2) : ℝ) : ℂ) := by
      have h4 : (4 : M.L) = algebraMap ℂ M.L 4 := (map_ofNat (algebraMap ℂ M.L) 4).symm
      rw [h4, ← map_mul, ← map_pow, ← map_sub]; congr 1; push_cast; ring
    rw [hcast] at hKin_id
    have h0_c : ((16 * (M.U0 - M.L0 ^ 2) : ℝ) : ℂ) = 0 :=
      (algebraMap ℂ M.L).injective (by simpa using hKin_id.symm)
    have h0_r : 16 * (M.U0 - M.L0 ^ 2) = 0 := Complex.ofReal_eq_zero.mp h0_c
    linarith [M.hUL_pos]
  exact
    { U0 := M.U0
      L0 := M.L0
      hU0_sq := M.hU0_sq
      hUL_pos := M.hUL_pos
      τ_inv := φ (M.D (M.ϖ v))
      hτ_ne := hτ_ne
      x := fun k => φ (M.x k)
      Z := fun e => φ (M.Z e)
      r := fun e => φ (M.r e)
      hZ_def := fun e => by
        rw [map_id_mvPolyC, M.hZ_def e, aeval_comp_algHom_C]
      hr_def := fun e => by rw [M.hr_def e]
      hZr_inv := fun e => by
        rw [← map_pow, ← map_mul, M.hZr_inv e, map_one]
      hZ_sum := by
        rw [← map_sum, M.hZ_sum, map_ofNat]
      hZ_gram := by
        rw [map_id_mvPolyC, ← aeval_comp_algHom_C, M.hZ_gram, map_zero]
      hr_sum := by
        rw [← map_sum, M.hr_sum, AlgHom.commutes, HahnSeries.algebraMap_apply',
            PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
        rfl
      hx0_r13 := by
        rw [← map_mul, M.hx0_r13, map_one]
      hKin := by
        have hmap : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := rfl
        rw [hmap, ← aeval_comp_algHom_C, M.hKin, AlgHom.commutes, HahnSeries.algebraMap_apply',
            PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
        rfl
      hAng := by
        have hmap : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := rfl
        rw [hmap, ← aeval_comp_algHom_C, M.hAng, AlgHom.commutes, HahnSeries.algebraMap_apply',
            PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
        rfl
      hODE := fun k => by
        rw [map_id_mvPolyC, ← M.laurentEval_deriv v (M.x k), M.hODE k, aeval_comp_algHom_C] }

end DimOneCurveModel

end Saari.EqualMass
