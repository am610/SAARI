import SaariVerification.GramChartRecoveryModel
import SaariVerification.GramChartSignedProfile

namespace SaariVerification

open scoped BigOperators

theorem awayLift_ker_le {A K E : Type*} [CommRing A] [Field K] [Field E]
    (a : A) (f : A →+* K) (g : A →+* E) (hfg : RingHom.ker f ≤ RingHom.ker g)
    (hf : f a ≠ 0) (hg : g a ≠ 0) :
    RingHom.ker (IsLocalization.Away.lift a (g := f) hf.isUnit : Localization.Away a →+* K) ≤
      RingHom.ker (IsLocalization.Away.lift a (g := g) hg.isUnit : Localization.Away a →+* E) := by
  let F : Localization.Away a →+* K := IsLocalization.Away.lift a (g := f) hf.isUnit
  let G : Localization.Away a →+* E := IsLocalization.Away.lift a (g := g) hg.isUnit
  intro z hz
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a z
  have hF : F z * f a ^ n = f b := by
    simpa only [F, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg F hb
  have hbF : f b = 0 := hF.symm.trans (mul_eq_zero.mpr (Or.inl (RingHom.mem_ker.mp hz)))
  have hbG : g b = 0 := RingHom.mem_ker.mp (hfg (RingHom.mem_ker.mpr hbF))
  have hG : G z * g a ^ n = g b := by
    simpa only [G, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg G hb
  exact RingHom.mem_ker.mpr ((mul_eq_zero.mp (hG.trans hbG)).resolve_right (pow_ne_zero _ hg))

namespace GramChartRecoveryModel

open NewtonianTrajectory

variable {S U : ℝ} (M : GramChartRecoveryModel S U)

noncomputable section

private def lengthDenominatorProduct : ChartPolynomials := ∏ i, M.lengthDenominator i

private abbrev LengthLocalization := Localization.Away M.lengthDenominatorProduct

private def localLength (i : Fin 6) : M.LengthLocalization :=
  let f := algebraMap ChartPolynomials M.LengthLocalization
  f (M.lengthNumerator i) * (IsLocalization.Away.invSelf M.lengthDenominatorProduct *
    f (∏ j ∈ Finset.univ.erase i, M.lengthDenominator j))

private theorem localLength_mul (i : Fin 6) :
    M.localLength i * algebraMap ChartPolynomials M.LengthLocalization (M.lengthDenominator i) =
      algebraMap ChartPolynomials M.LengthLocalization (M.lengthNumerator i) := by
  unfold localLength
  rw [mul_assoc, mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change _ * (IsLocalization.Away.invSelf M.lengthDenominatorProduct *
    algebraMap ChartPolynomials M.LengthLocalization M.lengthDenominatorProduct) = _
  rw [mul_comm (IsLocalization.Away.invSelf M.lengthDenominatorProduct), IsLocalization.Away.mul_invSelf, mul_one]

variable {K E : Type*} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]

private theorem lift_localLength (u : ChartPolynomials →ₐ[ℂ] K) (hu : IsUnit (u M.lengthDenominatorProduct))
    (huLen : ∀ i, u (M.lengthDenominator i) ≠ 0) (i : Fin 6) :
    chartLift M.lengthDenominatorProduct u hu (M.localLength i) = u (M.lengthNumerator i) / u (M.lengthDenominator i) := by
  have h := congrArg (chartLift M.lengthDenominatorProduct u hu) (M.localLength_mul i)
  rw [map_mul, chartLift_apply_map, chartLift_apply_map] at h
  exact (eq_div_iff (huLen i)).mpr h

private def localProfileEvaluation : DistancePolynomial (Fin 4) →ₐ[ℂ] M.LengthLocalization :=
  MvPolynomial.aeval (profileOfSignedLengths M.localLength)

private theorem lift_localProfileEvaluation (u : ChartPolynomials →ₐ[ℂ] K)
    (hu : IsUnit (u M.lengthDenominatorProduct)) (huLen : ∀ i, u (M.lengthDenominator i) ≠ 0) :
    (chartLift M.lengthDenominatorProduct u hu).comp M.localProfileEvaluation =
      MvPolynomial.aeval (profileOfSignedLengths (fun i => u (M.lengthNumerator i) / u (M.lengthDenominator i))) := by
  rw [localProfileEvaluation, MvPolynomial.comp_aeval]
  congr 1
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;> simp [profileOfSignedLengths, M.lift_localLength u hu huLen]

/-- Vanishing of a polynomial in the recovered signed lengths transfers
under specialization of the Gram coordinates wherever the recovery
denominators are nonzero. -/
theorem recoveredProfile_kernel_le (x : Fin 4 → K) (y : Fin 4 → E)
    (hxy : RingHom.ker (MvPolynomial.aeval x : ChartPolynomials →ₐ[ℂ] K).toRingHom ≤
      RingHom.ker (MvPolynomial.aeval y : ChartPolynomials →ₐ[ℂ] E).toRingHom)
    (hx : ∀ i, MvPolynomial.aeval x (M.lengthDenominator i) ≠ 0)
    (hy : ∀ i, MvPolynomial.aeval y (M.lengthDenominator i) ≠ 0) :
    RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths (fun i =>
      MvPolynomial.aeval x (M.lengthNumerator i) / MvPolynomial.aeval x (M.lengthDenominator i))) :
        DistancePolynomial (Fin 4) →ₐ[ℂ] K).toRingHom ≤
    RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths (fun i =>
      MvPolynomial.aeval y (M.lengthNumerator i) / MvPolynomial.aeval y (M.lengthDenominator i))) :
        DistancePolynomial (Fin 4) →ₐ[ℂ] E).toRingHom := by
  let a := M.lengthDenominatorProduct
  let f : ChartPolynomials →ₐ[ℂ] K := MvPolynomial.aeval x
  let g : ChartPolynomials →ₐ[ℂ] E := MvPolynomial.aeval y
  have hxf : f a ≠ 0 := by
    change f (∏ i, M.lengthDenominator i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hyg : g a ≠ 0 := by
    change g (∏ i, M.lengthDenominator i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  let F := chartLift a f hxf.isUnit
  let G := chartLift a g hyg.isUnit
  have hFG : RingHom.ker F.toRingHom ≤ RingHom.ker G.toRingHom := awayLift_ker_le a f.toRingHom g.toRingHom hxy hxf hyg
  intro q hq
  have hFq : M.localProfileEvaluation q ∈ RingHom.ker F.toRingHom := by
    apply RingHom.mem_ker.mpr
    change ((chartLift M.lengthDenominatorProduct f hxf.isUnit).comp M.localProfileEvaluation) q = 0
    rw [M.lift_localProfileEvaluation f hxf.isUnit hx]
    exact RingHom.mem_ker.mp hq
  have hGq := RingHom.mem_ker.mp (hFG hFq)
  change ((chartLift M.lengthDenominatorProduct g hyg.isUnit).comp M.localProfileEvaluation) q = 0 at hGq
  rw [M.lift_localProfileEvaluation g hyg.isUnit hy] at hGq
  exact RingHom.mem_ker.mpr hGq

end

end GramChartRecoveryModel
end SaariVerification
