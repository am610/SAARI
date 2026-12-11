import Saari.EqualMassDimOne.TriangleGauge2

/-!
# Equal-Mass: the gauge-dilated `TriJet` (`0 sorry`)

Given a `TriJet` `T` and scalars `x, z ≠ 0`, the gauge `b = (z⁻¹)³`,
plus columns `x⁻¹ bⁿ`, shifted minus column `x z² bⁿ` (`= x z⁸ b^(n+2)`),
exterior minus column `x z⁸ bⁿ`, `h ↦ z⁴ h`, `w ↦ z² w`, `q ↦ q`
produces again a `TriJet`.
-/

open scoped LaurentSeries
set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K]

/-! ## Initial data -/

/-- The gauge-dilated initial data. -/
def TriInit.gauge (I : TriInit K) (x z : K) : TriInit K where
  z1 := z⁻¹ * I.z1
  z2 := z⁻¹ * I.z2
  z3 := z⁻¹ * I.z3
  X0 := fun i => x⁻¹ * I.X0 i
  Y0 := fun i => (x * z^2) * I.Y0 i

lemma TriInit.gauge_zOf (I : TriInit K) (x z : K) (e : Fin 3) :
    (I.gauge x z).zOf e = z⁻¹ * I.zOf e := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl <;>
    simp [TriInit.zOf, TriInit.gauge]

lemma TriInit.gauge_dX (I : TriInit K) (x z : K) (e : Fin 3) :
    (I.gauge x z).dX e = x⁻¹ * I.dX e := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl <;>
    simp [TriInit.dX, TriInit.gauge] <;> ring

lemma TriInit.gauge_dY (I : TriInit K) (x z : K) (e : Fin 3) :
    (I.gauge x z).dY e = (x * z^2) * I.dY e := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl <;>
    simp [TriInit.dY, TriInit.gauge] <;> ring

lemma TriInit.gauge_S0 (I : TriInit K) (x z : K) (hx : x ≠ 0) (e : Fin 3) :
    (I.gauge x z).S0 e = z^2 * I.S0 e := by
  unfold TriInit.S0
  rw [TriInit.gauge_dX, TriInit.gauge_dY]
  field_simp

lemma TriInit.gauge_BPair (I : TriInit K) (x z : K) (hx : x ≠ 0) :
    (I.gauge x z).BPair = z^2 * I.BPair := by
  unfold TriInit.BPair TriInit.gauge
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

lemma TriInit.gauge_kForce_X0 (I : TriInit K) (x z : K) (i : Fin 3) :
    (I.gauge x z).kForce (I.gauge x z).X0 i = (z⁻¹)^3 * x⁻¹ * I.kForce I.X0 i :=
  kForce_dil I (I.gauge x z) I.X0 x⁻¹ z rfl rfl rfl i

lemma TriInit.gauge_kForce_Y0 (I : TriInit K) (x z : K) (i : Fin 3) :
    (I.gauge x z).kForce (I.gauge x z).Y0 i = (z⁻¹)^3 * (x * z^2) * I.kForce I.Y0 i :=
  kForce_dil I (I.gauge x z) I.Y0 (x * z^2) z rfl rfl rfl i

/-! ## The chart under the gauge -/

lemma cRatio_gauge (X : Fin 3 → K) (x : K) (hx : x ≠ 0) :
    cRatio (fun i => x⁻¹ * X i) = cRatio X := by
  unfold cRatio
  rw [← mul_sub, ← mul_sub]
  exact mul_div_mul_left _ _ (inv_ne_zero hx)

lemma bChart_gauge (X : Fin 3 → K) (q h x z : K) (hx : x ≠ 0)
    (h30 : X 2 - X 0 ≠ 0) :
    bChart (fun i => x⁻¹ * X i) q (z^4 * h) = z^8 * x * bChart X q h := by
  unfold bChart
  rw [cRatio_gauge X x hx, ← mul_sub]
  field_simp

lemma aChart_gauge (X : Fin 3 → K) (q h x z : K) (hx : x ≠ 0) (hz : z ≠ 0)
    (h30 : X 2 - X 0 ≠ 0) (hb : bChart X q h ≠ 0) :
    aChart (fun i => x⁻¹ * X i) q (z^4 * h) = x⁻¹ * aChart X q h := by
  unfold aChart
  rw [bChart_gauge X q h x z hx h30]
  field_simp

lemma extLead_gauge (X : Fin 3 → K) (q h x z : K) (hx : x ≠ 0) (i : Fin 3) :
    extLead (fun i => x⁻¹ * X i) q (z^4 * h) i = (z^4)⁻¹ * extLead X q h i := by
  unfold extLead
  rw [cRatio_gauge X x hx, mul_assoc, mul_inv]

lemma triangleInitialDet_scale (l m k₁ k₂ k₃ y₁ y₂ : K) :
    triangleInitialDet (l*k₁) (l*k₂) (l*k₃) (m*y₁) (m*y₂) =
      l * m^2 * triangleInitialDet k₁ k₂ k₃ y₁ y₂ := by
  unfold triangleInitialDet
  ring

end FiniteInertialLaurentModel
end Saari.EqualMass
