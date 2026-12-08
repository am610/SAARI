import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity
import SaariVerification.Collinear
import SaariVerification.PotentialSublevel

namespace SaariVerification

open scoped BigOperators

abbrev CartesianFour := Fin 4 → ℝ

def coordinateSum : CartesianFour →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.mul_sum]

def coordinateDot (x : CartesianFour) : CartesianFour →ₗ[ℝ] ℝ where
  toFun z := ∑ i, x i * z i
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

abbrev CenteredCoordinates : Submodule ℝ CartesianFour := LinearMap.ker coordinateSum

def horizontalTangent (x : CartesianFour) : Submodule ℝ CartesianFour :=
  LinearMap.ker (LinearMap.prod coordinateSum (coordinateDot x))

theorem mem_horizontalTangent (x v : CartesianFour) :
    v ∈ horizontalTangent x ↔ coordinateSum v = 0 ∧ coordinateDot x v = 0 := by
  change (coordinateSum v, coordinateDot x v) = (0, 0) ↔ _
  exact Prod.mk_inj

theorem horizontalTangent_one_lt_rank (x : CartesianFour) : 1 < Module.rank ℝ (horizontalTangent x) := by
  have hRank := (coordinateSum.prod (coordinateDot x)).finrank_range_add_finrank_ker
  have hBound := Submodule.finrank_le (LinearMap.range (coordinateSum.prod (coordinateDot x)))
  have hd : Module.finrank ℝ CartesianFour = 4 := by simp [CartesianFour]
  have h₂ : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  change Module.finrank ℝ (LinearMap.range _) + Module.finrank ℝ (horizontalTangent x) = _ at hRank
  rw [hd] at hRank
  rw [h₂] at hBound
  have h : 1 < Module.finrank ℝ (horizontalTangent x) := by omega
  rw [← Module.finrank_eq_rank]
  exact_mod_cast h

private def centeredAxisDirection (x : CartesianFour) (hx : coordinateSum x = 0) :
    CenteredCoordinates := ⟨x, hx⟩

/-- Centered real coordinates split into the component along a fixed
centered unit vector and the centered directions perpendicular to it. -/
noncomputable def centeredAxisCoordinates (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) : (ℝ × horizontalTangent x) ≃L[ℝ] CenteredCoordinates :=
  let a := centeredAxisDirection x hx
  let inclusion : horizontalTangent x →ₗ[ℝ] CenteredCoordinates :=
    Submodule.inclusion (fun z hz => (mem_horizontalTangent x z).mp hz |>.1)
  let L : (ℝ × horizontalTangent x) →ₗ[ℝ] CenteredCoordinates :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight a).coprod inclusion
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := L
    invFun := fun z =>
      ⟨coordinateDot x z.val, ⟨z.val - (coordinateDot x z.val) • x, (mem_horizontalTangent _ _).mpr
        ⟨by simp only [map_sub, map_smul, hx, smul_zero, sub_zero]; exact z.property,
         by simp only [map_sub, map_smul, hxx, smul_eq_mul, mul_one, sub_self]⟩⟩⟩
    left_inv := by
      intro z
      rcases z with ⟨c, v⟩
      have hv := (mem_horizontalTangent x v.val).mp v.property
      have hVal : (L (c, v)).val = c • x + v.val := rfl
      have hDot : coordinateDot x (L (c, v)).val = c := by
        rw [hVal, map_add, map_smul, hxx, hv.2, add_zero, smul_eq_mul, mul_one]
      apply Prod.ext hDot
      apply Subtype.ext
      change (L (c,v)).val - coordinateDot x (L (c,v)).val • x = _
      rw [hDot, hVal]
      abel
    right_inv := by
      intro z
      apply Subtype.ext
      change coordinateDot x z.val • x + (z.val - coordinateDot x z.val • x) = _
      abel
  }

/-- In the two axial coordinate blocks, the transverse slice is the
zero set of the bilinear expression `a • v - b • u`. -/
theorem collinear_centeredAxis_iff (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) (a b : ℝ) (ha : a ≠ 0) (u v : horizontalTangent x) :
    let e := centeredAxisCoordinates x hx hxx
    let X := (e (a, u)).val
    let Y := (e (b, v)).val
    (∀ i j k : Fin 4, (X i - X k) * (Y j - Y k) - (Y i - Y k) * (X j - X k) = 0) ↔
      a • v - b • u = 0 := by
  intro e X Y
  have hX : X = a • x + u.val := rfl
  have hY : Y = b • x + v.val := rfl
  have hXSum : ∑ i, X i = 0 := (e (a, u)).property
  have hYSum : ∑ i, Y i = 0 := (e (b, v)).property
  have hU := (mem_horizontalTangent x u.val).mp u.property
  have hV := (mem_horizontalTangent x v.val).mp v.property
  have hXDot : coordinateDot x X = a := by
    rw [hX, map_add, map_smul, hxx, hU.2, add_zero, smul_eq_mul, mul_one]
  have hYDot : coordinateDot x Y = b := by
    rw [hY, map_add, map_smul, hxx, hV.2, add_zero, smul_eq_mul, mul_one]
  constructor
  · intro hCol
    apply Subtype.ext
    funext i
    have hEq (j : Fin 4) := NewtonianTrajectory.centered_shape_collinear_cross_zero X Y hXSum hYSum hCol j i
    have hSum : (∑ j, x j * (X j * Y i - Y j * X i)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hEq j, mul_zero]
    have hCalc : (∑ j, x j * (X j * Y i - Y j * X i)) =
        coordinateDot x X * Y i - coordinateDot x Y * X i := by
      change _ = (∑ j, x j * X j) * Y i - (∑ j, x j * Y j) * X i
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hCalc, hXDot, hYDot, hX, hY] at hSum
    change a * v.val i - b * u.val i = 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hSum
    linear_combination hSum
  · intro hCol i j k
    have hEq (l : Fin 4) : a * Y l = b * X l := by
      have h := congrArg (fun w : horizontalTangent x => w.val l) hCol
      change a * v.val l - b * u.val l = 0 at h
      rw [hX, hY]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h
    have hY' (l : Fin 4) : Y l = b / a * X l := by
      field_simp [ha]
      linear_combination hEq l
    rw [hY' i, hY' j, hY' k]
    ring

end SaariVerification
