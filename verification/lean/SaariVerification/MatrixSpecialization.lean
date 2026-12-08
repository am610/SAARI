import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
A matrix over a complex domain is surjective over its fraction field
if it has a right inverse at one complex specialization. Lift that
right inverse using the constant scalars and invert the resulting
square matrix over the fraction field.
-/
namespace SaariVerification

noncomputable section

variable {R F : Type*} [CommRing R] [Algebra ℂ R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A right inverse at a complex specialization yields a right inverse
    of the same matrix over the fraction field. -/
theorem matrix_rightInverse_of_specialization (ev : R →ₐ[ℂ] ℂ)
    (M : Matrix ι κ R) (N : Matrix κ ι ℂ)
    (h : M.map ev * N = 1) :
    ∃ P : Matrix κ ι F, M.map (algebraMap R F) * P = 1 := by
  let N' : Matrix κ ι R := N.map (algebraMap ℂ R)
  let Q := M * N'
  have hevN : N'.map ev = N := by
    ext i j
    exact ev.commutes (N i j)
  have hevQ : Q.map ev = 1 := by
    change (M * N').map ev.toRingHom = 1
    rw [Matrix.map_mul, show N'.map ev.toRingHom = N from hevN]
    exact h
  have hdet : Q.det ≠ 0 := by
    intro hz
    have he := ev.map_det Q
    change ev Q.det = (Q.map ev).det at he
    rw [hz, map_zero, hevQ, Matrix.det_one] at he
    exact zero_ne_one he
  let QF := Q.map (algebraMap R F)
  have hdetF : QF.det ≠ 0 := by
    have he := (algebraMap R F).map_det Q
    change (algebraMap R F) Q.det = QF.det at he
    rw [← he]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hdet
  refine ⟨N'.map (algebraMap R F) * QF⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.map_mul]
  exact Matrix.mul_nonsing_inv QF (isUnit_iff_ne_zero.mpr hdetF)

end
end SaariVerification
