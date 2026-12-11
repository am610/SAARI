import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
The time derivative on power series with a horizontal uniformizer acts
on the coefficients and kills the power-series variable.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

/-- Extend a derivation of the coefficients to power series, keeping
    the power-series variable constant. -/
noncomputable def powerSeriesCoefficientDerivation {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F) :
    Derivation k (F⟦X⟧) (F⟦X⟧) where
  toFun φ := mk (fun n => D (coeff F n φ))
  map_add' φ ψ := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, map_add]
  map_smul' c φ := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, coeff_smul, D.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    apply PowerSeries.ext
    intro n
    change coeff F n (mk (fun j => D (coeff F j (1 : F⟦X⟧)))) = coeff F n 0
    by_cases hn : n = 0
    · simp only [coeff_mk, coeff_one, if_pos hn, Derivation.map_one_eq_zero, map_zero]
    · simp only [coeff_mk, coeff_one, if_neg hn, map_zero]
  leibniz' φ ψ := by
    apply PowerSeries.ext
    intro n
    change coeff F n (mk (fun j => D (coeff F j (φ * ψ)))) =
      coeff F n (φ • mk (fun j => D (coeff F j ψ)) + ψ • mk (fun j => D (coeff F j φ)))
    rw [smul_eq_mul, smul_eq_mul, mul_comm ψ]
    simp only [coeff_mk, coeff_mul, map_sum, D.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _

@[simp] theorem powerSeriesCoefficientDerivation_coeff {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F) (φ : F⟦X⟧) (n : ℕ) :
    coeff F n (powerSeriesCoefficientDerivation D φ) = D (coeff F n φ) := by
  change coeff F n (mk (fun j => D (coeff F j φ))) = D (coeff F n φ)
  exact coeff_mk n _

@[simp] theorem powerSeriesCoefficientDerivation_X {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F) :
    powerSeriesCoefficientDerivation D (X : F⟦X⟧) = 0 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 1 <;> simp [coeff_X, hn, Derivation.map_one_eq_zero]

end SaariVerification
