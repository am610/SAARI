import SaariVerification.FiniteTriangleCenteredInvariants
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3300 in
set_option maxHeartbeats 7200000 in
/-- The full Laurent moment gives the centered moment as a regular identity. -/
theorem finite_triangle_inertia_powerSeries {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (n : ℕ) (x y : Fin 3 → K⟦X⟧) (wPlus wMinus : K⟦X⟧)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (I : k) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let X := Fin.cons (α := fun _ => A) (3 * wPlus) (fun i => x i - wPlus)
    let Y := Fin.cons (α := fun _ => A) (3 * wMinus) (fun i => z ^ n * y i - wMinus)
    (∑ i, f (X i) * f (Y i)) = algebraMap k L I →
    12 * (wPlus * wMinus) + z ^ n * (∑ i, x i * y i) = algebraMap k A I := by
  intro A L z f X Y hI
  have hRaw : (∑ i, X i * Y i) = algebraMap k A I := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_sum f]
    simpa only [map_mul f] using hI
  have hY : (∑ i, z ^ n * y i) = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  have hPair : (∑ i, X i * Y i) = 12 * (wPlus * wMinus) + (∑ i, x i * (z ^ n * y i)) :=
    four_centered_pairing x (fun i => z ^ n * y i) wPlus wMinus hx hY
  rw [hPair] at hRaw
  have hScale : (∑ i, x i * (z ^ n * y i)) = z ^ n * (∑ i, x i * y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  rwa [hScale] at hRaw

/-- The degree-`j` moment coefficient splits into the exterior pairing
and the centered inner pairing shifted by its small-column order. -/
theorem finite_triangle_inertia_powerSeries_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (n j : ℕ) (x y : Fin 3 → K⟦X⟧) (wPlus wMinus : K⟦X⟧) (I : k)
    (h : 12 * (wPlus * wMinus) + (PowerSeries.X : K⟦X⟧) ^ n * (∑ i, x i * y i) = algebraMap k K⟦X⟧ I) :
    12 * coeff K j (wPlus * wMinus) + (if n ≤ j then ∑ i, coeff K (j - n) (x i * y i) else 0) =
      if j = 0 then algebraMap k K I else 0 := by
  have hCoeff := congrArg (coeff K j) h
  rw [map_add, show (12 : K⟦X⟧) = C K 12 from (map_ofNat (C K) 12).symm, coeff_C_mul,
    coeff_X_pow_mul', PowerSeries.algebraMap_apply, coeff_C] at hCoeff
  simpa only [map_sum] using hCoeff

end

end SaariVerification
