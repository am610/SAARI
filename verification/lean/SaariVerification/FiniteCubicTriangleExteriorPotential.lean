import SaariVerification.FiniteCubicTriangleExterior
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5200000 in
/-- The constant Laurent coefficient of total potential splits into
the degree-n internal correction and the leading exterior potential. -/
theorem finite_transverse_triangle_potential_constant_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (n : ℕ) (u e : Fin 3 → K⟦X⟧ˣ) (U : k) :
    let A := K⟦X⟧
    let f := HahnSeries.ofPowerSeries ℤ K
    let z := (PowerSeries.X : A)
    (∑ i, (f (z ^ n * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k K⸨X⸩ U →
    (∑ i, PowerSeries.coeff K n (↑(u i)⁻¹ : A)) +
      (∑ i, (PowerSeries.constantCoeff K (e i : A))⁻¹) = algebraMap k K U := by
  intro A f z hPot
  let t : K⸨X⸩ := HahnSeries.single 1 1
  let ρ := PowerSeries.constantCoeff K
  have hInnerCoeff (i : Fin 3) : ((f (z ^ n * (u i : A)))⁻¹).coeff 0 =
      PowerSeries.coeff K n (↑(u i)⁻¹ : A) := by
    have hz : f z = t := PowerSeries.coe_X
    have h : (f (z ^ n * (u i : A)))⁻¹ = t ^ (-(n : ℤ)) * f (↑(u i)⁻¹ : A) := by
      rw [map_mul f, map_pow f, hz, mul_inv_rev, zpow_neg, zpow_natCast, map_units_inv]
      ring
    rw [h, ← RatFunc.single_zpow (-(n : ℤ)), show (0 : ℤ) = (n : ℤ) + -(n : ℤ) by omega,
      HahnSeries.coeff_single_mul_add, one_mul]
    change ((↑(↑(u i)⁻¹ : A) : K⸨X⸩)).coeff (n : ℤ) = _
    rw [LaurentSeries.coeff_coe_powerSeries]
  have hExteriorCoeff (i : Fin 3) : ((f (e i : A))⁻¹).coeff 0 = (ρ (e i : A))⁻¹ := by
    rw [← map_units_inv f (e i)]
    change (↑(↑(e i)⁻¹ : A) : K⸨X⸩).coeff (0 : ℕ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_units_inv]
  have hGround : (algebraMap k K⸨X⸩ U).coeff 0 = algebraMap k K U := by
    rw [HahnSeries.algebraMap_apply']
    change (↑(algebraMap k K⟦X⟧ U) : K⸨X⸩).coeff (0 : ℕ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  have h := congrArg (fun g : K⸨X⸩ => g.coeff 0) hPot
  simpa only [HahnSeries.coeff_add, HahnSeries.coeff_sum, hInnerCoeff, hExteriorCoeff, hGround] using h

/-- At a cubic-root triangle, cancellation of the constant inner
potential makes the exterior length residues constant whenever the finite
exterior geometry has the centered null column. -/
theorem finite_cubic_triangle_exterior_lengths_constant_of_total_potential {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (u e : Fin 3 → K⟦X⟧ˣ) (x : Fin 3 → K)
    (hx : ∀ i, x i ≠ 0) (hDistinct : Function.Injective x)
    (hCenter : (∑ i, x i) = 0) (hNull : (∑ i, x i ^ 2) = 0)
    (a b : K) (I U : k) (hI : I ≠ 0) (hInertia : a * b = algebraMap k K I)
    (hSquare : ∀ i, PowerSeries.constantCoeff K (e i : K⟦X⟧) ^ 2 = (a - x i) * b)
    (hInner : (∑ i, PowerSeries.coeff K n (↑(u i)⁻¹ : K⟦X⟧)) = 0) :
    let A := K⟦X⟧
    let f := HahnSeries.ofPowerSeries ℤ K
    let z := (PowerSeries.X : A)
    (∑ i, (f (z ^ n * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k K⸨X⸩ U →
    ∀ i, PowerSeries.constantCoeff K (e i : A) ∈ (algebraMap k K).range := by
  intro A f z hPot
  let ρ := PowerSeries.constantCoeff K
  have hExterior : (∑ i, (ρ (e i : A))⁻¹) = algebraMap k K U := by
    have h := finite_transverse_triangle_potential_constant_coeff n u e U hPot
    rwa [hInner, zero_add] at h
  exact finite_cubic_triangle_exterior_lengths_constant x (fun i => ρ (e i : A))
    hx hDistinct hCenter hNull (fun i => ((e i).map ρ.toMonoidHom).ne_zero)
    a b I U hI hInertia hSquare hExterior

end

end SaariVerification
