import SaariVerification.FiniteTransverseCenteredTriangle
import SaariVerification.FiniteTransverseNontrueTriangleProfiles
import SaariVerification.FiniteTransverseTriangleExteriorVariation
import SaariVerification.FiniteTriangleJetInertia
import SaariVerification.FiniteTrianglePotentialPowerSeries
import SaariVerification.FiniteTransverseTriangleNewtonianPotential

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 5300 in
set_option maxHeartbeats 19300000 in
/-- On the original finite transverse curve chart, variation of an
exterior length forces the normalized exterior conic slope to vary. -/
theorem exterior_slope_not_ground {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) (hI : I ≠ 0) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      (∃ i : Fin 3, ρ (S.length 0 i.succ) ∉ (algebraMap k K).range) →
      let r (i : Fin 3) := ρ (S.length 0 i.succ)
      ((r 1 / r 2 - 1) / (r 0 / r 2 - 1)) ∉ (algebraMap k K).range := by
  intro L t ρ D S hLarge hZero hExt hVar r
  let A := K⟦X⟧
  let z := (PowerSeries.X : A)
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  obtain ⟨P, hN⟩ := exists_centered_triangle N a ha I J U S hLarge hZero hExt
  obtain ⟨n, u, hn, hN', h12, h23, h31, hProfile⟩ :=
    finite_transverse_nontrue_triangle_non_cubic_profiles (k := k) N a ha S.x S.y S.length I U hI
      S.length_symm S.length_ne_zero S.length_sq hLarge hZero hExt hVar
      S.centered_x S.centered_y S.acceleration_x S.acceleration_y S.moment S.potential
  have he : n = P.n := by omega
  have hz : z ≠ 0 := PowerSeries.X_ne_zero
  have hu (i : Fin 3) : (u i : A) = (P.u i : A) := by
    apply mul_left_cancel₀ (pow_ne_zero P.n hz)
    have h (i : Fin 3) : (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i = z ^ P.n * (u i : A) := by
      rw [← he]
      fin_cases i
      · exact h12
      · exact h23
      · exact h31
    exact (h i).symm.trans (P.inner_length i)
  let ζ (i : Fin 3) := (ρ (P.u i : A))⁻¹
  let q := ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0
  let s := ζ 0 * ζ 1 * ζ 2
  have hEither : q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := by
    simp_rw [hu] at hProfile
    exact hProfile
  have hζ (i : Fin 3) : ζ i ≠ 0 := inv_ne_zero ((P.u i).map ρ.toMonoidHom).ne_zero
  have hShift (l : ℕ) (hl : l ≠ 0) : ρ ((PowerSeries.X : A) ^ l) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hl]
  have hShift₁ : ρ ((PowerSeries.X : A) ^ P.n) = 0 := hShift P.n P.positive_order.ne'
  have hShift₂ : ρ ((PowerSeries.X : A) ^ (2 * P.n)) = 0 :=
    hShift (2 * P.n) (Nat.mul_ne_zero (by decide) P.positive_order.ne')
  have hReg := finite_triangle_potential_powerSeries P.n P.u P.e U P.potential
  have hSum := congrArg ρ hReg
  simp only [map_add, map_mul, map_sum, hShift₁, zero_mul, add_zero, map_units_inv] at hSum
  have hZ : (∑ i, ζ i) = 0 := hSum
  let x := ρ ∘ P.x
  let y := ρ ∘ P.y
  have hBody (i : Fin 3) : S.x i.succ = P.x i - P.wPlus := congrFun P.position_x i.succ
  have hX : Function.Injective x := by
    intro i j h
    by_contra hne
    have hu := PowerSeries.isUnit_iff_constantCoeff.mp (hLarge i j hne)
    rw [map_sub, hBody i, hBody j, map_sub, map_sub, isUnit_iff_ne_zero] at hu
    change ρ (P.x i) = ρ (P.x j) at h
    rw [h, sub_self] at hu
    exact hu rfl
  have hCenter : (∑ i, x i) = 0 := by
    simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_x
  have hDiffSum (v : Fin 3 → K) : (∑ i, triangleCircularDifferences v i) = 0 :=
    triangle_circular_differences_sum_zero v
  have hSq (i : Fin 3) : (ζ i)⁻¹ ^ 2 = triangleCircularDifferences x i * triangleCircularDifferences y i := by
    change ((ρ (P.u i : A))⁻¹)⁻¹ ^ 2 = _
    rw [inv_inv]
    have h := congrArg ρ ((P.inner_square i).trans (triangle_edge_product_eq_circular_differences P.x P.y i))
    rw [map_pow, map_mul] at h
    exact h.trans (congrArg₂ (· * ·) (map_triangle_circular_differences ρ.toAddMonoidHom P.x i)
      (map_triangle_circular_differences ρ.toAddMonoidHom P.y i))
  have hRatios := transverse_triangle_noncubic_reciprocal_ratios_ground (k := k) ζ (hζ 0) hZ hEither
  have hXR := transverse_triangle_circular_ratios_ground ζ (triangleCircularDifferences x)
    (triangleCircularDifferences y) hζ hRatios (hDiffSum x) (hDiffSum y) hSq 1
  have hShape := finite_transverse_triangle_centered_conic_ratios_ground (k := k) x hX hCenter hXR
  let A₀ := 4 * ρ P.wPlus
  let B₀ := 4 * ρ P.wMinus
  have hr (i : Fin 3) : r i = ρ (P.e i : A) := congrArg ρ (P.outer_length i).symm
  have hr₀ (i : Fin 3) : r i ≠ 0 := hr i ▸ ((P.e i).map ρ.toMonoidHom).ne_zero
  have hExteriorSq (i : Fin 3) : r i ^ 2 = (A₀ - x i) * B₀ := by
    have h := congrArg ρ (P.outer_square i)
    simp only [map_pow, map_mul, map_sub, map_ofNat, hShift₂, zero_mul, sub_zero] at h
    rw [hr]
    exact h
  have hM := S.moment
  rw [P.position_x, P.position_y] at hM
  have hMomentPS := finite_triangle_inertia_powerSeries (k := k) (2 * P.n) P.x P.y P.wPlus P.wMinus
    P.centered_x P.centered_y I hM
  have hConst := congrArg ρ hMomentPS
  simp only [map_add, map_mul, map_ofNat, hShift₂, zero_mul, add_zero,
    PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] at hConst
  change 12 * (ρ P.wPlus * ρ P.wMinus) = constantCoeff K (C K (algebraMap k K I)) at hConst
  rw [PowerSeries.constantCoeff_C] at hConst
  let I₀ := (4 / 3 : k) * I
  have hI₀ : I₀ ≠ 0 := mul_ne_zero (by norm_num) hI
  have hMoment : A₀ * B₀ = algebraMap k K I₀ := by
    dsimp only [A₀, B₀, I₀]
    rw [map_mul, map_div₀, map_ofNat, map_ofNat]
    linear_combination (4 / 3 : K) * hConst
  have hB : B₀ ≠ 0 := right_ne_zero_of_mul (hMoment.trans_ne ((map_ne_zero (algebraMap k K)).mpr hI₀))
  exact finite_transverse_triangle_exterior_slope_not_ground x r hX hr₀ A₀ B₀ hB I₀ hI₀ hMoment hExteriorSq
    hShape.1 hShape.2 hVar

end

end SaariVerification.FiniteLaurentNewtonianSystem
