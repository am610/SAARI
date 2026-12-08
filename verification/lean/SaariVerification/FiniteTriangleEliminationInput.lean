import SaariVerification.FiniteTransverseTriangleNormalizedChart
import SaariVerification.FiniteTriangleNoncubicSeedDeterminant
import SaariVerification.FiniteTransverseTriangleSlope
import SaariVerification.FiniteTriangleConicSeed
import SaariVerification.FiniteTriangleProfileParameters

namespace SaariVerification

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

/-- The leading reciprocal and centered coordinate columns in an admissible
normalized noncubic profile. -/
def IsNormalizedNoncubicTriangle {K : Type*} [Field K] (x y ζ : Fin 3 → K) : Prop :=
  ∃ r : K, ζ = triangleNormalizedReciprocals r ∧
    ((-(1 + r + r ^ 2) ^ 3 + 8 * (r * (1 + r)) ^ 2 = 0 ∧
        x = triangleProportionalColumn r ∧ y = triangleProportionalColumn r) ∨
      (((1 + r + r ^ 2) ^ 3 - 4 * (r * (1 + r)) ^ 2) ^ 2 - 7 * (r * (1 + r)) ^ 4 = 0 ∧
        x = (triangleIndependentColumns r).1 ∧ y = (triangleIndependentColumns r).2))

set_option maxRecDepth 5100 in
set_option maxHeartbeats 18900000 in
/-- A varying exterior length on an isolated finite transverse curve would
produce a normalized noncubic seed of transcendental exterior slope satisfying
all the positive jet potential equations. -/
theorem FiniteLaurentNewtonianSystem.exists_noncubic_elimination_input {k K : Type*}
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
      ∃ (x y ζ : Fin 3 → K) (q h ℓ : K), IsNormalizedNoncubicTriangle x y ζ ∧
        q ∉ (algebraMap k K).range ∧
        let c := (x 2 - x 0) / (x 2 - x 1)
        let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
        let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
        let bScale := (u ^ 2 - 1) / (x 2 - x 0)
        let a := x 2 + bScale⁻¹
        h ≠ 0 ∧ 1 - c * q ^ 2 ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ bScale ≠ 0 ∧ a ≠ 0 ∧
        TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 ∧
        ∀ j : ℕ, 0 < j → TriangleJetCoefficients.potentialCoeff
          (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ q h ℓ) (j + 1)) j = 0 := by
  intro L t ρ D S hLarge hZero hOutside hVar
  let A := K⟦X⟧
  obtain ⟨n, P, hn, hN, h12, h23, h31, hOld⟩ :=
    finite_transverse_nontrue_triangle_non_cubic_profiles (k := k) N a ha S.x S.y S.length I U hI
      S.length_symm S.length_ne_zero S.length_sq hLarge hZero hOutside hVar
      S.centered_x S.centered_y S.acceleration_x S.acceleration_y S.moment S.potential
  obtain ⟨g, T, Q, hQ, hβ, hX0, hY0, hExt, b, hInner⟩ :=
    exists_normalized_centered_triangle N a ha I J U S hLarge hZero hOutside
  let x := ρ ∘ Q.x
  let y := ρ ∘ Q.y
  let β (i : Fin 3) := ρ (Q.u i : A)
  let ζ (i : Fin 3) := (β i)⁻¹
  let ζ₀ (i : Fin 3) := (ρ (P i : A))⁻¹
  let hE (i : Fin 3) := ρ (Q.e i : A)
  let q := (hE 1 / hE 2 - 1) / (hE 0 / hE 2 - 1)
  let r (i : Fin 3) := ρ (S.length 0 i.succ)
  let J' := (g : K) * algebraMap k K J
  let I' := ((g : K) ^ 2) ^ 2 * algebraMap k K I
  let U' := ((g : K) ^ 2)⁻¹ * algebraMap k K U
  let ℓ := -(algebraMap K K J') / 2
  have hI' : I' ≠ 0 := mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ g.ne_zero))
    ((map_ne_zero_iff _ (RingHom.injective (algebraMap k K))).mpr hI)
  have hRaw (i : Fin 3) :
      (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i = (PowerSeries.X : A) ^ n * (P i : A) := by
    fin_cases i
    · exact h12
    · exact h23
    · exact h31
  have hTransfer (i : Fin 3) : ζ i = (b : K)⁻¹ * ζ₀ i := by
    have hOrder : N / 2 = n := by omega
    have hC := coeff_X_pow_mul (P i : A) n 0
    rw [Nat.zero_add, coeff_zero_eq_constantCoeff_apply] at hC
    change (ρ (Q.u i : A))⁻¹ = _
    rw [hInner i, hOrder, hRaw i, hC, mul_inv_rev, mul_comm]
  have hRecips (i : Fin 3) : ζ₀ i ≠ 0 := inv_ne_zero ((P i).map ρ.toMonoidHom).ne_zero
  let q₀ := ζ₀ 0 * ζ₀ 1 + ζ₀ 1 * ζ₀ 2 + ζ₀ 2 * ζ₀ 0
  let s₀ := ζ₀ 0 * ζ₀ 1 * ζ₀ 2
  let qI := ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0
  have hq₀ : q₀ ≠ 0 := by
    have hS : s₀ ≠ 0 := mul_ne_zero (mul_ne_zero (hRecips 0) (hRecips 1)) (hRecips 2)
    intro h
    change q₀ ^ 3 + 8 * s₀ ^ 2 = 0 ∨ q₀ ^ 6 + 8 * q₀ ^ 3 * s₀ ^ 2 + 9 * s₀ ^ 4 = 0 at hOld
    rw [h] at hOld
    rcases hOld with hd | hd
    · have hh : (8 : K) * s₀ ^ 2 = 0 := by simpa using hd
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hS) hh
    · have hh : (9 : K) * s₀ ^ 4 = 0 := by simpa using hd
      exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hS) hh
  have hqI : qI ≠ 0 := by
    have h : qI = (b : K)⁻¹ ^ 2 * q₀ := by
      dsimp only [qI, q₀]
      rw [hTransfer 0, hTransfer 1, hTransfer 2]
      ring
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero b.ne_zero)) hq₀
  have hDiff (p : Fin 3 → A) :
      ρ ∘ triangleCircularDifferences p = triangleCircularDifferences (ρ ∘ p) :=
    funext fun i => map_triangle_circular_differences ρ.toAddMonoidHom p i
  have hRes := CenteredTriangle.jet_profiles (1 / 2 : K) (by norm_num) I' J' U' T Q hQ
  have hAlternatives := hRes.2.resolve_left hqI
  rw [hDiff, hDiff] at hAlternatives
  have hSq (i : Fin 3) : (ζ i)⁻¹ ^ 2 = triangleEdgeProduct x y i := by
    change (β i)⁻¹⁻¹ ^ 2 = _
    rw [inv_inv]
    have h := congrArg ρ (Q.inner_square i)
    rwa [map_pow, map_triangle_edge_product] at h
  have hX : ∑ i, x i = 0 := by simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ Q.centered_x
  have hY : ∑ i, y i = 0 := by simpa only [y, Function.comp_apply, map_sum, map_zero] using congrArg ρ Q.centered_y
  have hζ₀ : ζ 0 = 1 := by change (ρ (Q.u 0 : A))⁻¹ = 1; rw [hβ, inv_one]
  have hProfile : IsNormalizedNoncubicTriangle x y ζ :=
    ⟨ζ 1, triangle_noncubic_columns_eq_parameters ζ x y hζ₀ hRes.1 hX hY hX0 hY0 hSq hAlternatives⟩
  have hr (i : Fin 3) : r i ≠ 0 := (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp (hOutside i)))
  have hRatio (i : Fin 3) : hE i / hE 2 = r i / r 2 := by
    change ρ (Q.e i : A) / ρ (Q.e 2 : A) = _
    rw [hExt, hExt, mul_div_mul_left _ _ (pow_ne_zero 2 g.ne_zero)]
  have hq : q ∉ (algebraMap k K).range := by
    dsimp only [q]
    rw [hRatio, hRatio]
    exact exterior_slope_not_ground N a ha I J U hI S hLarge hZero hOutside hVar
  have hd := CenteredTriangle.noncubic_seed_determinant_ne_zero I' J' U' T Q hQ hqI
  have hForce : triangleWeightedForce (fun i => ζ i ^ 3) y = triangleNewtonForce β y := by
    funext i
    fin_cases i <;> simp only [triangleWeightedForce, triangleNewtonForce, ζ, div_eq_mul_inv, inv_pow]
  have hd' : TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 := by
    dsimp only [TriangleJetSeed.secondPlusDeterminant]
    rwa [hForce]
  obtain ⟨hh, hDen, hu, hv, hb, ha', hC⟩ := TriangleJetSeed.conic_potentialCoeff_eq_zero I' J' U' hI' T Q hQ hd
  exact ⟨x, y, ζ, q, hE 2, ℓ, hProfile, hq, hh, hDen, hu, hv, hb, ha', hd', hC⟩

end SaariVerification
