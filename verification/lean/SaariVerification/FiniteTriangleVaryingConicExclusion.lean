import SaariVerification.FiniteTriangleEliminationInput
import SaariVerification.FiniteTriangleTranscendentalSlope

namespace SaariVerification

open Polynomial PowerSeries TriangleCoefficient
open scoped LaurentSeries PowerSeries

/-- The test-slope denominator and nonzero-resultant conclusion over
the characteristic-zero ground field. -/
def NonzeroFixedSlopeProfile (k : Type*) [Field k] (mode : Bool) : Prop :=
  ∀ r : k, (triangleProfilePolynomial mode).eval₂ (Int.castRingHom k) r = 0 →
    let p := normalizedProfileColumns mode r
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : k) ∧
      (conicFieldData p.1 p.2.1 p.2.2 2).resultantObstruction (fieldScalarsThroughSeven k) ≠ 0

set_option maxRecDepth 6600 in
set_option maxHeartbeats 24000000 in
/-- The exact test-slope certificates exclude an isolated finite transverse
triangle whose exterior signed lengths vary along the divisor. -/
theorem FiniteLaurentNewtonianSystem.noncubic_triangle_false_of_fixedSlope {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (hFixed : ∀ mode, NonzeroFixedSlopeProfile k mode)
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) (hI : I ≠ 0) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      (∃ i : Fin 3, ρ (S.length 0 i.succ) ∉ (algebraMap k K).range) → False := by
  intro L t ρ D S hLarge hZero hOutside hVar
  obtain ⟨x, y, z, q, h, ℓ, hProfile, hq, hh, hDen, hu, hv, hB, hA, hD, hJets⟩ :=
    FiniteLaurentNewtonianSystem.exists_noncubic_elimination_input N a ha I J U hI S hLarge hZero hOutside hVar
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  have hbs : bs ≠ 0 := hB
  have hX₀ : x 2 - x 0 ≠ 0 := by
    intro he
    exact hbs (by simp only [bs, he, div_zero])
  have hX₁ : x 2 - x 1 ≠ 0 := by
    intro he
    have hc : c = 0 := by simp only [c, he, div_zero]
    have hU : u = -1 := by simp [u, hc]
    exact hbs (by simp [bs, hU])
  have hGeom : ConicDenominatorsNonzero x y z q := ⟨hX₀, hX₁, hDen, hu, hv, hB, hA, hD⟩
  let scale := Units.mk0 h hh
  have hMain (mode : Bool) (r : K)
      (hr : (triangleProfilePolynomial mode).eval₂ (Int.castRingHom K) r = 0)
      (hP : normalizedProfileColumns mode r = (x, y, z)) : False := by
    apply transcendental_conic_slope_false (k := k) mode r q ℓ scale hr hq
    · rwa [hP]
    · rw [hP]
      dsimp only
      intro j hj
      exact hJets j (by rcases hj with he | he | he <;> omega)
    · exact hFixed mode
  obtain ⟨r, hz, hp | hp⟩ := hProfile
  · have hr : (triangleProfilePolynomial false).eval₂ (Int.castRingHom K) r = 0 := by
      rw [eval₂_triangleProfilePolynomial]
      simp only [Bool.false_eq_true, if_false]
      linear_combination -hp.1
    apply hMain false r hr
    rw [hp.2.1, hp.2.2, hz]
    rfl
  · have hr : (triangleProfilePolynomial true).eval₂ (Int.castRingHom K) r = 0 := by
      rw [eval₂_triangleProfilePolynomial]
      exact hp.1
    apply hMain true r hr
    rw [hp.2.1, hp.2.2, hz]
    rfl

end SaariVerification
