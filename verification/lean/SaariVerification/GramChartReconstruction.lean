import SaariVerification.GramChart

namespace SaariVerification

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- The principal Gram minor of the two reference edges. -/
def squaredProfileGramMinor (d : Fin 6 → K) : K :=
  d 2 * d 4 - ((d 2 + d 4 - d 0) / 2) ^ 2

/-- The two linear-dependence coefficients and remaining Gram entries
recovered from a rank-two squared-distance profile. -/
def squaredProfileChartCoordinates (d : Fin 6 → K) : Fin 4 → K :=
  let A := d 2
  let B := d 4
  let C := (A + B - d 0) / 2
  let F := d 5
  let D := (A + F - d 1) / 2
  let E := (B + F - d 3) / 2
  let Δ := squaredProfileGramMinor d
  ![(B * D - C * E) / Δ, (A * E - C * D) / Δ, B, C]

/-- Signed lengths in the rank-two level supply the chart's squared
reciprocals by direct Gram reconstruction. -/
theorem signedProfile_chart_reciprocal_equations (S : K) (r : Fin 6 → K) (hr : ∀ i, r i ≠ 0)
    (hSum : (∑ i, r i ^ 2) = S)
    (hGram : doubledGram (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (r 3 ^ 2) (r 4 ^ 2) (r 5 ^ 2) = 0)
    (hMinor : squaredProfileGramMinor (fun i => r i ^ 2) ≠ 0) :
    let x := squaredProfileChartCoordinates (fun i => r i ^ 2)
    ∀ i, (r i)⁻¹ ^ 2 * gramChartNumerators S (x 0) (x 1) (x 2) (x 3) i = inertiaDiagonalCoefficient (x 0) := by
  intro x i
  let d := fun j => r j ^ 2
  let A := d 2
  let B := d 4
  let C := (A + B - d 0) / 2
  let F := d 5
  let D := (A + F - d 1) / 2
  let E := (B + F - d 3) / 2
  have hDet : gramDet A B C D E F = 0 := by
    have h := gramDet_from_squared_distances (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)
    change doubledGram (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) = 8 * gramDet A B C D E F at h
    exact (mul_eq_zero.mp (h.symm.trans hGram)).resolve_left (by norm_num)
  obtain ⟨α, β, hα, hβ, hD, hE, hF⟩ := gram_rank_two_chart A B C D E F hMinor hDet
  have hx₀ : x 0 = α := hα.symm
  have hx₁ : x 1 = β := hβ.symm
  have hI : 3 * (A + B + F) - 2 * (C + D + E) = S := by
    have h := inertia_from_gram_coordinates (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)
    change d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 * (A + B + F) - 2 * (C + D + E) at h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hSum
    change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + d 5)))) = S at hSum
    linear_combination hSum - h
  have hDistances (j : Fin 6) : squaredDistancesOfGram A B C D E F j = d j := by
    fin_cases j <;> simp [squaredDistancesOfGram, A, B, C, D, E, F] <;> ring
  rw [hx₀, hx₁]
  change (r i)⁻¹ ^ 2 * gramChartNumerators S α β B C i = inertiaDiagonalCoefficient α
  rw [gramChartNumerators_eq S A B C D E F α β hD hE hF hI, hDistances]
  dsimp only [d]
  field_simp [hr i]

/-- The distances reconstructed from the rank-two inertia chart
satisfy its Gram and fixed-inertia equations. -/
theorem gramChart_distance_equations (S α β B C : K) (hH : inertiaDiagonalCoefficient α ≠ 0) :
    let d := fun i => gramChartNumerators S α β B C i / inertiaDiagonalCoefficient α
    (∑ i, d i) = S ∧ doubledGram (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) = 0 := by
  intro d
  let A := (S - inertiaDiagonalCoefficient β * B - inertiaMixedCoefficient α β * C) /
    inertiaDiagonalCoefficient α
  let D := A * α + C * β
  let E := C * α + B * β
  let F := A * α ^ 2 + 2 * C * α * β + B * β ^ 2
  have hA : inertiaDiagonalCoefficient α * A =
      S - inertiaDiagonalCoefficient β * B - inertiaMixedCoefficient α β * C := by
    dsimp only [A]
    rw [mul_comm, div_mul_cancel₀ _ hH]
  have hI : 3 * (A + B + F) - 2 * (C + D + E) = S := by
    dsimp only [D, E, F]
    unfold inertiaDiagonalCoefficient inertiaMixedCoefficient at hA
    linear_combination hA
  have hDist (i : Fin 6) : d i = squaredDistancesOfGram A B C D E F i := by
    change gramChartNumerators S α β B C i / inertiaDiagonalCoefficient α = _
    rw [gramChartNumerators_eq S A B C D E F α β rfl rfl rfl hI i, mul_comm, mul_div_cancel_right₀ _ hH]
  constructor
  · simp only [hDist, squaredDistancesOfGram, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination hI
  · rw [gramDet_from_squared_distances]
    simp only [hDist]
    change 8 * gramDet A B ((A + B - (A + B - 2 * C)) / 2)
      ((A + F - (A + F - 2 * D)) / 2) ((B + F - (B + F - 2 * E)) / 2) F = 0
    have hC : (A + B - (A + B - 2 * C)) / 2 = C := by ring
    have hD : (A + F - (A + F - 2 * D)) / 2 = D := by ring
    have hE : (B + F - (B + F - 2 * E)) / 2 = E := by ring
    rw [hC, hD, hE]
    unfold gramDet
    dsimp only [D, E, F]
    ring

end SaariVerification
