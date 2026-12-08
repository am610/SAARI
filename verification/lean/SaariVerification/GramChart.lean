import SaariVerification.Gram
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-!
A rank-two Gram chart for four planar bodies. Fixing inertia solves one
diagonal Gram entry in terms of four shape coordinates. A further
independent constraint from potential is needed for the bound of three.
-/
namespace SaariVerification

section Ring

variable {R : Type*} [CommRing R]

/-- Coefficient of a diagonal Gram entry after substitution into the
    constant-inertia equation. -/
def inertiaDiagonalCoefficient (u : R) : R := 3 * u ^ 2 - 2 * u + 3

/-- Coefficient of the mixed Gram entry in the same equation. -/
def inertiaMixedCoefficient (α β : R) : R := 6 * α * β - 2 * (1 + α + β)

/-- Numerators of the six squared distances in the fixed-inertia chart.
    The common denominator is the diagonal coefficient at α. -/
def gramChartNumerators (S α β B C : R) : Fin 6 → R :=
  let H := inertiaDiagonalCoefficient α
  let A' := S - inertiaDiagonalCoefficient β * B - inertiaMixedCoefficient α β * C
  let D' := A' * α + C * β * H
  let E' := (C * α + B * β) * H
  let F' := A' * α ^ 2 + (2 * C * α * β + B * β ^ 2) * H
  ![A' + B * H - 2 * C * H, A' + F' - 2 * D', A',
    B * H + F' - 2 * E', B * H, F']

/-- Squared distances in terms of the six entries of the Gram matrix. -/
def squaredDistancesOfGram (A B C D E F : R) : Fin 6 → R :=
  ![A + B - 2 * C, A + F - 2 * D, A, B + F - 2 * E, B, F]

theorem map_gramChartNumerators {T : Type*} [CommRing T] (f : R →+* T)
    (S α β B C : R) (i : Fin 6) :
    f (gramChartNumerators S α β B C i) =
      gramChartNumerators (f S) (f α) (f β) (f B) (f C) i := by
  fin_cases i <;>
    simp [gramChartNumerators, inertiaDiagonalCoefficient, inertiaMixedCoefficient, map_ofNat]

theorem gramChartNumerators_eq (S A B C D E F α β : R)
    (hD : D = A * α + C * β) (hE : E = C * α + B * β)
    (hF : F = A * α ^ 2 + 2 * C * α * β + B * β ^ 2)
    (hI : 3 * (A + B + F) - 2 * (C + D + E) = S) (i : Fin 6) :
    gramChartNumerators S α β B C i =
      inertiaDiagonalCoefficient α * squaredDistancesOfGram A B C D E F i := by
  have hA : S - inertiaDiagonalCoefficient β * B - inertiaMixedCoefficient α β * C =
      inertiaDiagonalCoefficient α * A := by
    rw [hD, hE, hF] at hI
    unfold inertiaDiagonalCoefficient inertiaMixedCoefficient
    linear_combination -hI
  rw [hD, hE, hF]
  unfold gramChartNumerators squaredDistancesOfGram
  rw [hA]
  fin_cases i <;> simp <;> ring

end Ring

section Field

variable {K : Type*} [Field K]

/-- In the Gram matrix of three relative position vectors, C, D, E are
    the cross entries and A, B, F are the diagonal entries. -/
def gramDet (A B C D E F : K) : K :=
  (A * B - C ^ 2) * F - B * D ^ 2 - A * E ^ 2 + 2 * C * D * E

/-- Choose the first two relative vectors as a basis and write the
    third as their linear combination. This uses only the Gram data. -/
theorem gram_rank_two_chart (A B C D E F : K)
    (hbase : A * B - C ^ 2 ≠ 0) (hgram : gramDet A B C D E F = 0) :
    ∃ α β : K,
      α = (B * D - C * E) / (A * B - C ^ 2) ∧
      β = (A * E - C * D) / (A * B - C ^ 2) ∧
      D = A * α + C * β ∧ E = C * α + B * β ∧
      F = A * α ^ 2 + 2 * C * α * β + B * β ^ 2 := by
  let Δ := A * B - C ^ 2
  let α := (B * D - C * E) / Δ
  let β := (A * E - C * D) / Δ
  have hΔ : Δ ≠ 0 := hbase
  have hD : D = A * α + C * β := by
    dsimp [α, β]
    field_simp [hΔ]
    dsimp [Δ]
    ring
  have hE : E = C * α + B * β := by
    dsimp [α, β]
    field_simp [hΔ]
    dsimp [Δ]
    ring
  have hF : F = α * D + β * E := by
    dsimp [α, β]
    field_simp [hΔ]
    unfold gramDet at hgram
    dsimp [Δ]
    linear_combination hgram
  refine ⟨α, β, rfl, rfl, hD, hE, ?_⟩
  rw [hF, hD, hE]
  ring

theorem inertia_chart (A B C D E F α β S : K)
    (hD : D = A * α + C * β) (hE : E = C * α + B * β)
    (hF : F = A * α ^ 2 + 2 * C * α * β + B * β ^ 2)
    (hI : 3 * (A + B + F) - 2 * (C + D + E) = S)
    (hn : inertiaDiagonalCoefficient α ≠ 0) :
    A = (S - inertiaDiagonalCoefficient β * B - inertiaMixedCoefficient α β * C) /
      inertiaDiagonalCoefficient α := by
  apply (eq_div_iff hn).mpr
  rw [hD, hE, hF] at hI
  unfold inertiaDiagonalCoefficient inertiaMixedCoefficient
  linear_combination hI

end Field

section Geometry

variable {K : Type*} [Field K] [CharZero K]

/-- Convert six squared edge lengths to three relative-vector dot products
    and their three squared norms. Pair order is 12, 13, 14, 23, 24, 34. -/
theorem gramDet_from_squared_distances (d12 d13 d14 d23 d24 d34 : K) :
    doubledGram d12 d13 d14 d23 d24 d34 =
      8 * gramDet d14 d24 ((d14 + d24 - d12) / 2)
        ((d14 + d34 - d13) / 2) ((d24 + d34 - d23) / 2) d34 := by
  unfold doubledGram gramDet
  ring

theorem inertia_from_gram_coordinates (d12 d13 d14 d23 d24 d34 : K) :
    d12 + d13 + d14 + d23 + d24 + d34 =
      3 * (d14 + d24 + d34) -
        2 * ((d14 + d24 - d12) / 2 + (d14 + d34 - d13) / 2 + (d24 + d34 - d23) / 2) := by
  ring

end Geometry

theorem inertiaDiagonalCoefficient_positive (u : ℝ) :
    0 < inertiaDiagonalCoefficient u := by
  unfold inertiaDiagonalCoefficient
  nlinarith only [sq_nonneg (u - 1 / 3)]

/-- The real Gram minor is nonzero precisely when the two edges are
    linearly independent. -/
theorem real_gram_minor_positive (px py qx qy : ℝ) (h : px * qy - py * qx ≠ 0) :
    0 < (px ^ 2 + py ^ 2) * (qx ^ 2 + qy ^ 2) - (px * qx + py * qy) ^ 2 := by
  have he : (px ^ 2 + py ^ 2) * (qx ^ 2 + qy ^ 2) - (px * qx + py * qy) ^ 2 =
      (px * qy - py * qx) ^ 2 := by ring
  rw [he]
  exact sq_pos_of_ne_zero h

end SaariVerification
