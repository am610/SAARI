import SaariVerification.FiniteTransverseNoncubicCurve
import SaariVerification.FiniteTriangleVaryingConicExclusion

namespace SaariVerification.FiniteLaurentNewtonianSystem

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4700 in
set_option maxHeartbeats 12000000 in
/-- Fixed-slope elimination excludes a finite transverse curve divisor with
at least three vanishing signed lengths in the inertial chart. -/
theorem finite_transverse_curve_false_of_fixedSlope {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (hFixed : ∀ mode, NonzeroFixedSlopeProfile k mode)
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (I J U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∃ e, ρ (S.edge e) ∉ (algebraMap k K).range) →
      3 ≤ (Finset.univ.filter (fun e => ρ (S.edge e) = 0)).card → False := by
  intro A L t ρ D S hVar hThree
  let a := ρ (c : A)
  have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
  obtain ⟨T, _, hMove, p, hPattern, _⟩ :=
    exists_monomial_noncubic_triangle N hN c I J U hI S hVar hThree
  rcases hPattern with h | h
  · obtain ⟨hLarge, hZero, hOutside, hVariation⟩ :=
      nontrue_triangle_reindex_data N a I (-J) U p T.exchange_columns
        (congrArg Prod.snd h) (congrArg Prod.fst h) hMove
    exact noncubic_triangle_false_of_fixedSlope hFixed N a ha I (-J) U hI
      (T.exchange_columns.reindex p) hLarge hZero hOutside hVariation
  · obtain ⟨hLarge, hZero, hOutside, hVariation⟩ :=
      nontrue_triangle_reindex_data N a I J U p T
        (congrArg Prod.snd h) (congrArg Prod.fst h) hMove
    exact noncubic_triangle_false_of_fixedSlope hFixed N a ha I J U hI
      (T.reindex p) hLarge hZero hOutside hVariation

end SaariVerification.FiniteLaurentNewtonianSystem
