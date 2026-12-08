import SaariVerification.FiniteTransverseAttachedRelabel
import SaariVerification.FiniteTransverseCurveReduction

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4100 in
set_option maxHeartbeats 8500000 in
/-- A finite transverse curve divisor with at least three zero lengths
must be an isolated nontrue triangle with a noncubic reciprocal profile. -/
theorem exists_monomial_noncubic_triangle {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (I J U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let a := ρ (c : A)
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∃ e, ρ (S.edge e) ∉ (algebraMap k K).range) →
      3 ≤ (Finset.univ.filter (fun e => ρ (S.edge e) = 0)).card →
      ∃ T : FiniteLaurentNewtonianSystem k K E I J U,
        (∀ i j, ρ (T.length i j) = ρ (S.length i j)) ∧
        (∃ e, ρ (T.edge e) ∉ (algebraMap k K).range) ∧
        ∃ p : Equiv.Perm (Fin 4),
          let g := EdgeMask.ofCoordinates (ρ (T.x (p 0))) (ρ (T.x (p 1))) (ρ (T.x (p 2))) (ρ (T.x (p 3)))
          let h := EdgeMask.ofCoordinates (ρ (T.y (p 0))) (ρ (T.y (p 1))) (ρ (T.y (p 2))) (ρ (T.y (p 3)))
          let triple : EdgeMask := ⟨false, false, false, true, true, true⟩
          let discrete : EdgeMask := ⟨false, false, false, false, false, false⟩
          ((g, h) = (triple, discrete) ∨ (h, g) = (triple, discrete)) ∧
            ∃ (n : ℕ) (u : Fin 3 → Aˣ), 0 < n ∧ 2 * n = N ∧
              T.length (p 1) (p 2) = PowerSeries.X ^ n * (u 0 : A) ∧
              T.length (p 2) (p 3) = PowerSeries.X ^ n * (u 1 : A) ∧
              T.length (p 3) (p 1) = PowerSeries.X ^ n * (u 2 : A) ∧
              let z (i : Fin 3) := (ρ (u i : A))⁻¹
              let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
              let w := z 0 * z 1 * z 2
              q ^ 3 + 8 * w ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * w ^ 2 + 9 * w ^ 4 = 0 := by
  intro A L t ρ a D E S hVar hThree
  obtain ⟨T, hLengths, p, hAttached | hTriangle⟩ :=
    exists_monomial_triangle_or_attachment N hN c I J U hI S hVar hThree
  · have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
    obtain ⟨e, he⟩ := hVar
    have hEdge : ρ (T.edge e) = ρ (S.edge e) := hLengths (fourPairs e).1 (fourPairs e).2
    have hMove : ∃ e, ρ (T.edge e) ∉ (algebraMap k K).range := ⟨e, hEdge.symm ▸ he⟩
    rcases hAttached with h | h
    · exact (attached_triangle_false N a ha I (-J) U hI p T.exchange_columns
        (congrArg Prod.snd h) (congrArg Prod.fst h) hMove).elim
    · exact (attached_triangle_false N a ha I J U hI p T
        (congrArg Prod.snd h) (congrArg Prod.fst h) hMove).elim
  · obtain ⟨e, he⟩ := hVar
    have hEdge : ρ (T.edge e) = ρ (S.edge e) := hLengths (fourPairs e).1 (fourPairs e).2
    exact ⟨T, hLengths, ⟨e, hEdge.symm ▸ he⟩, p, hTriangle⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
