import SaariVerification.FiniteTransverseBoundaryPatterns
import SaariVerification.FiniteTransverseNontrueTriangleRelabel
import SaariVerification.FiniteTransversePathRelabel

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12000000 in
/-- The finite transverse curve cases reduce to an attached triangle or an
isolated triangle with a noncubic leading reciprocal profile. -/
theorem exists_monomial_triangle_or_attachment {k K : Type*}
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
        ∃ p : Equiv.Perm (Fin 4),
          let g := EdgeMask.ofCoordinates (ρ (T.x (p 0))) (ρ (T.x (p 1))) (ρ (T.x (p 2))) (ρ (T.x (p 3)))
          let h := EdgeMask.ofCoordinates (ρ (T.y (p 0))) (ρ (T.y (p 1))) (ρ (T.y (p 2))) (ρ (T.y (p 3)))
          let triple : EdgeMask := ⟨false, false, false, true, true, true⟩
          let discrete : EdgeMask := ⟨false, false, false, false, false, false⟩
          let attachment : EdgeMask := ⟨true, false, false, false, false, false⟩
          ((g, h) = (triple, attachment) ∨ (h, g) = (triple, attachment)) ∨
          (((g, h) = (triple, discrete) ∨ (h, g) = (triple, discrete)) ∧
            ∃ (n : ℕ) (u : Fin 3 → Aˣ), 0 < n ∧ 2 * n = N ∧
              T.length (p 1) (p 2) = PowerSeries.X ^ n * (u 0 : A) ∧
              T.length (p 2) (p 3) = PowerSeries.X ^ n * (u 1 : A) ∧
              T.length (p 3) (p 1) = PowerSeries.X ^ n * (u 2 : A) ∧
              let z (i : Fin 3) := (ρ (u i : A))⁻¹
              let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
              let w := z 0 * z 1 * z 2
              q ^ 3 + 8 * w ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * w ^ 2 + 9 * w ^ 4 = 0) := by
  intro A L t ρ a D E S hVar hThree
  obtain ⟨p, hp⟩ := finite_transverse_curve_remaining_residue_patterns N hN c
    S.x S.y S.length I U hI S.length_symm S.length_ne_zero S.length_sq S.acceleration_x S.acceleration_y
    S.centered_x S.centered_y S.moment S.potential hVar hThree
  obtain ⟨T, hPositions, hLengths⟩ := exists_monomial_time N hN c I J U S
  have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
  have hTX (i : Fin 4) : ρ (T.x i) = ρ (S.x i) := (hPositions i).1
  have hTY (i : Fin 4) : ρ (T.y i) = ρ (S.y i) := (hPositions i).2
  let mask (v : Fin 4 → A) := EdgeMask.ofCoordinates (ρ (v (p 0))) (ρ (v (p 1))) (ρ (v (p 2))) (ρ (v (p 3)))
  have hMX : mask T.x = mask S.x := by simp only [mask, hTX]
  have hMY : mask T.y = mask S.y := by simp only [mask, hTY]
  let excluded : EdgeMask × EdgeMask :=
    (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
  have hCases : ((mask T.x, mask T.y) ∈ EdgeMask.finiteDivisorPatterns ∧ (mask T.x, mask T.y) ≠ excluded) ∨
      ((mask T.y, mask T.x) ∈ EdgeMask.finiteDivisorPatterns ∧ (mask T.y, mask T.x) ≠ excluded) := by
    rw [hMX, hMY]
    exact hp
  obtain ⟨e, he⟩ := hVar
  have hEdge : ρ (T.edge e) = ρ (S.edge e) := hLengths (fourPairs e).1 (fourPairs e).2
  have hMove : ∃ e, ρ (T.edge e) ∉ (algebraMap k K).range := ⟨e, hEdge.symm ▸ he⟩
  refine ⟨T, hLengths, p, ?_⟩
  rcases hCases with ⟨h, hNo⟩ | ⟨h, hNo⟩
  · rcases List.mem_cons.mp h with hIso | ht
    · exact Or.inr ⟨Or.inl hIso, nontrue_triangle_profiles N a ha I (-J) U hI p T.exchange_columns
        (congrArg Prod.snd hIso) (congrArg Prod.fst hIso) hMove⟩
    · rcases List.mem_cons.mp ht with hTrue | ht
      · exact (hNo hTrue).elim
      · rcases List.mem_cons.mp ht with hAttach | hPath
        · exact Or.inl (Or.inl hAttach)
        · have hP := List.mem_singleton.mp hPath
          exact (alternating_path_false N a ha I J U p T
            (congrArg Prod.fst hP) (congrArg Prod.snd hP) hMove).elim
  · rcases List.mem_cons.mp h with hIso | ht
    · exact Or.inr ⟨Or.inr hIso, nontrue_triangle_profiles N a ha I J U hI p T
        (congrArg Prod.snd hIso) (congrArg Prod.fst hIso) hMove⟩
    · rcases List.mem_cons.mp ht with hTrue | ht
      · exact (hNo hTrue).elim
      · rcases List.mem_cons.mp ht with hAttach | hPath
        · exact Or.inl (Or.inr hAttach)
        · have hP := List.mem_singleton.mp hPath
          exact (alternating_path_false N a ha I (-J) U p T.exchange_columns
            (congrArg Prod.fst hP) (congrArg Prod.snd hP) hMove).elim

end

end SaariVerification.FiniteLaurentNewtonianSystem
