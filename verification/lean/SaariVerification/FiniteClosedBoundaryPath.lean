import SaariVerification.FiniteClosedBoundaryDynamics
import SaariVerification.FiniteClosedPathRelabel

namespace SaariVerification.FiniteLaurentNewtonianSystem

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4300 in
set_option maxHeartbeats 11400000 in
/-- A finite closed chart excludes both the one-true-edge isolated
triangle and the alternating three-edge path. -/
theorem finite_closed_remaining_patterns_after_path
    {k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (I J U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      3 ≤ (Finset.univ.filter (fun e => ρ (S.edge e) = 0)).card →
      ∃ p : Equiv.Perm (Fin 4),
        let g := EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3)))
        let h := EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3)))
        let triangle : EdgeMask × EdgeMask :=
          (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
        let path : EdgeMask × EdgeMask :=
          (⟨true, false, false, false, false, true⟩, ⟨false, false, false, true, false, false⟩)
        ((g, h) ∈ EdgeMask.finiteClosedPatterns ∧ (g, h) ≠ triangle ∧ (g, h) ≠ path) ∨
          ((h, g) ∈ EdgeMask.finiteClosedPatterns ∧ (h, g) ≠ triangle ∧ (h, g) ≠ path) := by
  intro A L t ρ D S hThree
  obtain ⟨p, hCases⟩ := finite_closed_remaining_patterns N hN c I J U hI S hThree
  obtain ⟨T, hPos, _⟩ := exists_monomial_time N hN c I J U S
  let a := ρ (c : A)
  have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
  let mask (v : Fin 4 → A) := EdgeMask.ofCoordinates (ρ (v (p 0))) (ρ (v (p 1))) (ρ (v (p 2))) (ρ (v (p 3)))
  have hMX : mask T.x = mask S.x := by
    simp only [mask, show ∀ i, ρ (T.x i) = ρ (S.x i) from fun i => (hPos i).1]
  have hMY : mask T.y = mask S.y := by
    simp only [mask, show ∀ i, ρ (T.y i) = ρ (S.y i) from fun i => (hPos i).2]
  let path : EdgeMask × EdgeMask :=
    (⟨true, false, false, false, false, true⟩, ⟨false, false, false, true, false, false⟩)
  have hForward : (mask S.x, mask S.y) ≠ path := by
    intro h
    have hT : (mask T.x, mask T.y) = path := by rw [hMX, hMY]; exact h
    exact closed_alternating_path_false N hN a ha I J U p T (congrArg Prod.fst hT) (congrArg Prod.snd hT)
  have hReverse : (mask S.y, mask S.x) ≠ path := by
    intro h
    have hT : (mask T.y, mask T.x) = path := by rw [hMX, hMY]; exact h
    exact closed_alternating_path_false N hN a ha I (-J) U p T.exchange_columns
      (congrArg Prod.fst hT) (congrArg Prod.snd hT)
  refine ⟨p, ?_⟩
  rcases hCases with ⟨h, ht⟩ | ⟨h, ht⟩
  · exact Or.inl ⟨h, ht, hForward⟩
  · exact Or.inr ⟨h, ht, hReverse⟩

end SaariVerification.FiniteLaurentNewtonianSystem
