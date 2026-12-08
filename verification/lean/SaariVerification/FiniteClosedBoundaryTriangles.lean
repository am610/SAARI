import SaariVerification.FiniteClosedBoundaryTrueAttached
import SaariVerification.FiniteClosedFiveZeroChart

namespace SaariVerification.FiniteLaurentNewtonianSystem

open scoped LaurentSeries PowerSeries

private def nontrueTriangle : EdgeMask × EdgeMask :=
  (⟨false, false, false, true, true, true⟩, ⟨false, false, false, false, false, false⟩)

private def trueTriple : EdgeMask × EdgeMask :=
  (⟨true, true, false, true, false, false⟩, ⟨true, true, false, true, false, false⟩)

private def fiveZeros : EdgeMask × EdgeMask :=
  (⟨true, true, false, true, false, false⟩, ⟨true, false, true, false, true, false⟩)

private theorem remaining_triangle_masks (g h : EdgeMask)
    (hMem : (g, h) ∈ EdgeMask.finiteClosedPatterns)
    (hPair : (g, h) ≠ (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩))
    (hPath : (g, h) ≠ (⟨true, false, false, false, false, true⟩, ⟨false, false, false, true, false, false⟩))
    (hAtt : (g, h) ≠ (⟨false, false, false, true, true, true⟩, ⟨true, false, false, false, false, false⟩))
    (hTrueAtt : (g, h) ≠ (⟨true, true, false, true, false, false⟩, ⟨true, false, false, false, false, true⟩))
    (hFive : (g, h) ≠ fiveZeros) : (g, h) = nontrueTriangle ∨ (g, h) = trueTriple := by
  change (g, h) ∈ [nontrueTriangle,
    (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩),
    (⟨false, false, false, true, true, true⟩, ⟨true, false, false, false, false, false⟩),
    (⟨true, false, false, false, false, true⟩, ⟨false, false, false, true, false, false⟩), trueTriple, fiveZeros,
    (⟨true, true, false, true, false, false⟩, ⟨true, false, false, false, false, true⟩)] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with he | he | he | he | he | he | he
  · exact Or.inl he
  · exact (hPair he).elim
  · exact (hAtt he).elim
  · exact (hPath he).elim
  · exact Or.inr he
  · exact (hFive he).elim
  · exact (hTrueAtt he).elim

set_option maxRecDepth 4500 in
set_option maxHeartbeats 13100000 in
/-- With five-zero charts and both attachments excluded, the finite
boundary reduces to the isolated nontrue triangle and the true triple. -/
theorem finite_closed_remaining_triangle_patterns
    {k K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K]
    [Algebra k K] [DecidableEq K]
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
        (g, h) = nontrueTriangle ∨ (h, g) = nontrueTriangle ∨ (g, h) = trueTriple := by
  intro A L t ρ D S hThree
  obtain ⟨p, hCases⟩ := finite_closed_remaining_patterns_after_true_attached N hN c I J U hI S hThree
  obtain ⟨T, hPos, _⟩ := exists_monomial_time N hN c I J U S
  let a := ρ (c : A)
  have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
  let mask (v : Fin 4 → A) := EdgeMask.ofCoordinates (ρ (v (p 0))) (ρ (v (p 1))) (ρ (v (p 2))) (ρ (v (p 3)))
  have hMX : mask T.x = mask S.x := by
    simp only [mask, show ∀ i, ρ (T.x i) = ρ (S.x i) from fun i => (hPos i).1]
  have hMY : mask T.y = mask S.y := by
    simp only [mask, show ∀ i, ρ (T.y i) = ρ (S.y i) from fun i => (hPos i).2]
  have hForward : (mask S.x, mask S.y) ≠ fiveZeros := by
    intro h
    have ht : (mask T.x, mask T.y) = fiveZeros := by rw [hMX, hMY]; exact h
    exact closed_five_zero_false N hN a ha I (-J) U p T.exchange_columns
      (congrArg Prod.snd ht) (congrArg Prod.fst ht)
  have hReverse : (mask S.y, mask S.x) ≠ fiveZeros := by
    intro h
    have ht : (mask T.y, mask T.x) = fiveZeros := by rw [hMX, hMY]; exact h
    exact closed_five_zero_false N hN a ha I J U p T (congrArg Prod.snd ht) (congrArg Prod.fst ht)
  refine ⟨p, ?_⟩
  rcases hCases with ⟨h, ht, hp, ha, hta⟩ | ⟨h, ht, hp, ha, hta⟩
  · rcases remaining_triangle_masks _ _ h ht hp ha hta hForward with hn | hTrue
    · exact Or.inl hn
    · exact Or.inr (Or.inr hTrue)
  · rcases remaining_triangle_masks _ _ h ht hp ha hta hReverse with hn | hTrue
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd hTrue) (congrArg Prod.fst hTrue)))

end SaariVerification.FiniteLaurentNewtonianSystem
