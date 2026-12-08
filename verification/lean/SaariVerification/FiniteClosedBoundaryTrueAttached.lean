import SaariVerification.FiniteClosedBoundaryAttached
import SaariVerification.FiniteClosedTrueAttachedChart

namespace SaariVerification.FiniteLaurentNewtonianSystem

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4500 in
set_option maxHeartbeats 13000000 in
/-- The exact finite chart also excludes an attached triangle
with one true pair. -/
theorem finite_closed_remaining_patterns_after_true_attached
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
        let triangle : EdgeMask × EdgeMask :=
          (⟨false, false, false, true, true, true⟩, ⟨false, false, false, true, false, false⟩)
        let path : EdgeMask × EdgeMask :=
          (⟨true, false, false, false, false, true⟩, ⟨false, false, false, true, false, false⟩)
        let attached : EdgeMask × EdgeMask :=
          (⟨false, false, false, true, true, true⟩, ⟨true, false, false, false, false, false⟩)
        let trueAttached : EdgeMask × EdgeMask :=
          (⟨true, true, false, true, false, false⟩, ⟨true, false, false, false, false, true⟩)
        ((g, h) ∈ EdgeMask.finiteClosedPatterns ∧ (g, h) ≠ triangle ∧ (g, h) ≠ path ∧ (g, h) ≠ attached ∧ (g, h) ≠ trueAttached) ∨
          ((h, g) ∈ EdgeMask.finiteClosedPatterns ∧ (h, g) ≠ triangle ∧ (h, g) ≠ path ∧ (h, g) ≠ attached ∧ (h, g) ≠ trueAttached) := by
  intro A L t ρ D S hThree
  obtain ⟨p, hCases⟩ := finite_closed_remaining_patterns_after_attached N hN c I J U hI S hThree
  obtain ⟨T, hPos, _⟩ := exists_monomial_time N hN c I J U S
  let a := ρ (c : A)
  have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
  let mask (v : Fin 4 → A) := EdgeMask.ofCoordinates (ρ (v (p 0))) (ρ (v (p 1))) (ρ (v (p 2))) (ρ (v (p 3)))
  have hMX : mask T.x = mask S.x := by
    simp only [mask, show ∀ i, ρ (T.x i) = ρ (S.x i) from fun i => (hPos i).1]
  have hMY : mask T.y = mask S.y := by
    simp only [mask, show ∀ i, ρ (T.y i) = ρ (S.y i) from fun i => (hPos i).2]
  let trueAttached : EdgeMask × EdgeMask :=
    (⟨true, true, false, true, false, false⟩, ⟨true, false, false, false, false, true⟩)
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
  let p' := σ.trans p
  let mask' (v : Fin 4 → A) := EdgeMask.ofCoordinates
    (ρ (v (p' 0))) (ρ (v (p' 1))) (ρ (v (p' 2))) (ρ (v (p' 3)))
  have hRel (v : Fin 4 → A) : mask' v = (mask v).relabel σ :=
    (EdgeMask.relabel_ofCoordinates (fun i => ρ (v (p i))) σ).symm
  have hPlus : trueAttached.2.relabel σ = ⟨true, false, false, false, false, true⟩ := rfl
  have hMinus : trueAttached.1.relabel σ = ⟨false, false, false, true, true, true⟩ := rfl
  have hForward : (mask S.x, mask S.y) ≠ trueAttached := by
    intro h
    have hT : (mask T.x, mask T.y) = trueAttached := by rw [hMX, hMY]; exact h
    have hx₀ : mask T.y = trueAttached.2 := congrArg Prod.snd hT
    have hy₀ : mask T.x = trueAttached.1 := congrArg Prod.fst hT
    have hx : mask' T.y = ⟨true, false, false, false, false, true⟩ := by
      rw [hRel, hx₀, hPlus]
    have hy : mask' T.x = ⟨false, false, false, true, true, true⟩ := by
      rw [hRel, hy₀, hMinus]
    exact closed_true_attached_triangle_false N hN a ha I (-J) U p' T.exchange_columns hx hy
  have hReverse : (mask S.y, mask S.x) ≠ trueAttached := by
    intro h
    have hT : (mask T.y, mask T.x) = trueAttached := by rw [hMX, hMY]; exact h
    have hx₀ : mask T.x = trueAttached.2 := congrArg Prod.snd hT
    have hy₀ : mask T.y = trueAttached.1 := congrArg Prod.fst hT
    have hx : mask' T.x = ⟨true, false, false, false, false, true⟩ := by
      rw [hRel, hx₀, hPlus]
    have hy : mask' T.y = ⟨false, false, false, true, true, true⟩ := by
      rw [hRel, hy₀, hMinus]
    exact closed_true_attached_triangle_false N hN a ha I J U p' T hx hy
  refine ⟨p, ?_⟩
  rcases hCases with ⟨h, ht, hp, ha⟩ | ⟨h, ht, hp, ha⟩
  · exact Or.inl ⟨h, ht, hp, ha, hForward⟩
  · exact Or.inr ⟨h, ht, hp, ha, hReverse⟩

end SaariVerification.FiniteLaurentNewtonianSystem
