import SaariVerification.OrbitBoundaryDivisor

namespace SaariVerification.NewtonianTrajectory

/-- At a finite pole of a complementary partial potential, two adjacent
    edges have vanishing signed-length residues. -/
theorem finite_complementary_pole_has_adjacent_zero_lengths {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) [q.signedDistanceIdeal.IsPrime]
    {A K : Type*} [CommRing A] [IsLocalRing A] [Field K] [Algebra ℂ A] [Algebra ℂ K]
    (b : q.SignedDistanceField →ₐ[ℂ] K) (f : A →ₐ[ℂ] K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hU : ∀ t ∈ times, q.potential t = q.potential t₀)
    (s : Fin 3) (hPole : b (q.complementaryPotential s) ∉ f.toRingHom.range)
    (r : Fin 6 → A) (hr : ∀ e, f (r e) = b (q.signedLength e)) :
    ∃ e d : Fin 6, e ≠ d ∧ IsLocalRing.residue A (r e) = 0 ∧
      IsLocalRing.residue A (r d) = 0 ∧
      ((fourPairs e).1 = (fourPairs d).1 ∨ (fourPairs e).1 = (fourPairs d).2 ∨
        (fourPairs e).2 = (fourPairs d).1 ∨ (fourPairs e).2 = (fourPairs d).2) := by
  let B := f.toRingHom.range.comap b.toRingHom
  have hGround (a : ℂ) : algebraMap ℂ q.SignedDistanceField a ∈ B :=
    ⟨algebraMap ℂ A a, (f.commutes a).trans (b.commutes a).symm⟩
  obtain ⟨e, d, he, hp₁, hp₂, hAdj⟩ := q.complementaryPotential_pole_has_adjacent_edges
    ht₀ hU B hGround s hPole
  have hZero (a : Fin 6) (ha : (q.signedLength a)⁻¹ ∉ B) : IsLocalRing.residue A (r a) = 0 := by
    by_contra h
    have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h
    apply ha
    refine ⟨(↑hu.unit⁻¹ : A), ?_⟩
    change f (↑hu.unit⁻¹ : A) = b ((q.signedLength a)⁻¹)
    rw [map_units_inv f, hu.unit_spec, hr, map_inv₀]
  exact ⟨e, d, he, hZero e hp₁, hZero d hp₂, hAdj⟩

end SaariVerification.NewtonianTrajectory
