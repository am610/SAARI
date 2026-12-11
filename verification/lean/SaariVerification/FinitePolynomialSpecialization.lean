import Mathlib.RingTheory.Nullstellensatz

namespace SaariVerification

/-- Every finite tuple over an extension of an algebraically closed
field has a specialization preserving all its polynomial identities
over the base field. Nonvanishing conditions can be preserved by
including the corresponding inverses in the tuple. -/
theorem finite_tuple_polynomial_specialization
    {k K ι : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Finite ι]
    (x : ι → K) :
    ∃ y : ι → k, ∀ p : MvPolynomial ι k, MvPolynomial.aeval x p = 0 → MvPolynomial.eval y p = 0 := by
  let I : Ideal (MvPolynomial ι k) := RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom
  have hI : I ≠ ⊤ := by
    intro h
    have he : (1 : MvPolynomial ι k) ∈ I := h.symm ▸ Submodule.mem_top
    have he' : MvPolynomial.aeval x 1 = 0 := he
    exact one_ne_zero ((map_one _).symm.trans he')
  have h : (MvPolynomial.zeroLocus I).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hEmpty
    have he := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
    rw [hEmpty, MvPolynomial.vanishingIdeal_empty] at he
    exact hI (Ideal.radical_eq_top.mp he.symm)
  obtain ⟨y, hy⟩ := h
  exact ⟨y, fun p hp => MvPolynomial.mem_zeroLocus_iff.mp hy p hp⟩

end SaariVerification
