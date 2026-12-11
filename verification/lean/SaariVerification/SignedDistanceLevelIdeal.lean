import SaariVerification.FourBodyDistanceRelations

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

def signedLengthEdge (i : Fin 6) : DistancePolynomial (Fin 4) := MvPolynomial.X (fourPairs i)

def signedLengthGram : DistancePolynomial (Fin 4) :=
  doubledGram (signedLengthEdge 0 ^ 2) (signedLengthEdge 1 ^ 2) (signedLengthEdge 2 ^ 2)
    (signedLengthEdge 3 ^ 2) (signedLengthEdge 4 ^ 2) (signedLengthEdge 5 ^ 2)

def signedLengthInertia (I : ℝ) : DistancePolynomial (Fin 4) :=
  (∑ i, signedLengthEdge i ^ 2) - MvPolynomial.C ((4 * I : ℝ) : ℂ)

def signedLengthPotential (U : ℝ) : DistancePolynomial (Fin 4) :=
  MvPolynomial.C (U : ℂ) * (∏ i, signedLengthEdge i) -
    ∑ i, ∏ j ∈ Finset.univ.erase i, signedLengthEdge j

/-- The fixed-inertia and fixed-potential level in ordered signed-length coordinates. -/
def signedLengthLevelIdeal (I U : ℝ) : Ideal (DistancePolynomial (Fin 4)) :=
  Ideal.span ((Set.range (fun i : Fin 4 => MvPolynomial.X (i, i)) ∪
    Set.range (fun e : Fin 4 × Fin 4 => MvPolynomial.X e - MvPolynomial.X e.swap)) ∪
    {signedLengthGram, signedLengthInertia I, signedLengthPotential U})

theorem signedLengthLevel_diagonal_mem (I U : ℝ) (i : Fin 4) :
    MvPolynomial.X (i, i) ∈ signedLengthLevelIdeal I U :=
  Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))

theorem signedLengthLevel_symmetry_mem (I U : ℝ) (i j : Fin 4) :
    MvPolynomial.X (i, j) - MvPolynomial.X (j, i) ∈ signedLengthLevelIdeal I U :=
  Ideal.subset_span (Or.inl (Or.inr ⟨(i, j), rfl⟩))

theorem signedLengthLevel_gram_mem (I U : ℝ) : signedLengthGram ∈ signedLengthLevelIdeal I U :=
  Ideal.subset_span (Or.inr (by simp))

theorem signedLengthLevel_inertia_mem (I U : ℝ) : signedLengthInertia I ∈ signedLengthLevelIdeal I U :=
  Ideal.subset_span (Or.inr (by simp))

theorem signedLengthLevel_potential_mem (I U : ℝ) : signedLengthPotential U ∈ signedLengthLevelIdeal I U :=
  Ideal.subset_span (Or.inr (by simp))

theorem signedLengthLevelIdeal_le_signedDistanceIdeal {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (t₀ : ℝ) (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hU : ∀ t ∈ times, q.potential t = q.potential t₀) :
    signedLengthLevelIdeal (q.moment t₀) (q.potential t₀) ≤ q.signedDistanceIdeal := by
  let e := Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal
  have hCoin (f : DistancePolynomial (Fin 4)) (hf : e f = 0) : f ∈ q.signedDistanceIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp hf
  have hEdge (i : Fin 6) : e (signedLengthEdge i) = q.signedEdge i := rfl
  apply Ideal.span_le.mpr
  rintro f ((⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | h)
  · apply hCoin
    exact q.signedCoordinate_self i
  · apply hCoin
    rw [map_sub]
    exact sub_eq_zero.mpr (q.signedCoordinate_comm i j)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · apply hCoin
      simp only [signedLengthGram, doubledGram, map_mul, map_add, map_sub, map_pow, map_ofNat, hEdge]
      exact q.signedEdge_gram
    · apply hCoin
      simp only [signedLengthInertia, map_sub, map_sum, map_pow, hEdge, AlgHom.commutes]
      exact sub_eq_zero.mpr (q.signedEdge_inertia hcenter hI)
    · apply hCoin
      simp only [signedLengthPotential, map_sub, map_mul, map_prod, map_sum, hEdge, AlgHom.commutes]
      exact sub_eq_zero.mpr (q.signedEdge_potential hU)

end

end SaariVerification.NewtonianTrajectory
