import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import SaariVerification.MacaulaySpan

namespace SaariVerification

open MvPolynomial

noncomputable section

variable {σ κ R L : Type*} [Fintype σ] [Fintype κ]
  [CommRing R] [IsDomain R] [Algebra ℂ R] [Field L]

/-- A finite homogeneous system with a nonzero generic solution has a
nonzero solution at every complex specialization of its coefficients.
If a fiber were empty in projective space, its degree monomials would
span in some degree, and that span would lift to the fraction field. -/
theorem exists_nonzero_zero_of_homogeneous_specialization
    (ev : R →ₐ[ℂ] ℂ) (b : R →+* L) (hb : Function.Injective b)
    (f : κ → MvPolynomial σ R) (degree : κ → ℕ)
    (hf : ∀ j, (f j).IsHomogeneous (degree j))
    (v : σ → L) (hv : v ≠ 0) (h : ∀ j, eval₂ b v (f j) = 0) :
    ∃ w : σ → ℂ, w ≠ 0 ∧ ∀ j, eval₂ ev.toRingHom w (f j) = 0 := by
  classical
  by_contra! hNo
  let f₀ (j : κ) := map ev.toRingHom (f j)
  let J := Ideal.span (Set.range f₀)
  have hPowers (i : σ) : ∃ n : ℕ, X i ^ n ∈ J := by
    apply Ideal.mem_radical_iff.mp
    rw [← vanishingIdeal_zeroLocus_eq_radical]
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    have hw₀ : w = 0 := by
      by_contra hn
      obtain ⟨j, hj⟩ := hNo w hn
      have he := hw (f₀ j) (Ideal.subset_span (Set.mem_range_self j))
      change eval₂ (RingHom.id ℂ) w (map ev.toRingHom (f j)) = 0 at he
      rw [eval₂_map, RingHom.id_comp] at he
      exact hj he
    rw [eval_X, hw₀, Pi.zero_apply]
  obtain ⟨D, hD, hSpan⟩ := exists_degree_monomials_mem_ideal J hPowers
  let F := FractionRing R
  let a := algebraMap R F
  let g : F →+* L := IsFractionRing.lift hb
  have hg : g.comp a = b := by
    ext x
    exact IsFractionRing.lift_algebraMap (K := F) hb x
  let fF (j : κ) := map a (f j)
  have hIdeal : Ideal.span (Set.range fF) ≤ RingHom.ker (eval₂Hom g v) :=
    Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      change eval₂ g v (map a (f j)) = 0
      rw [eval₂_map, hg]
      exact h j)
  apply hv
  funext i
  have hm := degree_monomials_mem_span_of_specialization (F := F) ev D degree f hf
    (fun d hd => hSpan d hd.ge) (Finsupp.single i D)
    (Finsupp.degree_single i D)
  rw [← X_pow_eq_monomial] at hm
  have he : eval₂Hom g v (X i ^ D) = 0 := hIdeal hm
  rw [map_pow, eval₂Hom_X'] at he
  exact (pow_eq_zero he : v i = 0)

end

end SaariVerification
