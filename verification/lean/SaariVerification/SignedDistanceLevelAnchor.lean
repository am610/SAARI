import SaariVerification.OrbitDimension
import SaariVerification.SignedDistanceLevelDimension
import SaariVerification.SignedDistanceMinimalComponents

namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 180000

set_option maxHeartbeats 900000 in
/-- Every level prime contained in the orbit ideal has dimension at most
three if the orbit has a real point in the rank-two chart. -/
theorem signedLengthLevel_prime_krullDim_le_of_anchor {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hchart : q.physicalGramMinor t₀ ≠ 0) (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime]
    (hLevel : signedLengthLevelIdeal (q.moment t₀) (q.potential t₀) ≤ P)
    (hOrbit : P ≤ q.signedDistanceIdeal) : ringKrullDim (DistancePolynomial (Fin 4) ⧸ P) ≤ 3 := by
  let R := DistancePolynomial (Fin 4) ⧸ P
  let K := FractionRing R
  let f := IsScalarTower.toAlgHom ℂ R K
  let ev := q.evalSignedCoordinateRing t₀ ht₀
  let e := ev.comp (Ideal.Quotient.mkₐ ℂ q.signedDistanceIdeal)
  let g : R →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P e (fun p hp => by
    change ev (Ideal.Quotient.mk q.signedDistanceIdeal p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hOrbit hp), map_zero])
  let r (i : Fin 6) : R := Ideal.Quotient.mk P (signedLengthEdge i)
  let d (i : Fin 6) := (r i) ^ 2
  let d₀ (i : Fin 6) := (q.fourDistance t₀ i) ^ 2
  let cross (a b c : Fin 6) := algebraMap ℂ R (1 / 2 : ℂ) * (d a + d b - d c)
  let cross₀ (a b c : Fin 6) := (d₀ a + d₀ b - d₀ c) / 2
  let Δ := d 2 * d 4 - cross 2 4 0 ^ 2
  let n := d 4 * cross 2 5 1 - cross 2 4 0 * cross 4 5 3
  have hg (i : Fin 6) : g (r i) = (q.fourDistance t₀ i : ℂ) :=
    q.eval_signedEdge t₀ ht₀ i
  have hgd (i : Fin 6) : g (d i) = (d₀ i : ℂ) := by
    simp only [d, d₀, map_pow, hg, Complex.ofReal_pow]
  have hcross (a b c : Fin 6) : g (cross a b c) = (cross₀ a b c : ℂ) := by
    dsimp only [cross]
    rw [map_mul g, g.commutes, map_sub g, map_add g, hgd, hgd, hgd]
    simp only [cross₀, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat]
    change (1 / 2 : ℂ) * _ = _
    ring
  have hΔ : g Δ = (q.physicalGramMinor t₀ : ℂ) := by
    simp only [Δ, map_sub, map_mul, map_pow, hgd, hcross, physicalGramMinor, d₀, cross₀,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
  have hn : g n = ((d₀ 4 * cross₀ 2 5 1 - cross₀ 2 4 0 * cross₀ 4 5 3 : ℝ) : ℂ) := by
    simp only [n, map_sub, map_mul, hgd, hcross, Complex.ofReal_sub, Complex.ofReal_mul]
  have hNonzero := chart_coefficient_nonzero f.toRingHom (IsFractionRing.injective R K)
    g.toRingHom n Δ _ _ hn hΔ hchart
  let dK (i : Fin 6) := (levelFractionEvaluation P (signedLengthEdge i)) ^ 2
  have hfd (i : Fin 6) : f (d i) = dK i := map_pow f _ _
  have hfCross (a b c : Fin 6) : f (cross a b c) = (dK a + dK b - dK c) / 2 := by
    dsimp only [cross]
    rw [map_mul f, f.commutes, map_sub f, map_add f, hfd, hfd, hfd]
    rw [map_div₀, map_one, map_ofNat]
    ring
  have hfΔ : f Δ = dK 2 * dK 4 - ((dK 2 + dK 4 - dK 0) / 2) ^ 2 := by
    dsimp only [Δ]
    rw [map_sub f, map_mul f (d 2) (d 4), map_pow f (cross 2 4 0) 2, hfd 2, hfd 4, hfCross]
  have hfn : f n = dK 4 * ((dK 2 + dK 5 - dK 1) / 2) -
      ((dK 2 + dK 4 - dK 0) / 2) * ((dK 4 + dK 5 - dK 3) / 2) := by
    dsimp only [n]
    rw [map_sub f, map_mul f (d 4) (cross 2 5 1), map_mul f (cross 2 4 0) (cross 4 5 3), hfd 4,
      hfCross 2 5 1, hfCross 2 4 0, hfCross 4 5 3]
  change f Δ ≠ 0 ∧ inertiaDiagonalCoefficient (f n / f Δ) ≠ 0 at hNonzero
  rw [hfΔ, hfn] at hNonzero
  have hr (i : Fin 6) : levelFractionEvaluation P (signedLengthEdge i) ≠ 0 := by
    change f (r i) ≠ 0
    intro h
    have hz : r i = 0 := (IsFractionRing.injective R K) (h.trans (map_zero f).symm)
    have he := (hg i).symm.trans (by rw [hz, map_zero])
    exact (q.fourDistance_pos ht₀ i).ne' (Complex.ofReal_eq_zero.mp he)
  exact signedLengthLevel_prime_krullDim_le _ _ (q.moment_positive ht₀) P hLevel hr hNonzero.1 hNonzero.2

set_option maxHeartbeats 700000 in
/-- At dimension three, an anchored constant-inertia orbit already
selects a minimal prime of the signed level. -/
theorem signedDistanceIdeal_mem_level_minimalPrimes {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hchart : q.physicalGramMinor t₀ ≠ 0)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing) :
    q.signedDistanceIdeal ∈ (signedLengthLevelIdeal (q.moment t₀) (q.potential t₀)).minimalPrimes := by
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  have hU (t : ℝ) (ht : t ∈ times) := (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  apply q.signedDistanceIdeal_mem_minimalPrimes _ (q.signedLengthLevelIdeal_le_signedDistanceIdeal t₀ hcenter hI hU) 3 _ hDim
  intro P hP hOrbit
  letI : P.IsPrime := hP.1.1
  exact q.signedLengthLevel_prime_krullDim_le_of_anchor ht₀ hchart P hP.1.2 hOrbit

end

end SaariVerification.NewtonianTrajectory
