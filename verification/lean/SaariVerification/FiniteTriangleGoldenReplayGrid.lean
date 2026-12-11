import SaariVerification.FiniteTriangleGoldenNumeratorSlopeChecks

namespace SaariVerification.GoldenNumeratorSlopeChecks.ReplayGrid

open TriangleCoefficient GoldenConicPolynomials PhysicalJetGrid

variable {R : Type*} [CommRing R]

/-- The physical and archived sides can be calculated in any rational
coefficient ring admitting the required slope specialization. -/
def physical (ν : ℚ →+* R) (root slope invDen : R) (i : Fin 4) (s t : Fin 7) : R :=
  let h : ℚ := s.val+1
  multiplierModel (ν (1/3)) root slope i * ((ν h)^(i.val+3) *
    goldenConicPotentialReplay ν root slope (ν h) (ν h⁻¹) invDen (ν (t.val : ℚ)) (i.val+2))

def numerator (ν : ℚ →+* R) (root slope : R) (i : Fin 4) (s t : Fin 7) : R :=
  let h := ν ((s.val : ℚ)+1)
  h^(i.val%2) * archive false i root slope h (ν (t.val : ℚ))

theorem transfer (ν : ℚ →+* R) (root slope invDen : R) (i : Fin 4) (s t : Fin 7)
    (he : physical ν root slope invDen i s t = numerator ν root slope i s t)
    {K : Type} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (f : R →+* K) (ha' : f root = a) (hq : f slope = q)
    (hi : f invDen = (goldenConicDenominator (1/3 : K) a q)⁻¹) :
    let p := terminalColumns false a
    let h : K := ((s.val+1 : ℕ) : K)
    let w : K := t.val
    let j := i.val+2
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    multiplier false i a q * (h^(j+1) *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w) (j+1)).potentialCoeff j) =
      h^(i.val%2) * terminalRecordedJet false a q h w i := by
  intro p h w j hg
  obtain ⟨hφ,_⟩ := triangleGoldenAngular_parameters a ha
  let x := triangleColumnFromDifferences (1 : K) a
  have hp : p = (x, x, ![1, 1-a, a-2]) := by
    change (triangleProportionalColumn (1-a), triangleProportionalColumn (1-a),
      triangleNormalizedReciprocals (1-a)) = _
    rw [triangle_golden_column a hφ]
    congr 2
    funext k
    fin_cases k
    · rfl
    · rfl
    · change -1-(1-a) = a-2
      ring
  rw [hp] at hg ⊢
  have hRat : f.comp ν = Rat.castHom K := Subsingleton.elim _ _
  have hc (v : ℚ) : f (ν v) = (Rat.castHom K) v := DFunLike.congr_fun hRat v
  have hthird : f (ν (1/3)) = (1/3 : K) := by rw [hc, map_div₀, map_one, map_ofNat]
  let z : ℚ := s.val+1
  have hz : f (ν z) = h := by simp [hc, h, z]
  have hzi : f (ν z⁻¹) = h⁻¹ := by rw [hc, map_inv₀, ← hc, hz]
  have hy : f (ν (t.val : ℚ)) = w := by simp [hc,w]
  have hm := map_goldenConicPotentialReplay f ν root slope (ν z) (ν z⁻¹) invDen (ν (t.val : ℚ)) j
  rw [ha', hq, hzi, hz, hi, hy] at hm
  have hm' := hm hφ rfl rfl hg
  have e := congrArg f he
  change f (multiplierModel (ν (1/3)) root slope i * ((ν z)^(j+1) *
    goldenConicPotentialReplay ν root slope (ν z) (ν z⁻¹) invDen (ν (t.val : ℚ)) j)) =
    f ((ν z)^(i.val%2) * archive false i root slope (ν z) (ν (t.val : ℚ))) at e
  simpa only [map_mul, map_pow, map_model, map_archive, hthird, ha', hq, hz, hy, hm',
    model_eq a q i ha, archive_eq] using e

end SaariVerification.GoldenNumeratorSlopeChecks.ReplayGrid
