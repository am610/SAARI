import SaariVerification.AdjacentAffineRoots
import SaariVerification.AdjacentResiduePolynomials

/-!
The leading squared signed length has two distinct roots in the residue
parameter when the affine inertia and exterior root constraints hold.
-/
namespace SaariVerification

open Polynomial

/-- The leading squared length factors as a nonzero constant times
    two distinct linear factors over the field of residue constants. -/
theorem adjacent_residue_leading_square_factors {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    {d : Derivation k F F} {I U : F} {q : AdjacentHigherResidue d I U}
    (p : AdjacentResiduePolynomials q) (hI : I ≠ 0) :
    ∃ c v w : derivationConstantSubfield d, c ≠ 0 ∧ v ≠ w ∧
      p.p 0 * p.p 4 = C c * (X - C v) * (X - C w) := by
  let K := derivationConstantSubfield d
  let B := p.p 0 * p.p 4
  let i₀ : K := ⟨I, q.inertia_constant⟩
  have hI₀ : i₀ ≠ 0 := fun he => hI (congrArg Subtype.val he)
  have hB₀ : B ≠ 0 := by
    intro hZero
    have hEval : aeval p.parameter B = q.β ^ 2 := p.leading_evaluates
    rw [hZero, map_zero] at hEval
    exact (pow_ne_zero _ q.β_ne) hEval.symm
  have hSlope (i : Fin 6) (c v : K) (hp : p.p i = C c * X + C v) :
      d ((![q.h, q.l, q.x, q.y, q.a, q.b] : Fin 6 → F) i) = (c : F) := by
    rw [← p.evaluates i, hp]
    change d ((aeval p.parameter : K[X] →ₐ[K] F) (C c * X + C v)) = (c : F)
    rw [map_add (aeval p.parameter : K[X] →ₐ[K] F), map_mul (aeval p.parameter : K[X] →ₐ[K] F),
      aeval_C, aeval_X, aeval_C]
    change d ((c : F) * p.parameter + (v : F)) = (c : F)
    rw [map_add d, d.leibniz, p.derivative, show d (c : F) = 0 from c.property,
      show d (v : F) = 0 from v.property, smul_eq_mul, mul_one, smul_zero, add_zero, add_zero]
  have hConstant (i : Fin 6) (c v : K) (hp : p.p i = C c * X + C v) (hc : c = 0) :
      p.p i = C v := by simp [hp, hc]
  obtain ⟨h₁, h₀, hh⟩ := p.affine 0
  obtain ⟨l₁, l₀, hl⟩ := p.affine 1
  obtain ⟨x₁, x₀, hx⟩ := p.affine 2
  obtain ⟨y₁, y₀, hy⟩ := p.affine 3
  have hRootsX (v : K) (hv : B.eval v ≠ 0) :
      (p.p 2).eval v ≠ 0 ∧ (p.p 2 - p.p 0).eval v ≠ 0 :=
    ⟨(p.roots v hv).1, (p.roots v hv).2.2.1⟩
  have hRootsY (v : K) (hv : B.eval v ≠ 0) :
      (p.p 3).eval v ≠ 0 ∧ (p.p 3 - p.p 1).eval v ≠ 0 :=
    ⟨(p.roots v hv).2.1, (p.roots v hv).2.2.2⟩
  have hRoots : ∃ v w : K, v ≠ w ∧ B.eval v = 0 ∧ B.eval w = 0 := by
    by_cases hh₁ : h₁ = 0
    · by_cases hl₁ : l₁ = 0
      · exfalso
        have hC := hConstant 0 h₁ h₀ hh hh₁
        have lC := hConstant 1 l₁ l₀ hl hl₁
        have hNZ : h₀ ≠ 0 := by
          intro he
          have hEval := p.evaluates 0
          rw [hC, he, C_0, map_zero] at hEval
          exact q.h_ne hEval.symm
        have lNZ : l₀ ≠ 0 := by
          intro he
          have hEval := p.evaluates 1
          rw [lC, he, C_0, map_zero] at hEval
          exact q.l_ne hEval.symm
        obtain ⟨a₁, a₀, ha⟩ := p.affine 4
        have hBaffine : B = C (h₀ * a₁) * X + C (h₀ * a₀) := by
          change p.p 0 * p.p 4 = _
          rw [hC, ha, mul_add, ← mul_assoc, map_mul, map_mul]
        have hdH : d q.h = 0 := by simpa only [hh₁, Subfield.coe_zero] using hSlope 0 h₁ h₀ hh
        have hdL : d q.l = 0 := by simpa only [hl₁, Subfield.coe_zero] using hSlope 1 l₁ l₀ hl
        rcases (q.varies.resolve_left (not_not_intro hdH)).resolve_left (not_not_intro hdL) with hdX | hdY
        · have hc : x₁ ≠ 0 := by
            intro h
            exact hdX (by simpa only [h, Subfield.coe_zero] using hSlope 2 x₁ x₀ hx)
          exact adjacent_affine_leading_square_fixed_gap_false (p.p 2) B x₁ x₀ h₀
            (h₀ * a₁) (h₀ * a₀) hc hNZ hx hBaffine hB₀ (by simpa only [hC] using hRootsX)
        · have hc : y₁ ≠ 0 := by
            intro h
            exact hdY (by simpa only [h, Subfield.coe_zero] using hSlope 3 y₁ y₀ hy)
          exact adjacent_affine_leading_square_fixed_gap_false (p.p 3) B y₁ y₀ l₀
            (h₀ * a₁) (h₀ * a₀) hc lNZ hy hBaffine hB₀ (by simpa only [lC] using hRootsY)
      · have hSwap :
            3 * p.p 3 * p.p 2 - p.p 1 * p.p 2 - p.p 0 * p.p 3 - p.p 1 * p.p 0 = C (4 * i₀) := by
          calc
            _ = 3 * p.p 2 * p.p 3 - p.p 0 * p.p 3 - p.p 1 * p.p 2 - p.p 0 * p.p 1 := by ring
            _ = _ := p.inertia
        exact adjacent_leading_square_two_distinct_roots (p.p 1) (p.p 0) (p.p 3) (p.p 2)
          B (p.p 5) l₁ l₀ y₁ y₀ i₀ hl₁ hl hy p.leading_equal hI₀ hSwap hRootsY
    · exact adjacent_leading_square_two_distinct_roots (p.p 0) (p.p 1) (p.p 2) (p.p 3)
        B (p.p 4) h₁ h₀ x₁ x₀ i₀ hh₁ hh hx rfl hI₀ p.inertia hRootsX
  have hDegree (i : Fin 6) : (p.p i).natDegree ≤ 1 := by
    obtain ⟨c, v, h⟩ := p.affine i
    rw [h]
    apply natDegree_add_le_of_degree_le
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le c 1
    · rw [natDegree_C]
      omega
  have hDegB : B.natDegree ≤ 2 := natDegree_mul_le_of_le (hDegree 0) (hDegree 4)
  obtain ⟨v, w, hvw, hv, hw⟩ := hRoots
  obtain ⟨c, hc, hFactor⟩ := polynomial_factor_two_distinct_roots_of_natDegree_le_two B hB₀ hDegB v w hvw hv hw
  exact ⟨c, v, w, hc, hvw, hFactor⟩

end SaariVerification
