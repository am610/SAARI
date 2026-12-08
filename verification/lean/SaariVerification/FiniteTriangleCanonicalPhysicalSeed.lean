import SaariVerification.FiniteNontrueTrianglePhysicalSeed
import SaariVerification.FiniteTriangleProportionalGolden
import SaariVerification.FiniteLaurentNewtonianRelabel

namespace SaariVerification

open PowerSeries
open scoped PowerSeries LaurentSeries

/-- The normalized triangle profiles with the proportional case in its
canonical golden edge order. -/
def IsCanonicalNoncubicTriangle {K : Type*} [Field K] (x y ζ : Fin 3 → K) : Prop :=
  (∃ φ : K, φ ^ 2 - φ - 1 = 0 ∧ ζ = ![1, 1 - φ, φ - 2] ∧
    x = triangleColumnFromDifferences 1 φ ∧ y = triangleColumnFromDifferences 1 φ) ∨
  (∃ r : K, ζ = triangleNormalizedReciprocals r ∧
    ((1 + r + r ^ 2) ^ 3 - 4 * (r * (1 + r)) ^ 2) ^ 2 - 7 * (r * (1 + r)) ^ 4 = 0 ∧
    x = (triangleIndependentColumns r).1 ∧ y = (triangleIndependentColumns r).2)

theorem IsCanonicalNoncubicTriangle.isNormalized {K : Type*} [Field K] [CharZero K]
    {x y ζ : Fin 3 → K} (h : IsCanonicalNoncubicTriangle x y ζ) : IsNormalizedNoncubicTriangle x y ζ := by
  rcases h with ⟨φ, hφ, hζ, hx, hy⟩ | ⟨r, hζ, hr, hx, hy⟩
  · let r := 1 - φ
    have hR : r ^ 2 - r - 1 = 0 := by
      change (1 - φ) ^ 2 - (1 - φ) - 1 = 0
      linear_combination hφ
    have hP : (1 + r + r ^ 2) ^ 3 - 8 * (r * (1 + r)) ^ 2 = 0 := by
      rw [triangle_proportional_profile_factorization, hR, zero_mul, zero_mul]
    have hz : (![1, 1 - φ, φ - 2] : Fin 3 → K) = triangleNormalizedReciprocals r := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · change φ - 2 = -1 - (1 - φ)
        ring
    have hCol := triangle_golden_column φ hφ
    exact ⟨r, hζ.trans hz, Or.inl ⟨by linear_combination -hP, hx.trans hCol.symm, hy.trans hCol.symm⟩⟩
  · exact ⟨r, hζ, Or.inr ⟨hr, hx, hy⟩⟩

private theorem canonicalNoncubic_of_golden_reciprocals {K : Type*} [Field K] [CharZero K]
    (x y ζ : Fin 3 → K) (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (hζ : ζ = ![1, 1 - φ, φ - 2]) (hProfile : IsNormalizedNoncubicTriangle x y ζ) :
    IsCanonicalNoncubicTriangle x y ζ := by
  obtain ⟨r, hr, hAlt⟩ := hProfile
  have hR : r = 1 - φ := congrFun (hr.symm.trans hζ) 1
  rw [hR] at hAlt
  rcases hAlt with hProp | hInd
  · exact Or.inl ⟨φ, hφ, hζ, hProp.2.1.trans (triangle_golden_column φ hφ),
      hProp.2.2.trans (triangle_golden_column φ hφ)⟩
  · exact (triangle_golden_independent_profile_ne_zero φ hφ hInd.1).elim

namespace NewtonianTrajectory

noncomputable section

set_option maxRecDepth 4900 in
set_option maxHeartbeats 13000000 in
/-- At an isolated finite nontrue triangle, choose the vertex labels
before normalizing the seed. The proportional case then has the golden
reciprocal vector and retains the physical jet equations. -/
theorem exists_canonical_noncubic_physical_seed
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (Jc : ℂ) (hJc : Jc ^ 2 = (-2 * Complex.I * (q.angular t₀ : ℂ)) ^ 2)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (N : ℕ) (d : K) (hd : d ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C d) (0 : Derivation ℂ K K)
    ∀ S : FiniteLaurentNewtonianSystem ℂ K D (q.moment t₀ : ℂ) Jc (q.potential t₀ : ℂ),
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ (x y ζ : Fin 3 → K) (s h ℓ : K), IsCanonicalNoncubicTriangle x y ζ ∧
        let c := (x 2 - x 0) / (x 2 - x 1)
        let u := (2 * c * s - c * s ^ 2 - 1) / (1 - c * s ^ 2)
        let v := (1 + c * s ^ 2 - 2 * s) / (1 - c * s ^ 2)
        let b := (u ^ 2 - 1) / (x 2 - x 0)
        let a := x 2 + b⁻¹
        h ≠ 0 ∧ 1 - c * s ^ 2 ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ b ≠ 0 ∧ a ≠ 0 ∧
        TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 ∧
        ∀ j : ℕ, 0 < j → TriangleJetCoefficients.potentialCoeff
          (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ s h ℓ) (j + 1)) j = 0 := by
  intro t ρ D S hLarge hZero hOuter
  have hSeed := q.exists_noncubic_physical_elimination_input_with_leading_reciprocals ho hc hCenter ht₀ hI hn
    Jc hJc N d hd
  obtain ⟨x, y, ζ, s, h, ℓ, ⟨r, hζ, hAlt⟩, ⟨b, hB⟩, hJets⟩ := hSeed S hLarge hZero hOuter
  rcases hAlt with hProp | hInd
  · have hr : r ≠ 0 := by
      intro hr
      rw [hr] at hProp
      norm_num at hProp
    have hEq : (1 + r + r ^ 2) ^ 3 - 8 * (r * (1 + r)) ^ 2 = 0 := by linear_combination -hProp.1
    obtain ⟨φ, β, π, hφ, _, hOrder, hGolden⟩ := triangle_proportional_profile_golden_labels r hr hEq
    obtain ⟨p, h0, hPerm⟩ := triangle_golden_vertex_relabel S.length S.length_symm π hOrder
    let T := S.reindex p
    have hnz (i : Fin 3) : p i.succ ≠ 0 := fun he => Fin.succ_ne_zero i (p.injective (he.trans h0.symm))
    let permInner (i : Fin 3) := (p i.succ).pred (hnz i)
    have hPermInner (i : Fin 3) : (permInner i).succ = p i.succ := Fin.succ_pred _ _
    have hInjective : Function.Injective permInner := by
      intro i j he
      exact Fin.succ_injective _ (p.injective ((hPermInner i).symm.trans ((congrArg Fin.succ he).trans (hPermInner j))))
    have hTLarge (i j : Fin 3) (hij : i ≠ j) : IsUnit (T.x i.succ - T.x j.succ) := by
      change IsUnit (S.x (p i.succ) - S.x (p j.succ))
      rw [← hPermInner i, ← hPermInner j]
      exact hLarge _ _ (hInjective.ne hij)
    have hTZero (i j : Fin 3) (hij : i ≠ j) : ρ (T.length i.succ j.succ) = 0 := by
      change ρ (S.length (p i.succ) (p j.succ)) = 0
      rw [← hPermInner i, ← hPermInner j]
      exact hZero _ _ (hInjective.ne hij)
    have hTOuter (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
      change IsUnit (S.length (p 0) (p i.succ))
      rw [h0, ← hPermInner i]
      exact hOuter _
    obtain ⟨X, Y, Z, s', h', ℓ', hProfile, ⟨b', hB'⟩, hJets'⟩ := hSeed T hTLarge hTZero hTOuter
    let g : Fin 3 → K := ![1, 1 - φ, φ - 2]
    have hLead (i : Fin 3) : finiteTriangleLeadingReciprocals N T.length i =
        finiteTriangleLeadingReciprocals N S.length (π i) :=
      congrArg (fun w => (coeff K (N / 2) w)⁻¹) (hPerm i)
    have hMatch (i : Fin 3) : (b' : K) * Z i = ((b : K) * β) * g i := by
      rw [← hB' i, hLead i, hB (π i), hζ, hGolden i, mul_assoc]
    have hFirst : Z 0 = 1 := by
      obtain ⟨_, he, _⟩ := hProfile
      exact congrFun he 0
    have hScale : (b' : K) = (b : K) * β := by
      simpa only [hFirst, show g 0 = 1 from rfl, mul_one] using hMatch 0
    have hVec : Z = g := by
      funext i
      apply mul_left_cancel₀ b'.ne_zero
      simpa only [← hScale] using hMatch i
    exact ⟨X, Y, Z, s', h', ℓ', canonicalNoncubic_of_golden_reciprocals X Y Z φ hφ hVec hProfile, hJets'⟩
  · exact ⟨x, y, ζ, s, h, ℓ, Or.inr ⟨r, hζ, hInd⟩, hJets⟩

end

end NewtonianTrajectory

end SaariVerification
