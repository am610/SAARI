import SaariVerification.GramChartReconstruction
import SaariVerification.SignedDistanceLevelIdeal
import SaariVerification.SignedSumUniqueRecovery

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

/-- The symmetric ordered-edge profile associated with six signed lengths. -/
def profileOfSignedLengths {K : Type*} [Zero K] (r : Fin 6 → K) (e : Fin 4 × Fin 4) : K :=
  (![![0, r 0, r 1, r 2], ![r 0, 0, r 3, r 4], ![r 1, r 3, 0, r 5], ![r 2, r 4, r 5, 0]] : Fin 4 → Fin 4 → K)
    e.1 e.2

theorem profileOfSignedLengths_symm {K : Type*} [Zero K] (r : Fin 6 → K) (i j : Fin 4) :
    profileOfSignedLengths r (i, j) = profileOfSignedLengths r (j, i) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem profileOfSignedLengths_diag {K : Type*} [Zero K] (r : Fin 6 → K) (i : Fin 4) :
    profileOfSignedLengths r (i, i) = 0 := by
  fin_cases i <;> rfl

theorem profileOfSignedLengths_edge {K : Type*} [Zero K] (r : Fin 6 → K) (i : Fin 6) :
    profileOfSignedLengths r (fourPairs i) = r i := by
  fin_cases i <;> rfl

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem signedLengthLevel_le_profileKernel (I U : ℝ) (r : Fin 6 → K) (hr : ∀ i, r i ≠ 0)
    (hGram : doubledGram (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (r 3 ^ 2) (r 4 ^ 2) (r 5 ^ 2) = 0)
    (hInertia : (∑ i, r i ^ 2) = algebraMap ℂ K ((4 * I : ℝ) : ℂ))
    (hPotential : (∑ i, (r i)⁻¹) = algebraMap ℂ K (U : ℂ)) :
    signedLengthLevelIdeal I U ≤ RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths r)).toRingHom := by
  let f : DistancePolynomial (Fin 4) →ₐ[ℂ] K := MvPolynomial.aeval (profileOfSignedLengths r)
  have hEdge (i : Fin 6) : f (signedLengthEdge i) = r i := by
    simp only [f, signedLengthEdge, MvPolynomial.aeval_X, profileOfSignedLengths_edge]
  apply Ideal.span_le.mpr
  intro p hp
  apply RingHom.mem_ker.mpr
  change f p = 0
  rcases hp with (⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | hp
  · simp only [f, MvPolynomial.aeval_X, profileOfSignedLengths_diag]
  · simp only [f, map_sub, MvPolynomial.aeval_X, Prod.swap_prod_mk, profileOfSignedLengths_symm r i j, sub_self]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · simpa only [signedLengthGram, doubledGram, map_mul, map_add, map_sub, map_pow, map_ofNat, hEdge] using hGram
    · simp only [signedLengthInertia, map_sub, map_sum, map_pow, hEdge, f, MvPolynomial.aeval_C]
      exact sub_eq_zero.mpr hInertia
    · simp only [signedLengthPotential, map_sub, map_mul, map_prod, map_sum, hEdge, f, MvPolynomial.aeval_C]
      rw [← hPotential, reciprocal_sum_mul_prod r hr, sub_self]

/-- A reciprocal profile in the fixed-inertia chart with the prescribed
sum gives a point of the signed-length level. -/
theorem gramChart_reciprocalProfile_le_level (I U : ℝ) (α β B C : K) (w : Fin 6 → K)
    (hH : inertiaDiagonalCoefficient α ≠ 0)
    (hRoots : ∀ i, w i ^ 2 * gramChartNumerators (algebraMap ℂ K ((4 * I : ℝ) : ℂ)) α β B C i =
      inertiaDiagonalCoefficient α)
    (hSum : (∑ i, w i) = algebraMap ℂ K (U : ℂ)) :
    signedLengthLevelIdeal I U ≤ RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths (fun i => (w i)⁻¹))).toRingHom := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let S := algebraMap ℂ K ((4 * I : ℝ) : ℂ)
  let H := inertiaDiagonalCoefficient α
  let d := fun i => gramChartNumerators S α β B C i / H
  have hw (i : Fin 6) : w i ≠ 0 := by
    intro hz
    have h := hRoots i
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at h
    exact hH h.symm
  have hd (i : Fin 6) : (w i)⁻¹ ^ 2 = d i := by
    change (w i)⁻¹ ^ 2 = gramChartNumerators S α β B C i / H
    apply (eq_div_iff hH).mpr
    rw [← hRoots i, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hw i), one_pow, one_mul]
  obtain ⟨hI, hGram⟩ := gramChart_distance_equations S α β B C hH
  apply signedLengthLevel_le_profileKernel I U _ (fun i => inv_ne_zero (hw i))
  · simpa only [hd] using hGram
  · simpa only [hd] using hI
  · simpa only [inv_inv] using hSum

end SaariVerification.NewtonianTrajectory
