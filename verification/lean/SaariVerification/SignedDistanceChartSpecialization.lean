import SaariVerification.GramChartRationalProfileTransfer

namespace SaariVerification.NewtonianTrajectory

noncomputable section

private abbrev SignedPolynomials := DistancePolynomial (Fin 4)

private def squaredEdges : Fin 6 → SignedPolynomials := fun i => signedLengthEdge i ^ 2

private def crossEntry (i j k : Fin 6) : SignedPolynomials :=
  MvPolynomial.C (1 / 2 : ℂ) * (squaredEdges i + squaredEdges j - squaredEdges k)

def signedReferenceMinor : SignedPolynomials := squaredEdges 2 * squaredEdges 4 - crossEntry 2 4 0 ^ 2

private def coordinatesNumerator : Fin 4 → SignedPolynomials :=
  let A := squaredEdges 2
  let B := squaredEdges 4
  let C := crossEntry 2 4 0
  let D := crossEntry 2 5 1
  let E := crossEntry 4 5 3
  ![B * D - C * E, A * E - C * D, B * signedReferenceMinor, C * signedReferenceMinor]

private abbrev ChartLocalization := Localization.Away signedReferenceMinor

private def localizedCoordinates (i : Fin 4) : ChartLocalization :=
  algebraMap SignedPolynomials ChartLocalization (coordinatesNumerator i) * IsLocalization.Away.invSelf signedReferenceMinor

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem map_squaredEdges (f : SignedPolynomials →ₐ[ℂ] K) (i : Fin 6) :
    f (squaredEdges i) = f (signedLengthEdge i) ^ 2 := map_pow _ _ _

private theorem map_crossEntry (f : SignedPolynomials →ₐ[ℂ] K) (i j k : Fin 6) :
    f (crossEntry i j k) = (f (signedLengthEdge i) ^ 2 + f (signedLengthEdge j) ^ 2 - f (signedLengthEdge k) ^ 2) / 2 := by
  simp only [crossEntry, map_mul, map_add, map_sub, map_squaredEdges, MvPolynomial.aeval_C]
  rw [← MvPolynomial.algebraMap_eq, f.commutes, map_div₀, map_one, map_ofNat]
  ring

theorem map_signedReferenceMinor (f : SignedPolynomials →ₐ[ℂ] K) :
    f signedReferenceMinor = squaredProfileGramMinor (fun i => f (signedLengthEdge i) ^ 2) := by
  simp only [signedReferenceMinor, squaredProfileGramMinor, map_mul, map_sub, map_pow, map_squaredEdges, map_crossEntry]

private def liftReference (f : SignedPolynomials →ₐ[ℂ] K) (hf : f signedReferenceMinor ≠ 0) : ChartLocalization →ₐ[ℂ] K :=
  { IsLocalization.Away.lift signedReferenceMinor (g := f.toRingHom) hf.isUnit with
    commutes' := fun c => by
      change IsLocalization.Away.lift signedReferenceMinor (g := f.toRingHom) hf.isUnit
        (algebraMap SignedPolynomials ChartLocalization (algebraMap ℂ SignedPolynomials c)) = _
      rw [IsLocalization.Away.lift_eq]
      exact f.commutes c }

private theorem liftReference_coordinate (f : SignedPolynomials →ₐ[ℂ] K) (hf : f signedReferenceMinor ≠ 0) (i : Fin 4) :
    liftReference f hf (localizedCoordinates i) = squaredProfileChartCoordinates (fun j => f (signedLengthEdge j) ^ 2) i := by
  let F := liftReference f hf
  have hm (p : SignedPolynomials) : F (algebraMap SignedPolynomials ChartLocalization p) = f p :=
    IsLocalization.Away.lift_eq signedReferenceMinor (g := f.toRingHom) hf.isUnit p
  have hInv : F (IsLocalization.Away.invSelf signedReferenceMinor) = (f signedReferenceMinor)⁻¹ := by
    have h := congrArg F (IsLocalization.Away.mul_invSelf (S := ChartLocalization) signedReferenceMinor)
    rw [map_mul, hm, map_one] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  have hΔ : squaredProfileGramMinor (fun i => f (signedLengthEdge i) ^ 2) ≠ 0 := map_signedReferenceMinor f ▸ hf
  change F _ = _
  rw [localizedCoordinates, map_mul, hm, hInv, ← div_eq_mul_inv]
  fin_cases i <;> simp [coordinatesNumerator, map_squaredEdges, map_crossEntry, map_signedReferenceMinor, hΔ,
    squaredProfileChartCoordinates, mul_div_cancel_right₀]

/-- The Gram coordinate functions specialize along an inclusion of
signed-length kernels wherever their reference minor is nonzero. -/
theorem chartCoordinates_kernel_le_of_signed_kernel_le {E : Type*} [Field E] [Algebra ℂ E]
    (f : DistancePolynomial (Fin 4) →ₐ[ℂ] K) (g : DistancePolynomial (Fin 4) →ₐ[ℂ] E)
    (hfg : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom)
    (hg : squaredProfileGramMinor (fun i => g (signedLengthEdge i) ^ 2) ≠ 0) :
    RingHom.ker (MvPolynomial.aeval (squaredProfileChartCoordinates (fun i => f (signedLengthEdge i) ^ 2)) :
      ChartPolynomials →ₐ[ℂ] K).toRingHom ≤
    RingHom.ker (MvPolynomial.aeval (squaredProfileChartCoordinates (fun i => g (signedLengthEdge i) ^ 2)) :
      ChartPolynomials →ₐ[ℂ] E).toRingHom := by
  have hg' : g signedReferenceMinor ≠ 0 := (map_signedReferenceMinor g).symm ▸ hg
  have hf' : f signedReferenceMinor ≠ 0 := fun h => hg' (RingHom.mem_ker.mp (hfg (RingHom.mem_ker.mpr h)))
  let F := liftReference f hf'
  let G := liftReference g hg'
  let j : ChartPolynomials →ₐ[ℂ] ChartLocalization := MvPolynomial.aeval localizedCoordinates
  have hFG : RingHom.ker F.toRingHom ≤ RingHom.ker G.toRingHom :=
    awayLift_ker_le signedReferenceMinor f.toRingHom g.toRingHom hfg hf' hg'
  have hF : F.comp j = MvPolynomial.aeval (squaredProfileChartCoordinates (fun i => f (signedLengthEdge i) ^ 2)) := by
    ext i
    simpa only [j, AlgHom.comp_apply, MvPolynomial.aeval_X] using liftReference_coordinate f hf' i
  have hG : G.comp j = MvPolynomial.aeval (squaredProfileChartCoordinates (fun i => g (signedLengthEdge i) ^ 2)) := by
    ext i
    simpa only [j, AlgHom.comp_apply, MvPolynomial.aeval_X] using liftReference_coordinate g hg' i
  rw [← hF, ← hG]
  intro p hp
  have hp' : j p ∈ RingHom.ker F.toRingHom := RingHom.mem_ker.mpr (RingHom.mem_ker.mp hp)
  exact RingHom.mem_ker.mpr (RingHom.mem_ker.mp (hFG hp'))

end

end SaariVerification.NewtonianTrajectory
