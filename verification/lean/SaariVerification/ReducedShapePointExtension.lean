import SaariVerification.IntegralPointExtension
import SaariVerification.ReducedShapeDistances
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

private def noncollisionProduct : q.SignedDistanceCoordinateRing := by
  classical
  exact ∏ e ∈ Finset.univ.filter (fun e : ι × ι => e.1 ≠ e.2), q.signedCoordinate e

private theorem signedCoordinate_dvd_noncollisionProduct (a b : ι) (hab : a ≠ b) :
    q.signedCoordinate (a, b) ∣ q.noncollisionProduct := by
  classical
  exact Finset.dvd_prod_of_mem q.signedCoordinate (by simp [hab])

private theorem map_noncollisionProduct_isUnit {R : Type*} [CommRing R]
    (f : q.SignedDistanceCoordinateRing →+* R)
    (hf : ∀ a b, a ≠ b → IsUnit (f (q.signedCoordinate (a, b)))) :
    IsUnit (f q.noncollisionProduct) := by
  classical
  rw [noncollisionProduct, map_prod, IsUnit.prod_iff]
  rintro ⟨a, b⟩ he
  exact hf a b (Finset.mem_filter.mp he).2

private def noncollisionLift {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : q.SignedDistanceCoordinateRing →ₐ[ℂ] R) (hf : IsUnit (f q.noncollisionProduct)) :
    Localization.Away q.noncollisionProduct →ₐ[ℂ] R :=
  { IsLocalization.Away.lift q.noncollisionProduct (g := f.toRingHom) hf with
    commutes' := fun c => by
      change IsLocalization.Away.lift q.noncollisionProduct (g := f.toRingHom) hf
        (algebraMap _ (Localization.Away q.noncollisionProduct) (algebraMap ℂ q.SignedDistanceCoordinateRing c)) = _
      rw [IsLocalization.Away.lift_eq]
      exact f.commutes c }

@[simp] private theorem noncollisionLift_apply {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : q.SignedDistanceCoordinateRing →ₐ[ℂ] R) (hf : IsUnit (f q.noncollisionProduct))
    (a : q.SignedDistanceCoordinateRing) : q.noncollisionLift f hf
      (algebraMap _ (Localization.Away q.noncollisionProduct) a) = f a :=
  IsLocalization.Away.lift_eq _ (g := f.toRingHom) hf a

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 5200000 in
/-- Every collision-free signed-distance specialization at fixed inertia
extends to a Cartesian point of the reduced shape ring. -/
theorem signedDistance_point_extends_to_reducedShape [Nontrivial ι]
    {i j : ι} (hij : i ≠ j) (hc : q.IsCentered) {t₀ : ℝ}
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.SignedDistanceCoordinateRing →ₐ[ℂ] ℂ)
    (hEv : ∀ a b, a ≠ b → ev (q.signedCoordinate (a, b)) ≠ 0) :
    ∃ ev' : q.reducedShapeRing i j →ₐ[ℂ] ℂ, ev'.comp (q.signedDistancesToReducedShape hij) = ev := by
  classical
  let A := q.SignedDistanceCoordinateRing
  let D := q.noncollisionProduct
  let E := Localization.Away D
  let R := q.reducedShapeRing i j
  let f := q.signedDistancesToReducedShape hij
  have hf : IsUnit (f D) := q.map_noncollisionProduct_isUnit f.toRingHom fun a b hab => by
    change IsUnit (f (q.signedCoordinate (a, b)))
    rw [q.signedDistancesToReducedShape_X hij]
    exact isUnit_iff_exists_inv.mpr ⟨q.shapeReciprocal i j (a, b), q.shapeReciprocal_inverse hij a b hab⟩
  let ψ : E →ₐ[ℂ] R := q.noncollisionLift f hf
  letI : Algebra E R := ψ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ E R := IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  have hψ (a : A) : algebraMap E R (algebraMap A E a) = f a := q.noncollisionLift_apply f hf a
  have hInj : Function.Injective (algebraMap E R) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) ψ.toRingHom).mpr
    intro a b
    refine ⟨congrArg ψ, fun h => ?_⟩
    change algebraMap E R (algebraMap A E a) = algebraMap E R (algebraMap A E b) at h
    rw [hψ, hψ] at h
    exact congrArg (algebraMap A E) (q.signedDistancesToReducedShape_injective hij h)
  have hFromBase (a : A) : IsIntegral E (f a) := by
    rw [← hψ]
    exact isIntegral_algebraMap
  have hFromScalar (c : ℂ) : IsIntegral E (algebraMap ℂ R c) := by
    rw [IsScalarTower.algebraMap_apply ℂ E R]
    exact isIntegral_algebraMap
  have hRecover (c : ℂ) (hc₀ : c ≠ 0) (z : R) (hz : IsIntegral E (algebraMap ℂ R c * z)) : IsIntegral E z := by
    have h : algebraMap ℂ R c⁻¹ * algebraMap ℂ R c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
    simpa only [← mul_assoc, h, one_mul] using (hFromScalar c⁻¹).mul hz
  have hRec (e : ι × ι) : IsIntegral E (q.shapeReciprocal i j e) := by
    rcases e with ⟨a, b⟩
    by_cases he : a = b
    · subst b
      rw [q.shapeReciprocal_diag]
      exact isIntegral_zero
    · let w := q.shapeReciprocal i j (a, b)
      have hUnit := IsLocalization.Away.isUnit_of_dvd (S := E) D (q.signedCoordinate_dvd_noncollisionProduct a b he)
      obtain ⟨rInv, hInv⟩ := hUnit.exists_right_inv
      have hL := congrArg (algebraMap E R) hInv
      rw [map_mul, map_one, hψ, q.signedDistancesToReducedShape_X hij] at hL
      have hR := q.shapeReciprocal_inverse hij a b he
      have hW : algebraMap E R rInv = w := by
        calc
          _ = (q.shapeSignedDistance i j (a, b) * w) * algebraMap E R rInv := by rw [hR, one_mul]
          _ = (q.shapeSignedDistance i j (a, b) * algebraMap E R rInv) * w := by ring
          _ = _ := by rw [hL, one_mul]
      change IsIntegral E w
      rw [← hW]
      exact isIntegral_algebraMap
  have hCard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX (k : ι) : IsIntegral E (q.shapeX i j k) := by
    apply hRecover (2 * Fintype.card ι) (mul_ne_zero (by norm_num) hCard)
    rw [q.shapeX_times_card_eq hij hc k]
    exact (hFromBase (q.distanceDotSum i j k)).mul (hRec (i, j))
  have hY (k : ι) : IsIntegral E (q.shapeY i j k) := by
    have hNorm : IsIntegral E (q.shapeX i j k ^ 2 + q.shapeY i j k ^ 2) := by
      apply hRecover (Fintype.card ι) hCard
      rw [q.shapeNorm_times_card_eq hij hc hI k]
      exact hFromBase (q.distanceNormSum t₀ k)
    apply IsIntegral.of_pow (n := 2) (by decide)
    simpa only [add_sub_cancel_left] using hNorm.sub ((hX k).pow 2)
  letI : Algebra.IsIntegral E R := ⟨by
    intro a
    change IsIntegral E (⟨a.val, a.property⟩ : R)
    apply Algebra.adjoin_induction (p := fun z hz => IsIntegral E (⟨z, hz⟩ : R)) _ _ _ _ a.property
    · intro z hz
      rcases hz with (h | h) | h
      · obtain ⟨k, rfl⟩ := h
        exact hX k
      · obtain ⟨k, rfl⟩ := h
        exact hY k
      · obtain ⟨e, rfl⟩ := h
        exact hRec e
    · intro c
      exact hFromScalar c
    · intro x y hx hy hxi hyi
      exact hxi.add hyi
    · intro x y hx hy hxi hyi
      exact hxi.mul hyi⟩
  have he : IsUnit (ev D) := q.map_noncollisionProduct_isUnit ev.toRingHom fun a b hab =>
    isUnit_iff_ne_zero.mpr (hEv a b hab)
  let F : E →ₐ[ℂ] ℂ := q.noncollisionLift ev he
  obtain ⟨ev', hLift⟩ := exists_algHom_extension_of_integral hInj F
  refine ⟨ev', ?_⟩
  ext a
  change ev' (f a) = ev a
  have h := DFunLike.congr_fun hLift (algebraMap A E a)
  change ev' (algebraMap E R (algebraMap A E a)) = F (algebraMap A E a) at h
  rw [hψ, q.noncollisionLift_apply ev he] at h
  exact h

end

end SaariVerification.NewtonianTrajectory
