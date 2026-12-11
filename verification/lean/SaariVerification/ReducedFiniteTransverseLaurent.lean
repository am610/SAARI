import SaariVerification.FiniteBoundaryInertial
import SaariVerification.LocalPolynomialResidueField
import SaariVerification.ReducedFrameBoundary
import SaariVerification.TransverseLocalPolynomialChart

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open Polynomial
open scoped LaurentSeries PowerSeries BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 220000 in
set_option maxRecDepth 3200 in
set_option maxHeartbeats 6500000 in
/-- A regular finite frame with transverse physical time has a formal
Laurent expansion in exact inertial coordinates. The signed lengths,
Newtonian equations and conserved quantities all use the same time factor. -/
theorem reducedField_finite_transverse_inertial_laurent (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (η : ℂ) (hη : η ^ 2 = -1)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    {z : A} (hz : Irreducible z) (n : ℕ) (u : Aˣ) (r : Fin 4 → Fin 4 → A) :
    let F := q.ReducedPhaseFunctionField i j
    let f := IsScalarTower.toAlgHom ℂ A F
    let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    (∀ a b, f (r a b) = s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b)))) →
    (∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range) →
    (∀ a, f z ^ n * D (f a) ∈ f.toRingHom.range) →
    f z ^ n * D (f z) = f (u : A) →
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let K := IsLocalRing.ResidueField B
    let t : K⸨X⸩ := HahnSeries.single 1 1
    ∃ (c : K⟦X⟧ˣ) (x y : Fin 4 → K⟦X⟧) (R : Fin 4 → Fin 4 → K⟦X⟧),
      let T := scaledLaurentEuler (t ^ (-((n : ℤ) + 1)) * (↑(c : K⟦X⟧) : K⸨X⸩))
        (0 : Derivation ℂ K K)
      (∀ a b, PowerSeries.constantCoeff K (R a b) =
        localPolynomialResidueAlgHom (k := ℂ) (IsLocalRing.residue A (r a b))) ∧
      (∀ a b, R a b = R b a) ∧ (∀ a b, a ≠ b → R a b ≠ 0) ∧
      (∀ a b, (x a - x b) * (y a - y b) = R a b ^ 2) ∧
      (∀ a, T (T (x a : K⸨X⸩)) = ∑ b, ((x b : K⸨X⸩) - x a) * (↑(R a b) : K⸨X⸩)⁻¹ ^ 3) ∧
      (∀ a, T (T (y a : K⸨X⸩)) = ∑ b, ((y b : K⸨X⸩) - y a) * (↑(R a b) : K⸨X⸩)⁻¹ ^ 3) ∧
      (∑ a, x a) = 0 ∧ (∑ a, y a) = 0 ∧
      (∑ a, (x a : K⸨X⸩) * y a) = algebraMap ℂ K⸨X⸩ (q.moment t₀) ∧
      (∑ a, ((x a : K⸨X⸩) * T (y a) - T (x a) * y a)) =
        algebraMap ℂ K⸨X⸩ (-2 * η * (q.angular t₀ : ℂ)) ∧
      (∑ a, T (x a : K⸨X⸩) * T (y a)) = algebraMap ℂ K⸨X⸩ (q.potential t₀) ∧
      (∑ a : Fin 6, (↑(R (fourPairs a).1 (fourPairs a).2) : K⸨X⸩)⁻¹) =
        algebraMap ℂ K⸨X⸩ (q.potential t₀) := by
  intro F f s v D hLength hPosition hRegular hTrans B K t
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  obtain ⟨g, δ, E, x, y, hg, hC, hScale, hE, hForceX, hForceY, hGeom,
      hCenters, hInertia, hAngular, hKinetic, -, hPoly⟩ :=
    q.reducedField_exists_regular_inertial_circular_with_polynomial_embedding hij ho hc ht₀ hI
      η hη f hf z hzF n hPosition hRegular
  let H := RatFunc F
  letI : IsScalarTower ℂ F H := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : F →ₐ[ℂ] H := IsScalarTower.toAlgHom ℂ F H
  let jA : A →+* B := (algebraMap A[X] B).comp C
  have hfFrac : letI : Algebra A F := f.toRingHom.toAlgebra; IsFractionRing A F := by
    have he := Algebra.algebra_ext f.toRingHom.toAlgebra (inferInstanceAs (Algebra A F)) (fun _ => rfl)
    simpa only [he] using (inferInstanceAs (IsFractionRing A F))
  have hScale' (a : B) : g (δ a) = (b (f z)) ^ (n : ℤ) * E (g a) := by
    simpa only [zpow_natCast] using hScale a
  have hBaseTime (a : F) : E (b a) = b (D a) := hE a
  have hTrans' : (b (f z)) ^ (n : ℤ) * E (b (f z)) = b (f (u : A)) := by
    rw [zpow_natCast, hBaseTime (f z), ← map_pow, ← map_mul b]
    exact congrArg b hTrans
  obtain ⟨P, h, _, hConst, hLocal, hTime⟩ := exists_transverse_local_polynomial_chart
    f hfFrac hz (n : ℤ) u g hg hPoly δ E hScale' hTrans'
  let c := (u.map jA.toMonoidHom).map P.toMonoidHom
  let T := scaledLaurentEuler (t ^ (-((n : ℤ) + 1)) * (↑(c : K⟦X⟧) : K⸨X⸩))
    (0 : Derivation ℂ K K)
  have hTime' (a : H) : h (E a) = T (h a) := hTime a
  have hAt (a : B) : h (g a) = (P a : K⸨X⸩) := hLocal a
  have hConst' (a : B) : PowerSeries.constantCoeff K (P a) = IsLocalRing.residue B a := hConst a
  have hGround (a : ℂ) : h (algebraMap ℂ H a) = algebraMap ℂ K⸨X⸩ a := h.commutes a
  let R (a b' : Fin 4) := P (jA (r a b'))
  have hR (a b' : Fin 4) : (R a b' : K⸨X⸩) = h (b (f (r a b'))) := by
    change (P (jA (r a b')) : K⸨X⸩) = _
    rw [← hAt (jA (r a b'))]
    exact congrArg h (hC (r a b'))
  have hW {a b' : Fin 4} (hab : a ≠ b') :
      h (b (v (.inr (a, b')))) = (R a b' : K⸨X⸩)⁻¹ := by
    rw [hR, hLength, q.signedDistance_eq_inverse_reducedReciprocal hij hab, map_inv₀, map_inv₀, inv_inv]
  have hSquare (a b' : Fin 4) : (g (x a) - g (x b')) * (g (y a) - g (y b')) =
      b (f (r a b')) ^ 2 := by
    rw [hGeom, hLength, ← map_pow]
    simpa only [map_add, map_pow, map_sub] using
      congrArg b (q.reducedField_signedDistance_sq hij a b')
  have hForces (w : Fin 4 → B)
      (hF : ∀ a, E (E (g (w a))) = ∑ b', (g (w b') - g (w a)) * b (v (.inr (a, b'))) ^ 3)
      (a : Fin 4) : T (T (P (w a) : K⸨X⸩)) =
        ∑ b', ((P (w b') : K⸨X⸩) - P (w a)) * (R a b' : K⸨X⸩)⁻¹ ^ 3 := by
    calc
      _ = h (E (E (g (w a)))) := by rw [hTime', hTime', hAt (w a)]
      _ = ∑ b', h ((g (w b') - g (w a)) * b (v (.inr (a, b'))) ^ 3) := by rw [hF a, map_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b' _
        rw [map_mul h, map_sub h, map_pow h, hAt (w b'), hAt (w a)]
        by_cases hab : a = b'
        · subst b'
          simp only [sub_self, zero_mul]
        · rw [hW hab]
  obtain ⟨hCenterX, hCenterY⟩ := hCenters hcenter
  refine ⟨c, P ∘ x, P ∘ y, R, ?_, ?_, ?_, ?_, hForces x hForceX, hForces y hForceY,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b'
    change PowerSeries.constantCoeff K (P (jA (r a b'))) = _
    rw [hConst' (jA (r a b'))]
    rfl
  · intro a b'
    have hSym : r a b' = r b' a := hf (by rw [hLength a b', hLength b' a, q.signedCoordinate_comm a b'])
    exact congrArg (fun p => P (jA p)) hSym
  · intro a b' hab he
    obtain ⟨e, hEdge⟩ := (fourPairs_exhaustive a b').resolve_left hab
    have hS : q.signedLength e = algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b')) := by
      unfold signedLength signedEdge
      rcases hEdge with h | h
      · rw [h]
      · rw [h, q.signedCoordinate_comm b' a]
    have hG := hR a b'
    rw [he, PowerSeries.coe_zero, hLength a b', ← hS] at hG
    exact ((h.comp (b.comp s)).injective.ne (q.signedLength_ne_zero ht₀ e))
      (hG.symm.trans (map_zero (h.comp (b.comp s))).symm)
  · intro a b'
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change (↑((P (x a) - P (x b')) * (P (y a) - P (y b'))) : K⸨X⸩) = _
    rw [PowerSeries.coe_mul, PowerSeries.coe_sub, PowerSeries.coe_sub, PowerSeries.coe_pow,
      ← hAt (x a), ← hAt (x b'), ← hAt (y a), ← hAt (y b'), hR a b']
    simpa only [map_mul, map_sub, map_pow] using congrArg h (hSquare a b')
  · simpa only [Function.comp_apply, map_sum, map_zero] using congrArg P hCenterX
  · simpa only [Function.comp_apply, map_sum, map_zero] using congrArg P hCenterY
  · calc
      _ = ∑ a, h (g (x a) * g (y a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul h, hAt (x a), hAt (y a)]
        rfl
      _ = _ := by rw [← map_sum, hInertia, hGround]
  · calc
      _ = ∑ a, h (g (x a) * E (g (y a)) - E (g (x a)) * g (y a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [map_sub h, map_mul h, map_mul h, hTime' (g (y a)), hTime' (g (x a)), hAt (x a), hAt (y a)]
        rfl
      _ = _ := by rw [← map_sum, hAngular, hGround]
  · calc
      _ = ∑ a, h (E (g (x a)) * E (g (y a))) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul h, hTime' (g (x a)), hTime' (g (y a)), hAt (x a), hAt (y a)]
        rfl
      _ = _ := by rw [← map_sum, hKinetic, hGround]
  · have hU (t' : ℝ) (ht' : t' ∈ times) : q.potential t' = q.potential t₀ :=
      (q.potential_of_constant_inertia ho hc ht₀ ht' hI).1
    let fSigned := h.comp (b.comp s)
    calc
      _ = ∑ e, fSigned ((q.signedLength e)⁻¹) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [hR (fourPairs e).1 (fourPairs e).2, hLength, map_inv₀ fSigned]
        rfl
      _ = _ := by rw [← map_sum, q.signedLength_inverse_sum ht₀ hU, AlgHom.commutes]

end

end SaariVerification.NewtonianTrajectory
