import SaariVerification.CentralArcOscillator
import SaariVerification.RectangleAtFixedInertia
import SaariVerification.RectangleNoncentral
import SaariVerification.SignedDistanceLevelAnchor
import SaariVerification.SignedLevelNoncollinear
import SaariVerification.SquarePotentialMinimum

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

private theorem relabel_signedDistanceIdeal {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (e : Equiv.Perm (Fin 4)) : (q.relabel e).signedDistanceIdeal =
      q.signedDistanceIdeal.comap (signedLevelRename e).toRingEquiv.toRingHom := by
  ext p
  change p ∈ (q.relabel e).signedDistanceIdeal ↔ signedLevelRename e p ∈ q.signedDistanceIdeal
  simp only [signedDistanceIdeal, Ideal.mem_iInf, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine forall_congr' (fun t => ?_)
  have h : (q.relabel e).signedDistanceEvaluation t p = q.signedDistanceEvaluation t (signedLevelRename e p) :=
    shapeSignedLengths_eval_relabel (q.x t) (q.y t) e p
  rw [h]

theorem signedDistanceIdeal_mem_level_minimalPrimes_of_noncollinear {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {i j k : Fin 4} (hTriangle : (q.x t₀ i - q.x t₀ k) * (q.y t₀ j - q.y t₀ k) -
      (q.y t₀ i - q.y t₀ k) * (q.x t₀ j - q.x t₀ k) ≠ 0)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing) :
    q.signedDistanceIdeal ∈ (signedLengthLevelIdeal (q.moment t₀) (q.potential t₀)).minimalPrimes := by
  have hij : i ≠ j := by intro h; apply hTriangle; subst j; ring
  have hik : i ≠ k := by intro h; apply hTriangle; subst k; ring
  have hjk : j ≠ k := by intro h; apply hTriangle; subst k; ring
  obtain ⟨e, he₀, he₁, he₃⟩ := permutation_reference_triangle i j k hij hik hjk
  have hChart : (q.relabel e).physicalGramMinor t₀ ≠ 0 := by
    apply (q.relabel e).physicalGramMinor_ne_zero
    simpa only [relabel, Function.comp_apply, he₀, he₁, he₃] using hTriangle
  have hIr (t : ℝ) (ht : t ∈ times) : (q.relabel e).moment t = (q.relabel e).moment t₀ := by
    simpa only [relabel_moment] using hI t ht
  have hUr : (q.relabel e).potential t₀ = q.potential t₀ := newtonPotential_relabel _ _ _
  have hDimr : 3 ≤ ringKrullDim (q.relabel e).DistanceCoordinateRing := by
    rwa [relabel_distanceRing_krullDim]
  let f := (signedLevelRename e).toRingEquiv.toRingHom
  let J := signedLengthLevelIdeal (q.moment t₀) (q.potential t₀)
  have hP : q.signedDistanceIdeal.comap f ∈ J.minimalPrimes := by
    simpa only [relabel_signedDistanceIdeal, relabel_moment, hUr] using
      (q.relabel e).signedDistanceIdeal_mem_level_minimalPrimes ho hc (q.relabel_centered e hcenter) ht₀ hIr hChart hDimr
  have hJ : J.comap f = J := signedLengthLevelIdeal_rename_comap _ _ e
  have hSurj : Function.Surjective f := (signedLevelRename e).surjective
  rw [← hJ, Ideal.comap_minimalPrimes_eq_of_surjective hSurj] at hP
  obtain ⟨P, hP, hEq⟩ := hP
  have hSame := Ideal.comap_injective_of_surjective f hSurj hEq
  exact hSame ▸ hP

/-- The collision-free, noncentral, noncollinear Cartesian shapes on
the level at fixed inertia and potential. -/
def regularNoncollinearShapeLevel (I U : ℝ) : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {p | (∑ i, p.1 i) = 0 ∧ (∑ i, p.2 i) = 0 ∧ inertia p.1 p.2 = I ∧ newtonPotential p.1 p.2 = U ∧
    (∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)) ∧
    (∃ i j k : Fin 4, (p.1 i - p.1 k) * (p.2 j - p.2 k) - (p.2 i - p.2 k) * (p.1 j - p.1 k) ≠ 0) ∧
    ¬((∀ i, newtonAcceleration p.1 p.2 p.1 i = -(U / I) * p.1 i) ∧
      (∀ i, newtonAcceleration p.1 p.2 p.2 i = -(U / I) * p.2 i))}

theorem existsUnique_level_minimalPrime_of_regular_shape {I U : ℝ} (hI : 0 < I)
    {p : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hp : p ∈ regularNoncollinearShapeLevel I U) :
    ∃! P : (signedLengthLevelIdeal I U).minimalPrimes,
      shapeSignedLengths p ∈ signedDistanceZeroSet P.val := by
  rcases p with ⟨x, y⟩
  obtain ⟨hx, hy, hMoment, hU, hDistinct, ⟨i, j, k, hTri⟩, hForce⟩ := hp
  dsimp only [Prod.fst, Prod.snd] at *
  have hLevel := shapeSignedLengths_mem_signedLengthLevel x y hx hy hDistinct
  rw [hMoment, hU] at hLevel
  obtain ⟨P, hP, hPoint⟩ := signedDistanceZeroSet_covered_by_minimalPrimes _ _ hLevel
  refine ⟨⟨P, hP⟩, hPoint, ?_⟩
  intro Q hQ₀
  apply Subtype.ext
  have hUnique := signedLevel_minimalPrimes_unique_of_noncollinear_shape I x y hI hx hy hMoment hDistinct
    (by rw [hU]; exact hForce) hTri
  dsimp only at hUnique
  rw [hU] at hUnique
  exact hUnique Q.val P Q.property hP hQ₀ hPoint

private theorem rectangle_mem_regularNoncollinearShapeLevel {I U a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hI : inertia (rectangleX a) (rectangleY b) = I)
    (hU : newtonPotential (rectangleX a) (rectangleY b) = U) :
    (rectangleX a, rectangleY b) ∈ regularNoncollinearShapeLevel I U := by
  refine ⟨?_, ?_, hI, hU, rectangle_cartesian_distinct ha hb, ⟨0, 1, 3, ?_⟩, ?_⟩
  · simp [Fin.sum_univ_four, rectangleX]
  · simp [Fin.sum_univ_four, rectangleY]
  · have he : (rectangleX a 0 - rectangleX a 3) * (rectangleY b 1 - rectangleY b 3) -
        (rectangleY b 0 - rectangleY b 3) * (rectangleX a 1 - rectangleX a 3) = 4 * a * b := by
      simp [rectangleX, rectangleY]
      ring
    change _ ≠ 0
    rw [he]
    positivity
  · intro h
    apply hab
    exact rectangle_eq_of_radial_corner_force (μ := -(U / I)) ha hb (h.1 0) (h.2 0)

/-- The regular real level's component transitivity transfers a full-
dimensional orbit's inertia tests to a nonsquare rectangle. -/
theorem rectangle_tests_of_regularLevel_profile_transitive {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hMoment : ∀ t ∈ times, q.moment t = q.moment t₀) (hNonrigid : ¬ q.IsRigidRotation)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing)
    (hComponents : let L := regularNoncollinearShapeLevel (q.moment t₀) (q.potential t₀)
      ∀ p ∈ L, ∀ r ∈ L, ∃ e : Equiv.Perm (Fin 4),
        ∃ S ⊆ L, IsPreconnected S ∧ shapeSignedLengths (p.1 ∘ e, p.2 ∘ e) ∈ shapeSignedLengths '' S ∧ r ∈ S) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 := by
  let I := q.moment t₀
  let U := q.potential t₀
  let L := regularNoncollinearShapeLevel I U
  have hI : 0 < I := q.moment_positive ht₀
  obtain ⟨t, ht, hTriangle, hForce⟩ := q.exists_noncentral_noncollinear_of_dimension_three ho hc hcenter
    ht₀ hMoment hNonrigid hDim
  have hPotential : q.potential t = U := (q.potential_of_constant_inertia ho hc ht₀ ht hMoment).1
  have hShape : (q.x t, q.y t) ∈ L :=
    ⟨(hcenter t ht).1, (hcenter t ht).2, hMoment t ht, hPotential, q.distinct t ht, hTriangle, hForce⟩
  have hPotential' : newtonPotential (q.x t) (q.y t) = U := hPotential
  have hAboveSquare : rectanglePotential 1 < Real.sqrt I * U := by
    have h := squarePotential_lt_normalizedPotential_of_noncentral I (q.x t) (q.y t) hI
      (hcenter t ht).1 (hcenter t ht).2 (hMoment t ht) (q.distinct t ht) (by rw [hPotential']; exact hForce)
    rwa [hPotential'] at h
  obtain ⟨a, b, ha, hb, hab, hRectI, hRectU⟩ := exists_rectangle_at_fixed_inertia_potential hI hAboveSquare
  have hRect : (rectangleX a, rectangleY b) ∈ L :=
    rectangle_mem_regularNoncollinearShapeLevel ha hb hab hRectI hRectU
  obtain ⟨e, S, hSL, hS, hAnchor, hRectangle⟩ := hComponents _ hShape _ hRect
  let q' := q.relabel e
  have hP' : q'.potential t = U := (newtonPotential_relabel (q.x t) (q.y t) e).trans hPotential
  have hI' : q'.moment t = I := (q.relabel_moment e t).trans (hMoment t ht)
  have hMom' (s : ℝ) (hs : s ∈ times) : q'.moment s = q'.moment t := by
    rw [hI']
    exact (q.relabel_moment e s).trans (hMoment s hs)
  have hDim' : 3 ≤ ringKrullDim q'.DistanceCoordinateRing :=
    (q.relabel_distanceRing_krullDim e).symm ▸ hDim
  obtain ⟨i, j, k, hTri⟩ := hTriangle
  have hTri' :
      (q'.x t (e.symm i) - q'.x t (e.symm k)) * (q'.y t (e.symm j) - q'.y t (e.symm k)) -
        (q'.y t (e.symm i) - q'.y t (e.symm k)) * (q'.x t (e.symm j) - q'.x t (e.symm k)) ≠ 0 := by
    simpa only [q', relabel, Function.comp_apply, Equiv.apply_symm_apply] using hTri
  let J := signedLengthLevelIdeal I U
  have hP : q'.signedDistanceIdeal ∈ J.minimalPrimes := by
    simpa only [hI', hP'] using q'.signedDistanceIdeal_mem_level_minimalPrimes_of_noncollinear
      ho hc (q.relabel_centered e hcenter) ht hMom' hTri' hDim'
  letI : Finite J.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).to_subtype
  exact q'.rectangle_tests_of_shape_component_from_profile ho hc (q.relabel_centered e hcenter) ht hMom'
    S hS Subtype.val ⟨q'.signedDistanceIdeal, hP⟩ rfl
    (fun p hp => existsUnique_level_minimalPrime_of_regular_shape hI (hSL hp)) hAnchor a b ha hb hab
    hRectangle (hRectI.trans hI'.symm)

/-- Cartesian transitivity implies the signed-profile transitivity
used in transferring the rectangle tests. -/
theorem rectangle_tests_of_regularLevel_transitive {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hMoment : ∀ t ∈ times, q.moment t = q.moment t₀) (hNonrigid : ¬ q.IsRigidRotation)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing)
    (hComponents : let L := regularNoncollinearShapeLevel (q.moment t₀) (q.potential t₀)
      ∀ p ∈ L, ∀ r ∈ L, ∃ e : Equiv.Perm (Fin 4),
        ∃ S ⊆ L, IsPreconnected S ∧ (p.1 ∘ e, p.2 ∘ e) ∈ S ∧ r ∈ S) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 :=
  q.rectangle_tests_of_regularLevel_profile_transitive ho hc hcenter ht₀ hMoment hNonrigid hDim (by
    intro L p hp r hr
    obtain ⟨e, S, hSL, hS, hAnchor, hRect⟩ := hComponents p hp r hr
    exact ⟨e, S, hSL, hS, ⟨_, hAnchor, rfl⟩, hRect⟩)

end SaariVerification.NewtonianTrajectory
