import SaariVerification.ReducedAdjacentFinite
import SaariVerification.FiniteTriangleRotationExclusion
import SaariVerification.FiniteCircularOrientation
import SaariVerification.FourEdgeLabeling

namespace SaariVerification.NewtonianTrajectory

open Polynomial
open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13500000 in
/-- A finite tangent curve divisor of the reduced Newtonian orbit cannot
have the three nontrue collision edges of the cluster specified by the body order. -/
theorem reducedField_finite_signed_tangent_nontrue_triangle_false_reindexed (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A B₀ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [CommRing B₀] [IsDomain B₀] [Algebra ℂ B₀] [Algebra.FiniteType ℂ B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower ℂ B₀ (IsLocalRing.ResidueField A)]
    (hDim : Algebra.trdeg ℂ (IsLocalRing.ResidueField A) ≤ 1)
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)] (z : A) (hz : Irreducible z) (m : ℤ) (c : A)
    (order : Equiv.Perm (Fin 4)) :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ρ := IsLocalRing.residue A
    let inner : Fin 3 → Fin 6 := ![3, 5, 4]
    let outer : Fin 3 → Fin 6 := ![0, 1, 2]
    let edgeOrder := fourEdgeOrder order
    ∀ (r : Fin 6 → A) (x y : Fin 4 → A), (∀ a, f (r a) = s (q.signedLength a)) →
    (∀ a, f (x a) = v (.inl (0, a))) → (∀ a, f (y a) = v (.inl (1, a))) →
    (s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
    (∀ a, f z ^ m * D (f a) ∈ f.range) → f z ^ m * D (f z) = f (z * c) →
    (∀ a, ρ (r (edgeOrder (inner a))) = 0) → (∀ a, IsUnit (r (edgeOrder (outer a)))) →
    (∀ a d : Fin 3, a ≠ d → ρ (x (order a.succ)) ≠ ρ (x (order d.succ)) ∨ ρ (y (order a.succ)) ≠ ρ (y (order d.succ))) →
    (∃ a : Fin 3, ∃ u : Aˣ, f (u : A) = f z ^ m * D (f (r (edgeOrder (outer a))))) → False := by
  intro L f s D v ρ inner outer edgeOrder lengths x y hLength hx hy hRef hRegular hTangent hCollision hOuter hNontrue hVar
  let f₀ : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  let r := lengths ∘ edgeOrder
  have hLength₁ (e : Fin 6) : f₀ (r e) = s (q.signedLength (edgeOrder e)) := hLength (edgeOrder e)
  have hLength₂ (e : Fin 6) : f₀ (r e) = s (algebraMap _ q.SignedDistanceField
      (q.signedCoordinate (order (fourPairs e).1, order (fourPairs e).2))) := by
    exact (hLength₁ e).trans (congrArg s (q.signedLength_fourEdgeOrder order e))
  have hx₁ (a : Fin 4) : f₀ (x a) = v (.inl (0, a)) := hx a
  have hy₁ (a : Fin 4) : f₀ (y a) = v (.inl (1, a)) := hy a
  have hf₀ : Function.Injective f₀ := IsFractionRing.injective A L
  have hzF : f₀ z ≠ 0 := (map_ne_zero_iff f₀ hf₀).mpr hz.ne_zero
  obtain ⟨hNonneg, hPositions⟩ :=
    q.reducedField_finite_signed_local_inputs hij ho hc ht₀ hcenter hI hn z hz m lengths hLength hRef hRegular
  let n := m.toNat
  have hnCast : (n : ℤ) = m := Int.toNat_of_nonneg hNonneg
  have hReg (a : A) : f₀ z ^ n * D (f₀ a) ∈ f₀.toRingHom.range := by
    change f z ^ n * D (f a) ∈ f.range
    simpa only [← hnCast, zpow_natCast] using hRegular a
  let D₀ := regularDerivationRestrict f₀ hf₀ (f₀ z ^ n • D) hReg
  have hD₀ (a : A) : f₀ (D₀ a) = f₀ z ^ n * D (f₀ a) :=
    regularDerivationRestrict_apply f₀ hf₀ (f₀ z ^ n • D) hReg a
  have hDz : D₀ z = z * c := by
    apply hf₀
    rw [hD₀]
    simpa only [← hnCast, zpow_natCast] using hTangent
  obtain ⟨a, u, hu⟩ := hVar
  have hDu : D₀ (r (outer a)) = (u : A) := by
    apply hf₀
    rw [hD₀]
    simpa only [← hnCast, zpow_natCast] using hu.symm
  obtain ⟨d₀, _, hd₀⟩ := exists_nonzero_residue_derivation D₀ hz ⟨c, hDz⟩
    ⟨r (outer a), hDu.symm ▸ u.isUnit⟩
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero ℂ K
  let α := algebraMap ℂ K Complex.I
  have hα : α ^ 2 = -1 := by
    change (algebraMap ℂ K Complex.I) ^ 2 = -1
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hα₀ : α ≠ 0 := (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr Complex.I_ne_zero
  let p (a : Fin 3) := ρ (x (order a.succ))
  let q' (a : Fin 3) := ρ (y (order a.succ))
  let plus (a : Fin 3) := p a + α * q' a
  let minus (a : Fin 3) := p a - α * q' a
  have hSquareField (e : Fin 6) :
      (v (.inl (0, order (fourPairs e).1)) - v (.inl (0, order (fourPairs e).2))) ^ 2 +
        (v (.inl (1, order (fourPairs e).1)) - v (.inl (1, order (fourPairs e).2))) ^ 2 = f₀ (r e) ^ 2 := by
    rw [hLength₂]
    exact q.reducedField_signedDistance_sq hij (order (fourPairs e).1) (order (fourPairs e).2)
  have hSquare (e : Fin 6) :
      (x (order (fourPairs e).1) - x (order (fourPairs e).2)) ^ 2 +
        (y (order (fourPairs e).1) - y (order (fourPairs e).2)) ^ 2 = r e ^ 2 := by
    apply hf₀
    simpa only [map_add, map_sub, map_pow, hx₁, hy₁] using hSquareField e
  have hInnerZero (e : Fin 6) (he : (fourPairs e).1 ≠ 0) : ρ (r e) = 0 := by
    fin_cases e
    · exact (he rfl).elim
    · exact (he rfl).elim
    · exact (he rfl).elim
    · exact hCollision 0
    · exact hCollision 2
    · exact hCollision 1
  have hOrderedZero (a d : Fin 3) (e : Fin 6) (he : fourPairs e = (a.succ, d.succ)) :
      (p a - p d) ^ 2 + (q' a - q' d) ^ 2 = 0 := by
    have h := congrArg ρ (hSquare e)
    rw [he] at h
    have hZero := hInnerZero e (by rw [he]; exact Fin.succ_ne_zero _)
    simpa only [map_pow, map_add, map_sub, hZero, zero_pow (by decide : 2 ≠ 0), p, q'] using h
  have hZero (a d : Fin 3) : (plus a - plus d) * (minus a - minus d) = 0 := by
    have hh : (p a - p d) ^ 2 + (q' a - q' d) ^ 2 = 0 := by
      rcases fourPairs_exhaustive a.succ d.succ with he | ⟨e, he | he⟩
      · obtain rfl := Fin.succ_injective _ he
        ring
      · exact hOrderedZero a d e he
      · calc
          _ = (p d - p a) ^ 2 + (q' d - q' a) ^ 2 := by ring
          _ = _ := hOrderedZero d a e he
    dsimp only [plus, minus]
    linear_combination hh - (q' a - q' d) ^ 2 * hα
  have hDistinct (a d : Fin 3) (had : a ≠ d) : plus a ≠ plus d ∨ minus a ≠ minus d := by
    by_cases h : plus a = plus d
    · right
      intro h'
      change p a + α * q' a = p d + α * q' d at h
      change p a - α * q' a = p d - α * q' d at h'
      have hp : p a = p d := by linear_combination (h + h') / 2
      have hq : (2 * α) * (q' a - q' d) = 0 := by linear_combination h - h'
      have hq' : q' a = q' d := sub_eq_zero.mp
        ((mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) hα₀))
      exact (hNontrue a d had).elim (fun h => h hp) (fun h => h hq')
    · exact Or.inl h
  have hρscalar (z : ℂ) : ρ (algebraMap ℂ A z) = algebraMap ℂ K z := rfl
  have hOrientation : ∃ η : ℂ, η ^ 2 = -1 ∧ Function.Injective
      (fun a : Fin 3 => ρ (x (order a.succ) + algebraMap ℂ A η * y (order a.succ))) := by
    rcases circular_cluster_injective_column plus minus hZero hDistinct with hp | hq
    · refine ⟨Complex.I, Complex.I_sq, ?_⟩
      simpa only [plus, p, q', map_add, map_mul, hρscalar] using hp
    · refine ⟨-Complex.I, by rw [neg_sq, Complex.I_sq], ?_⟩
      simpa only [minus, p, q', map_add, map_mul, hρscalar, map_neg, neg_mul, sub_eq_add_neg] using hq
  obtain ⟨η, hη, hInjectiveColumn⟩ := hOrientation
  obtain ⟨g, δ, E, Praw, Qraw, hg, hC, hScale, hE, hForcePraw, hForceQraw,
      hGeom, hCenter, hInertiaRaw, hAngularRaw, hKineticRaw, hColumns⟩ :=
    q.reducedField_exists_regular_inertial_circular_with_oriented_invariants hij ho hc ht₀ hI
      η hη f₀ hf₀ z hzF n hPositions hReg
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let j₁ : A →+* B := (algebraMap A[X] B).comp Polynomial.C
  let R := algebraMap A[X] B Polynomial.X
  letI : IsScalarTower ℂ L (RatFunc L) := IsScalarTower.of_algebraMap_eq' rfl
  let b := algebraMap L (RatFunc L)
  let P := Praw ∘ order
  let Q := Qraw ∘ order
  let W (a d : Fin 4) := b (v (.inr (order a, order d)))
  have hForceP (a : Fin 4) : E (E (g (P a))) =
      ∑ d, (g (P d) - g (P a)) * W a d ^ 3 :=
    (hForcePraw (order a)).trans (Equiv.sum_comp order _).symm
  have hForceQ (a : Fin 4) : E (E (g (Q a))) =
      ∑ d, (g (Q d) - g (Q a)) * W a d ^ 3 :=
    (hForceQraw (order a)).trans (Equiv.sum_comp order _).symm
  have hInertia : (∑ a, g (P a) * g (Q a)) = algebraMap ℂ (RatFunc L) (q.moment t₀) :=
    (Equiv.sum_comp order _).trans hInertiaRaw
  have hAngular : (∑ a, (g (P a) * E (g (Q a)) - E (g (P a)) * g (Q a))) =
      algebraMap ℂ (RatFunc L) (-2 * η * (q.angular t₀ : ℂ)) :=
    (Equiv.sum_comp order _).trans hAngularRaw
  have hKinetic : (∑ a, E (g (P a)) * E (g (Q a))) = algebraMap ℂ (RatFunc L) (q.potential t₀) :=
    (Equiv.sum_comp order _).trans hKineticRaw
  have hgC (a : A) : g (j₁ a) = b (f₀ a) := hC a
  let X₀ (a : Fin 4) := x (order a) + algebraMap ℂ A η * y (order a)
  let Y₀ (a : Fin 4) := x (order a) - algebraMap ℂ A η * y (order a)
  have hColumns' (a : Fin 4) : P a = R * j₁ (X₀ a) ∧ R * Q a = j₁ (Y₀ a) := by
    obtain ⟨x₀, y₀, hx₀, hy₀, hp₀, hq₀⟩ := hColumns (order a)
    have hX₀ : X₀ a = x₀ := by
      apply hf₀
      simpa only [X₀, map_add, map_mul, f₀.commutes, hx₁, hy₁] using hx₀.symm
    have hY₀ : Y₀ a = y₀ := by
      apply hf₀
      simpa only [Y₀, map_sub, map_mul, f₀.commutes, hx₁, hy₁] using hy₀.symm
    exact ⟨hX₀.symm ▸ hp₀, hY₀.symm ▸ hq₀⟩
  have hδC (a : A) : δ (j₁ a) = j₁ (D₀ a) := by
    apply hg
    change g (δ (j₁ a)) = g (j₁ (D₀ a))
    rw [hScale, hgC, hE (f₀ a), hgC, hD₀, map_mul, map_pow]
  have hδ (a : B) : g (δ a) = g (j₁ z) ^ (n : ℤ) * E (g a) := by
    rw [hgC, zpow_natCast]
    exact hScale a
  have hR : IsUnit R := (local_polynomial_isUnit_iff (Polynomial.X : A[X])).mpr
    (by rw [Polynomial.map_X]; exact Polynomial.X_ne_zero)
  have hLarge (a d : Fin 3) (had : a ≠ d) : IsUnit (P a.succ - P d.succ) := by
    rw [(hColumns' a.succ).1, (hColumns' d.succ).1, ← mul_sub, ← map_sub]
    apply hR.mul
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro he
    have h := (local_polynomial_residue_C_eq_zero (X₀ a.succ - X₀ d.succ)).mp he
    rw [map_sub] at h
    exact had (hInjectiveColumn (sub_eq_zero.mp h))
  let e (a : Fin 3) := (hOuter a).unit
  have he (a : Fin 3) : (e a : A) = r (outer a) := (hOuter a).unit_spec
  have hVar' : ∃ a : Fin 3, d₀ (ρ (e a : A)) ≠ 0 := by
    refine ⟨a, ?_⟩
    rw [he, hd₀, hDu]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hGeom' (a : Fin 6) : (j₁ (r a)) ^ 2 =
      (P (fourPairs a).1 - P (fourPairs a).2) * (Q (fourPairs a).1 - Q (fourPairs a).2) := by
    apply hg
    simp only [map_pow, map_mul, map_sub, hgC]
    change b (f₀ (r a)) ^ 2 = (g (Praw (order (fourPairs a).1)) - g (Praw (order (fourPairs a).2))) *
      (g (Qraw (order (fourPairs a).1)) - g (Qraw (order (fourPairs a).2)))
    rw [hGeom]
    simpa only [map_add, map_sub, map_pow] using congrArg b (hSquareField a).symm
  have hRec (a : Fin 6) : W (fourPairs a).1 (fourPairs a).2 = (g (j₁ (r a)))⁻¹ := by
    have hNe : ∀ a : Fin 6, (fourPairs a).1 ≠ (fourPairs a).2 := by decide
    have hh := q.signedDistance_eq_inverse_reducedReciprocal hij (order.injective.ne (hNe a))
    change s (algebraMap _ q.SignedDistanceField
      (q.signedCoordinate (order (fourPairs a).1, order (fourPairs a).2))) =
      (v (.inr (order (fourPairs a).1, order (fourPairs a).2)))⁻¹ at hh
    change b (v (.inr (order (fourPairs a).1, order (fourPairs a).2))) = _
    rw [hgC, hLength₂, hh, map_inv₀, inv_inv]
  have hSym (a d : Fin 4) : W a d = W d a := by
    by_cases heq : a = d
    · rw [heq]
    · exact congrArg b (q.reducedReciprocal_comm hij (order.injective.ne heq))
  have hU (t : ℝ) (ht : t ∈ times) : q.potential t = q.potential t₀ :=
    (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  let inv (a : Fin 6) := (g (j₁ (r a)))⁻¹
  have hPot : (∑ a, inv a) = algebraMap ℂ (RatFunc L) (q.potential t₀) := by
    let b₀ : L →ₐ[ℂ] RatFunc L := IsScalarTower.toAlgHom ℂ L (RatFunc L)
    calc
      _ = ∑ a, (b₀ (s (q.signedLength (edgeOrder a))))⁻¹ := by
        apply Finset.sum_congr rfl
        intro a _
        exact congrArg Inv.inv ((hgC _).trans (congrArg b (hLength₁ a)))
      _ = ∑ a, (b₀ (s (q.signedLength a)))⁻¹ :=
        Equiv.sum_comp edgeOrder (fun a : Fin 6 => (b₀ (s (q.signedLength a)))⁻¹)
      _ = _ := by
        simpa only [map_sum, map_inv₀, AlgHom.commutes, AlgHom.comp_apply] using
          congrArg (b₀.comp s) (q.signedLength_inverse_sum ht₀ hU)
  obtain ⟨hCenterPraw, hCenterQraw⟩ := hCenter hcenter
  have hCenterP : (∑ a, P a) = 0 := (Equiv.sum_comp order _).trans hCenterPraw
  have hCenterQ : (∑ a, Q a) = 0 := (Equiv.sum_comp order _).trans hCenterQraw
  refine finite_nontrue_triangle_false_after_exact_rotation (B₀ := B₀)
    D₀ d₀ hd₀ hDim hz c hDz (n : ℤ) δ E g hg hδC hδ X₀ Y₀ (r ∘ inner) e P Q W
    (fun a => (hColumns' a).1) (fun a => (hColumns' a).2) hCenterP hCenterQ
    ?_ ?_ hLarge ?_ ?_ hVar' hSym ?_ ?_ ?_ ?_ hForceP hForceQ
    (q.moment t₀ : ℂ) (-2 * η * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)
    (Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne') hInertia hAngular hKinetic ?_
  · intro a
    have hr : r (inner a) ≠ 0 := by
      intro h
      have hh := hLength₁ (inner a)
      rw [h, map_zero] at hh
      exact ((map_ne_zero_iff s s.injective).mpr (q.signedLength_ne_zero ht₀ (edgeOrder (inner a)))) hh.symm
    apply (map_ne_zero_iff g hg).mp
    rw [hgC]
    exact (map_ne_zero_iff b b.injective).mpr ((map_ne_zero_iff f₀ hf₀).mpr hr)
  · intro a
    exact (local_polynomial_residue_C_eq_zero _).mpr (hCollision a)
  · intro a
    fin_cases a
    · change (j₁ (r 3)) ^ 2 = (P 2 - P 1) * (Q 2 - Q 1)
      rw [hGeom' 3]
      change (P 1 - P 2) * (Q 1 - Q 2) = _
      ring
    · change (j₁ (r 5)) ^ 2 = (P 3 - P 2) * (Q 3 - Q 2)
      rw [hGeom' 5]
      change (P 2 - P 3) * (Q 2 - Q 3) = _
      ring
    · exact hGeom' 4
  · intro a
    change (j₁ (e a : A)) ^ 2 = _
    rw [he]
    fin_cases a
    · exact hGeom' 0
    · exact hGeom' 1
    · exact hGeom' 2
  · intro a
    change W 0 a.succ = (g (j₁ (e a : A)))⁻¹
    rw [he]
    fin_cases a
    · exact hRec 0
    · exact hRec 1
    · exact hRec 2
  · exact hRec 3
  · exact hRec 5
  · exact (hSym 3 1).trans (hRec 4)
  · rw [← hPot]
    change (∑ a, inv (inner a)) + (∑ a, (g (j₁ (e a : A)))⁻¹) = _
    simp_rw [he]
    change (∑ a, inv (inner a)) + (∑ a, inv (outer a)) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, inner, outer]
    change inv 3 + (inv 5 + inv 4) + (inv 0 + (inv 1 + inv 2)) =
      inv 0 + (inv 1 + (inv 2 + (inv 3 + (inv 4 + inv 5))))
    abel


/-- A finite tangent curve divisor of the reduced Newtonian orbit cannot
have the three nontrue collision edges of the cluster on bodies 1, 2, 3. -/
theorem reducedField_finite_signed_tangent_nontrue_triangle_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A B₀ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [CommRing B₀] [IsDomain B₀] [Algebra ℂ B₀] [Algebra.FiniteType ℂ B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower ℂ B₀ (IsLocalRing.ResidueField A)]
    (hDim : Algebra.trdeg ℂ (IsLocalRing.ResidueField A) ≤ 1)
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)] (z : A) (hz : Irreducible z) (m : ℤ) (c : A) :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ρ := IsLocalRing.residue A
    let inner : Fin 3 → Fin 6 := ![3, 5, 4]
    let outer : Fin 3 → Fin 6 := ![0, 1, 2]
    ∀ (r : Fin 6 → A) (x y : Fin 4 → A), (∀ a, f (r a) = s (q.signedLength a)) →
    (∀ a, f (x a) = v (.inl (0, a))) → (∀ a, f (y a) = v (.inl (1, a))) →
    (s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
    (∀ a, f z ^ m * D (f a) ∈ f.range) → f z ^ m * D (f z) = f (z * c) →
    (∀ a, ρ (r (inner a)) = 0) → (∀ a, IsUnit (r (outer a))) →
    (∀ a d : Fin 3, a ≠ d → ρ (x a.succ) ≠ ρ (x d.succ) ∨ ρ (y a.succ) ≠ ρ (y d.succ)) →
    (∃ a : Fin 3, ∃ u : Aˣ, f (u : A) = f z ^ m * D (f (r (outer a)))) → False := by
  intro L f s D v ρ inner outer r x y hLength hx hy hRef hRegular hTangent hCollision hOuter hNontrue hVar
  refine q.reducedField_finite_signed_tangent_nontrue_triangle_false_reindexed (B₀ := B₀)
    hij ho hc ht₀ hcenter hI hn hDim z hz m c (Equiv.refl (Fin 4))
    r x y hLength hx hy hRef hRegular hTangent ?_ ?_ ?_ ?_
  · simpa only [fourEdgeOrder_refl_apply] using hCollision
  · simpa only [fourEdgeOrder_refl_apply] using hOuter
  · exact hNontrue
  · simpa only [fourEdgeOrder_refl_apply] using hVar

end

end SaariVerification.NewtonianTrajectory
