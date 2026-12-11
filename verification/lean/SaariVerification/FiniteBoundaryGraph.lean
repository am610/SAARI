import SaariVerification.CollisionGraphs
import SaariVerification.ProjectiveResidueDimension
import SaariVerification.ReducedFrameBoundary
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
In the residue field of a finite Newtonian boundary, a signed length
vanishes precisely when its endpoints coincide in at least one circular
coordinate. If both coordinates have at most two distinct values,
the inertia equation forces all the signed lengths to be constant.
-/
namespace SaariVerification

open scoped BigOperators

/-- If both circular-coordinate columns have at most two distinct values,
    all their edge products are ground-field constants once their sum
    is a nonzero ground-field constant. -/
theorem edge_products_constant_of_two_values {k F ι E : Type*} [Field k] [Field F]
    [Algebra k F] [Fintype E] (edges : E → ι × ι) (x y : ι → F)
    (x₁ x₂ y₁ y₂ : F) (hx : ∀ i, x i = x₁ ∨ x i = x₂)
    (hy : ∀ i, y i = y₁ ∨ y i = y₂)
    {I : k} (hI₀ : I ≠ 0)
    (hI : (∑ e, (x (edges e).1 - x (edges e).2) * (y (edges e).1 - y (edges e).2)) =
      algebraMap k F I) :
    ∀ e, (x (edges e).1 - x (edges e).2) * (y (edges e).1 - y (edges e).2) ∈
      (algebraMap k F).range := by
  classical
  let f := algebraMap k F
  have hDiff (u : ι → F) (a b : F) (hu : ∀ i, u i = a ∨ u i = b)
      (i j : ι) : ∃ c : k, u i - u j = f c * (a - b) := by
    rcases hu i with hi | hi <;> rcases hu j with hj | hj
    · exact ⟨0, by simp [hi, hj]⟩
    · exact ⟨1, by simp [hi, hj]⟩
    · exact ⟨-1, by rw [hi, hj, map_neg, map_one]; ring⟩
    · exact ⟨0, by simp [hi, hj]⟩
  let d := (x₁ - x₂) * (y₁ - y₂)
  have hCoeff (e : E) : ∃ c : k,
      (x (edges e).1 - x (edges e).2) * (y (edges e).1 - y (edges e).2) = f c * d := by
    obtain ⟨a, ha⟩ := hDiff x x₁ x₂ hx (edges e).1 (edges e).2
    obtain ⟨b, hb⟩ := hDiff y y₁ y₂ hy (edges e).1 (edges e).2
    refine ⟨a * b, ?_⟩
    rw [ha, hb, map_mul]
    dsimp only [d]
    ring
  choose c hc using hCoeff
  let S := ∑ e, c e
  have hS : f S * d = f I := by
    change f (∑ e, c e) * d = f I
    rw [map_sum, Finset.sum_mul, ← hI]
    exact Finset.sum_congr rfl fun e _ => (hc e).symm
  have hS₀ : f S ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hS
    exact ((map_ne_zero_iff f f.injective).mpr hI₀) hS.symm
  have hd : f (I / S) = d := by
    rw [map_div₀, eq_comm]
    exact (eq_div_iff hS₀).mpr (mul_comm d (f S) ▸ hS)
  intro e
  exact ⟨c e * (I / S), by rw [map_mul, hd, hc e]⟩

theorem in_groundField_of_square_in_groundField {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] {x : F} (h : x ^ 2 ∈ (algebraMap k F).range) :
    x ∈ (algebraMap k F).range := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
  have he : (algebraMap k F b) ^ 2 = x ^ 2 := by rw [← map_pow, hb, ha]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact ⟨b, h⟩
  · exact ⟨-b, by rw [map_neg, h, neg_neg]⟩

/-- A nonconstant length residue requires at least two distinct values
    in each circular column and at least five across the two columns. -/
theorem circular_residue_block_bounds {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] [DecidableEq F] (u v : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2))
    {I : k} (hI₀ : I ≠ 0)
    (hI : (∑ e, r e ^ 2) = algebraMap k F I)
    (hNonconst : ∃ e, r e ∉ (algebraMap k F).range) :
    let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
    let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
    2 ≤ g.blocks ∧ 2 ≤ h.blocks ∧ 5 ≤ g.blocks + h.blocks := by
  let values (w : Fin 4 → F) : Finset F := {w 3, w 2, w 1, w 0}
  let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
  let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
  have hMem (w : Fin 4 → F) (a : Fin 4) : w a ∈ values w := by
    fin_cases a <;> simp [values]
  obtain ⟨e, he⟩ := hNonconst
  have hLen : r e ≠ 0 := by
    rintro hz
    exact he ⟨0, (map_zero _).trans hz.symm⟩
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp (hSq e ▸ pow_ne_zero 2 hLen)
  have hTwo (w : Fin 4 → F)
      (hw : w (fourPairs e).1 - w (fourPairs e).2 ≠ 0) : 2 ≤ (values w).card := by
    by_contra! ht
    exact hw (sub_eq_zero.mpr (Finset.card_le_one_iff.mp (by omega)
      (hMem w _) (hMem w _)))
  have hCover (w : Fin 4 → F) (hw : (values w).card = 2) :
      ∃ p q : F, ∀ a, w a = p ∨ w a = q := by
    obtain ⟨p, q, _, hpq⟩ := Finset.card_eq_two.mp hw
    exact ⟨p, q, fun a => by simpa [hpq] using hMem w a⟩
  have hbU : g.blocks = (values u).card :=
    EdgeMask.blocks_ofCoordinates_eq_card (u 0) (u 1) (u 2) (u 3)
  have hbV : h.blocks = (values v).card :=
    EdgeMask.blocks_ofCoordinates_eq_card (v 0) (v 1) (v 2) (v 3)
  have hSum : (∑ a,
      (u (fourPairs a).1 - u (fourPairs a).2) * (v (fourPairs a).1 - v (fourPairs a).2)) =
      algebraMap k F I := by
    simpa only [hSq] using hI
  have hu' := hTwo u hu
  have hv' := hTwo v hv
  change 2 ≤ g.blocks ∧ 2 ≤ h.blocks ∧ 5 ≤ g.blocks + h.blocks
  rw [hbU, hbV]
  refine ⟨hu', hv', ?_⟩
  by_contra! ht
  obtain ⟨u₁, u₂, hu₂⟩ := hCover u (by omega)
  obtain ⟨v₁, v₂, hv₂⟩ := hCover v (by omega)
  apply he
  apply in_groundField_of_square_in_groundField
  rw [hSq]
  exact edge_products_constant_of_two_values fourPairs u v u₁ u₂ v₁ v₂ hu₂ hv₂ hI₀ hSum e

/-- The number of edges in the union of the two circular equality
    graphs is the number of vanishing signed lengths. -/
theorem circular_residue_zero_edge_count {F : Type*} [Field F] [DecidableEq F]
    (u v : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2)) :
    let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
    let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
    (EdgeMask.zip (· || ·) g h).edgeCount = (Finset.univ.filter (fun e => r e = 0)).card := by
  let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
  let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
  have hZero (e : Fin 6) : r e = 0 ↔ u (fourPairs e).1 = u (fourPairs e).2 ∨
      v (fourPairs e).1 = v (fourPairs e).2 := by
    rw [← pow_eq_zero_iff (n := 2) (by decide), hSq e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hCount (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
    by_cases hp : p <;> simp [hp]
  calc
    (EdgeMask.zip (· || ·) g h).edgeCount =
        ∑ e, (decide (u (fourPairs e).1 = u (fourPairs e).2) ||
          decide (v (fourPairs e).1 = v (fourPairs e).2)).toNat := by
      simp [g, h, EdgeMask.edgeCount, EdgeMask.zip, EdgeMask.ofCoordinates,
        Fin.sum_univ_succ, fourPairs, Nat.add_assoc]
    _ = (Finset.univ.filter (fun e => r e = 0)).card := by
      simp_rw [← Bool.decide_or, ← hZero, hCount]
      exact Finset.sum_boole _ _

/-- If three signed lengths vanish at a finite divisor with nonconstant
    signed-length image, its circular equality graph has one of the four
    possible signatures. -/
theorem circular_residue_divisor_graph {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] [DecidableEq F] (u v : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2))
    {I : k} (hI₀ : I ≠ 0) (hI : (∑ e, r e ^ 2) = algebraMap k F I)
    (hNonconst : ∃ e, r e ∉ (algebraMap k F).range)
    (hThree : 3 ≤ (Finset.univ.filter (fun e => r e = 0)).card) :
    let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
    let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
    EdgeMask.signature g h ∈ EdgeMask.divisorSignatures := by
  obtain ⟨hu, hv, hSum⟩ := circular_residue_block_bounds u v r hSq hI₀ hI hNonconst
  exact EdgeMask.finiteDivisorGraph _ _
    (EdgeMask.ofCoordinates_isPartition (u 0) (u 1) (u 2) (u 3))
    (EdgeMask.ofCoordinates_isPartition (v 0) (v 1) (v 2) (v 3))
    hu hv hSum ((circular_residue_zero_edge_count u v r hSq).symm ▸ hThree)

/-- The residue of a squared length is the product of the circular
    differences at its endpoints. -/
theorem residue_length_square_eq_circular_product {k A : Type*} [Field k]
    [CommRing A] [IsLocalRing A] [Algebra k A] (η : k) (hη : η ^ 2 = -1)
    (x₁ x₂ y₁ y₂ r : A) (hr : r ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    let f := IsLocalRing.residue A
    let u := algebraMap k A η
    (f r) ^ 2 =
      (f (x₁ + u * y₁) - f (x₂ + u * y₂)) *
      (f (x₁ - u * y₁) - f (x₂ - u * y₂)) := by
  let u := algebraMap k A η
  have hu : u ^ 2 = -1 := by
    simpa only [u, map_pow, map_neg, map_one] using congrArg (algebraMap k A) hη
  have he : r ^ 2 =
      ((x₁ + u * y₁) - (x₂ + u * y₂)) * ((x₁ - u * y₁) - (x₂ - u * y₂)) := by
    rw [hr]
    linear_combination (y₁ - y₂) ^ 2 * hu
  simpa only [u, map_mul, map_sub, map_pow] using congrArg (IsLocalRing.residue A) he

/-- A vanishing length in the residue field is detected by equality of
    its endpoints in one of the circular-coordinate columns. -/
theorem residue_length_zero_iff_circular_coincidence {k A : Type*} [Field k]
    [CommRing A] [IsLocalRing A] [Algebra k A] (η : k) (hη : η ^ 2 = -1)
    (x₁ x₂ y₁ y₂ r : A) (hr : r ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    let f := IsLocalRing.residue A
    let u := algebraMap k A η
    f r = 0 ↔ f (x₁ + u * y₁) = f (x₂ + u * y₂) ∨
      f (x₁ - u * y₁) = f (x₂ - u * y₂) := by
  let f := IsLocalRing.residue A
  let u := algebraMap k A η
  change f r = 0 ↔ f (x₁ + u * y₁) = f (x₂ + u * y₂) ∨
    f (x₁ - u * y₁) = f (x₂ - u * y₂)
  rw [← pow_eq_zero_iff (n := 2) (by decide),
    residue_length_square_eq_circular_product η hη x₁ x₂ y₁ y₂ r hr,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

end SaariVerification

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 1900000 in
/-- The finite residue configuration satisfies the signed-length
    identities and the physical inertia equation. -/
theorem finite_boundary_residue_geometry (hij : i ≠ j) (hcenter : q.IsCentered)
    {t₀ : ℝ} (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (x y : Fin 4 → A) (r : Fin 6 → A)
    (hX : ∀ a, f (x a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)))
    (hY : ∀ a, f (y a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)))
    (hR : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e)) :
    let res := IsLocalRing.residue A
    let e := algebraMap ℂ A Complex.I
    let u (a : Fin 4) := res (x a + e * y a)
    let v (a : Fin 4) := res (x a - e * y a)
    (∀ e, (res (r e)) ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2)) ∧
    (∑ e, (res (r e)) ^ 2) = algebraMap ℂ (IsLocalRing.ResidueField A) ((4 * q.moment t₀ : ℝ) : ℂ) := by
  constructor
  · intro e
    let a := (fourPairs e).1
    let b := (fourPairs e).2
    have hSq : r e ^ 2 = (x a - x b) ^ 2 + (y a - y b) ^ 2 := by
      apply hf
      simp only [map_pow, map_add, map_sub, hX, hY, hR]
      exact (q.reducedField_signedDistance_sq hij a b).symm
    exact residue_length_square_eq_circular_product Complex.I Complex.I_sq
      (x a) (x b) (y a) (y b) (r e) hSq
  · let I : ℂ := (4 * q.moment t₀ : ℝ)
    have hSum : (∑ e, r e ^ 2) = algebraMap ℂ A I := by
      apply hf
      simp only [map_sum, map_pow, hR, f.commutes]
      have h := congrArg (q.signedDistanceFieldToReducedPhaseFunctionField hij)
        (q.signedLength_inertia hcenter hI)
      simpa only [I, map_sum, map_pow, AlgHom.commutes] using h
    have hr (a : ℂ) : IsLocalRing.residue A (algebraMap ℂ A a) =
        algebraMap ℂ (IsLocalRing.ResidueField A) a := by
      rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simpa only [map_sum, map_pow, hr] using congrArg (IsLocalRing.residue A) hSum

/-- The finite Newtonian boundary has one of the four collision graph
    signatures if its signed-length image varies and at least three
    lengths vanish. -/
theorem finite_boundary_residue_graph_signature (hij : i ≠ j)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (x y : Fin 4 → A) (r : Fin 6 → A)
    (hX : ∀ a, f (x a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)))
    (hY : ∀ a, f (y a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)))
    (hR : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e)) :
    let F := IsLocalRing.ResidueField A
    letI : DecidableEq F := Classical.decEq F
    let ρ := IsLocalRing.residue A
    let η := algebraMap ℂ A Complex.I
    let u (a : Fin 4) := ρ (x a + η * y a)
    let v (a : Fin 4) := ρ (x a - η * y a)
    let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
    let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
    (∃ e : Fin 6, ρ (r e) ∉ (algebraMap ℂ F).range) →
    3 ≤ (Finset.univ.filter (fun e => ρ (r e) = 0)).card →
    EdgeMask.signature g h ∈ EdgeMask.divisorSignatures := by
  intro F ρ η u v g h hNonconst hThree
  letI : DecidableEq F := Classical.decEq F
  obtain ⟨hSq, hSum⟩ := q.finite_boundary_residue_geometry hij hcenter hI f hf x y r hX hY hR
  have hI₀ : ((4 * q.moment t₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (q.moment_positive ht₀)).ne'
  exact circular_residue_divisor_graph u v (fun e => ρ (r e)) hSq hI₀ hSum hNonconst hThree

/-- If both circular residue columns have at most two values,
    every signed length has constant residue. -/
theorem finite_boundary_residue_lengths_constant_of_two_values (hij : i ≠ j)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (x y : Fin 4 → A) (r : Fin 6 → A)
    (hX : ∀ a, f (x a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)))
    (hY : ∀ a, f (y a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)))
    (hR : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hPlus : let ρ := IsLocalRing.residue A
      let η := algebraMap ℂ A Complex.I
      ∃ p q : IsLocalRing.ResidueField A, ∀ a, ρ (x a + η * y a) = p ∨ ρ (x a + η * y a) = q)
    (hMinus : let ρ := IsLocalRing.residue A
      let η := algebraMap ℂ A Complex.I
      ∃ p q : IsLocalRing.ResidueField A, ∀ a, ρ (x a - η * y a) = p ∨ ρ (x a - η * y a) = q) :
    ∀ e, IsLocalRing.residue A (r e) ∈ (algebraMap ℂ (IsLocalRing.ResidueField A)).range := by
  let ρ := IsLocalRing.residue A
  let η := algebraMap ℂ A Complex.I
  let u (a : Fin 4) := ρ (x a + η * y a)
  let v (a : Fin 4) := ρ (x a - η * y a)
  obtain ⟨u₁, u₂, hu⟩ := hPlus
  obtain ⟨v₁, v₂, hv⟩ := hMinus
  obtain ⟨hSq, hSum⟩ := q.finite_boundary_residue_geometry hij hcenter hI f hf
    x y r hX hY hR
  have hSum' : (∑ e, (u (fourPairs e).1 - u (fourPairs e).2) *
      (v (fourPairs e).1 - v (fourPairs e).2)) =
      algebraMap ℂ (IsLocalRing.ResidueField A) ((4 * q.moment t₀ : ℝ) : ℂ) := by
    rw [← hSum]
    exact Finset.sum_congr rfl fun e _ => (hSq e).symm
  have hI₀ : ((4 * q.moment t₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (q.moment_positive ht₀)).ne'
  intro e
  apply in_groundField_of_square_in_groundField
  rw [hSq e]
  exact edge_products_constant_of_two_values fourPairs u v u₁ u₂ v₁ v₂ hu hv hI₀ hSum' e

end

end SaariVerification.NewtonianTrajectory
