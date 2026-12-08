import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A regular tangent derivation descends to the residue field. If it takes
some local element to a unit, the induced derivation is nonzero.
-/
namespace SaariVerification

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A derivation preserving the maximal ideal induces a derivation on
    the residue field and commutes with reduction. -/
theorem exists_residue_derivation [IsLocalRing A] (D : Derivation k A A)
    (hStable : ∀ {a}, a ∈ IsLocalRing.maximalIdeal A → D a ∈ IsLocalRing.maximalIdeal A) :
    ∃ d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a) := by
  classical
  let F := IsLocalRing.ResidueField A
  let ρ : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  have hOnto : Function.Surjective ρ := IsLocalRing.residue_surjective
  let lift (x : F) : A := Classical.choose (hOnto x)
  have hLift (x : F) : ρ (lift x) = x := Classical.choose_spec (hOnto x)
  let δ (x : F) : F := ρ (D (lift x))
  have hδ (a : A) : δ (ρ a) = ρ (D a) := by
    have hMem : lift (ρ a) - a ∈ IsLocalRing.maximalIdeal A := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      change ρ (lift (ρ a) - a) = 0
      rw [map_sub, hLift, sub_self]
    have hZero : ρ (D (lift (ρ a) - a)) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (hStable hMem)
    change ρ (D (lift (ρ a))) = ρ (D a)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hZero)
  have hSmul (c : k) (a : A) : ρ (c • a) = c • ρ a := ρ.toLinearMap.map_smul _ _
  refine ⟨{ toFun := δ
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, hδ⟩
  · intro x y
    obtain ⟨a, rfl⟩ := hOnto x
    obtain ⟨b, rfl⟩ := hOnto y
    change δ (ρ a + ρ b) = δ (ρ a) + δ (ρ b)
    rw [← map_add ρ a b, hδ, hδ, hδ]
    simp only [map_add]
  · intro c x
    obtain ⟨a, rfl⟩ := hOnto x
    change δ (c • ρ a) = c • δ (ρ a)
    have hD : D (c • a) = c • D a := D.toLinearMap.map_smul c a
    rw [← hSmul, hδ, hδ, hD, hSmul]
  · change δ 1 = 0
    rw [← ρ.map_one, hδ, D.map_one_eq_zero, map_zero]
  · intro x y
    obtain ⟨a, rfl⟩ := hOnto x
    obtain ⟨b, rfl⟩ := hOnto y
    change δ (ρ a * ρ b) = ρ a * δ (ρ b) + ρ b * δ (ρ a)
    rw [← map_mul ρ a b, hδ, hδ, hδ, D.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]

/-- A primitive derivation tangent to the uniformizer of a discrete
    valuation ring induces a nonzero residue derivation. -/
theorem exists_nonzero_residue_derivation [IsDomain A] [IsDiscreteValuationRing A]
    (D : Derivation k A A) {z : A} (hz : Irreducible z) (hTangent : z ∣ D z)
    (hPrimitive : ∃ a, IsUnit (D a)) :
    ∃ d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      d ≠ 0 ∧ ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a) := by
  have hStable {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) :
      D a ∈ IsLocalRing.maximalIdeal A := by
    rw [hz.maximalIdeal_eq, Ideal.mem_span_singleton] at ha ⊢
    obtain ⟨b, rfl⟩ := ha
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_right _ _) (hTangent.mul_left _)
  obtain ⟨d, hd⟩ := exists_residue_derivation D hStable
  refine ⟨d, ?_, hd⟩
  obtain ⟨a, ha⟩ := hPrimitive
  intro hZero
  have hUnit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ha
  apply hUnit
  rw [← hd, hZero, Derivation.zero_apply]

/-- A uniformizer scaling of a time derivation contributes a logarithmic
    derivative term to its second derivative. -/
theorem second_derivative_uniformizer_scaling {F : Type*} [Field F] [Algebra k F]
    (Dtime : Derivation k F F) {z : F} (hz : z ≠ 0) (m : ℤ) (a : F) :
    let D : Derivation k F F := z ^ m • Dtime
    z ^ (2 * m) * Dtime (Dtime a) = D (D a) - (m : F) * (D z / z) * D a := by
  have hSq : z ^ (2 * m) = z ^ m * z ^ m := by
    rw [two_mul, zpow_add₀ hz]
  have hInv : z ^ (m - 1) = z ^ m / z := by
    rw [zpow_sub₀ hz, zpow_one]
  change z ^ (2 * m) * Dtime (Dtime a) =
    z ^ m * Dtime (z ^ m * Dtime a) - (m : F) * ((z ^ m * Dtime z) / z) * (z ^ m * Dtime a)
  rw [hSq, Dtime.leibniz, Dtime.leibniz_zpow, smul_eq_mul, smul_eq_mul, zsmul_eq_mul, hInv]
  simp only [div_eq_mul_inv, smul_eq_mul]
  ring

/-- At a tangent divisor, the scaled physical acceleration of a term
    has a regular coefficient at the same order. Its reduction is
    given by two weighted residue derivatives. -/
theorem exists_tangent_weighted_acceleration [IsLocalRing A] {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (m n : ℤ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (b : A) (hTangent : D z = z * b)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (a : A) :
    let F₀ := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let P (j : ℤ) (x : F₀) := d x - (j : F₀) * ρ b * x
    ∃ s : A, f z ^ n * f s = f z ^ (2 * m) * Dtime (Dtime (f z ^ n * f a)) ∧
      ρ s = P (m - n) (P (-n) (ρ a)) := by
  let ρ := IsLocalRing.residue A
  let Δ : Derivation k F F := f z ^ m • Dtime
  have hΔ (a : A) : Δ (f a) = f (D a) := (hD a).symm
  have hScale : Δ (f z) / f z = f b := by
    rw [hΔ, hTangent, map_mul, mul_comm, mul_div_cancel_right₀ _ hz]
  let W (a : A) := D a + (n : A) * b * a
  have hAct (a : A) : Δ (f z ^ n * f a) = f z ^ n * f (W a) := by
    have hPow : f z ^ (n - 1) * f z = f z ^ n := by
      rw [zpow_sub₀ hz, zpow_one, div_mul_cancel₀ _ hz]
    rw [Δ.leibniz, smul_eq_mul, smul_eq_mul, Δ.leibniz_zpow, zsmul_eq_mul,
      smul_eq_mul, hΔ, hΔ, hTangent]
    simp only [W, map_add, map_intCast, map_mul]
    linear_combination f a * (n : F) * f b * hPow
  let s := D (W a) - ((m - n : ℤ) : A) * b * W a
  refine ⟨s, ?_, ?_⟩
  · symm
    rw [second_derivative_uniformizer_scaling Dtime hz m (f z ^ n * f a)]
    change Δ (Δ (f z ^ n * f a)) - (m : F) * (Δ (f z) / f z) *
      Δ (f z ^ n * f a) = f z ^ n * f s
    rw [hScale, hAct, hAct]
    simp only [s, W, map_add, map_mul, map_sub, map_intCast, Int.cast_sub]
    ring
  · have hFirst : ρ (W a) = d (ρ a) - ((-n : ℤ) : IsLocalRing.ResidueField A) * ρ b * ρ a := by
      simp only [W, ρ, hd, map_add, map_mul, map_intCast, Int.cast_neg, neg_mul, sub_neg_eq_add]
    let a₀ := d (ρ a) - ((-n : ℤ) : IsLocalRing.ResidueField A) * ρ b * ρ a
    change ρ s = d a₀ - ((m - n : ℤ) : IsLocalRing.ResidueField A) * ρ b * a₀
    have hδ (a : A) : ρ (D a) = d (ρ a) := (hd a).symm
    simp only [s, map_sub, map_mul, map_intCast, hδ, hFirst, a₀]

/-- Compare any regular lift of the scaled acceleration with the
    weighted residue derivatives. -/
theorem tangent_residue_weighted_acceleration [IsLocalRing A] {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (m n : ℤ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (b : A) (hTangent : D z = z * b)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (a s : A) (hs : f z ^ n * f s = f z ^ (2 * m) * Dtime (Dtime (f z ^ n * f a))) :
    let F₀ := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let P (j : ℤ) (x : F₀) := d x - (j : F₀) * ρ b * x
    ρ s = P (m - n) (P (-n) (ρ a)) := by
  obtain ⟨r, hr, hRes⟩ :=
    exists_tangent_weighted_acceleration f Dtime D hz m n hD b hTangent d hd a
  have h : s = r := hf (mul_left_cancel₀ (zpow_ne_zero n hz) (hs.trans hr.symm))
  exact h.symm ▸ hRes

/-- For a regular position coordinate, the scaled physical
    acceleration has only the second-derivative uniformizer correction. -/
theorem tangent_residue_scaled_acceleration [IsLocalRing A] {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (m : ℤ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (b : A) (hTangent : D z = z * b)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (a s : A) (hs : f s = f z ^ (2 * m) * Dtime (Dtime (f a))) :
    let ρ := IsLocalRing.residue A
    ρ s = d (d (ρ a)) - (m : IsLocalRing.ResidueField A) * ρ b * d (ρ a) := by
  have hs' : f z ^ (0 : ℤ) * f s =
      f z ^ (2 * m) * Dtime (Dtime (f z ^ (0 : ℤ) * f a)) := by
    simpa only [zpow_zero, one_mul] using hs
  simpa only [sub_zero, neg_zero, Int.cast_zero, zero_mul] using
    tangent_residue_weighted_acceleration f hf Dtime D hz m 0 hD b hTangent d hd a s hs'

end SaariVerification
