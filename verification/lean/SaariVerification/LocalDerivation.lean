import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
The leading order of differentiation in a local coordinate depends on
whether the regular derivation is transverse or tangent to the divisor.
These statements use the uniformizer and a unit factor directly.
-/
namespace SaariVerification

noncomputable section

section Affine

variable {k R K : Type*} [Field k] [CommRing R] [IsDomain R] [Field K]
  [Algebra k R] [Algebra k K] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]

/-- Multiplying a derivation of an affine function field by one nonzero
    denominator gives a derivation preserving the affine coordinate ring. -/
theorem affine_derivation_clear_denominators [Algebra.FiniteType k R] (D : Derivation k K K) :
    ∃ b : R, b ≠ 0 ∧ ∀ r : R,
      algebraMap R K b * D (algebraMap R K r) ∈ (algebraMap R K).range := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let m := algebraMap R K
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s
    (fun r => D (m r))
  refine ⟨b, nonZeroDivisors.ne_zero b.property, ?_⟩
  intro r
  have hr : r ∈ Algebra.adjoin k (s : Set R) := hs.symm ▸ Algebra.mem_top
  change m b * D (m r) ∈ m.range
  refine Algebra.adjoin_induction (p := fun a _ => m b * D (m a) ∈ m.range) ?_ ?_ ?_ ?_ hr
  · intro a ha
    change m b * D (m a) ∈ m.range
    have he := hb a ha
    change (b : R) • D (m a) ∈ m.range at he
    simpa only [Algebra.smul_def] using he
  · intro c
    change m b * D (algebraMap R K (algebraMap k R c)) ∈ m.range
    rw [← IsScalarTower.algebraMap_apply k R K, D.map_algebraMap, mul_zero]
    exact m.range.zero_mem
  · intro a c _ _ ha hc
    rw [map_add, map_add, mul_add]
    exact m.range.add_mem ha hc
  · intro a c _ _ ha hc
    have he : m b * D (m (a * c)) =
        (m a * (m b * D (m c))) + (m c * (m b * D (m a))) := by
      rw [map_mul, D.leibniz]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact m.range.add_mem (m.range.mul_mem ⟨a, rfl⟩ hc) (m.range.mul_mem ⟨c, rfl⟩ ha)

omit [IsDomain R] [Algebra k R] [IsScalarTower k R K] [IsFractionRing R K] in
/-- A multiplier making a derivation regular on an affine domain also
    makes it regular on its local ring at a prime. -/
theorem localized_derivation_mul_mem (D : Derivation k K K) (b : R)
    (hRegular : ∀ r : R,
      algebraMap R K b * D (algebraMap R K r) ∈ (algebraMap R K).range)
    (P : Ideal R) [P.IsPrime] (A : Type*) [CommRing A] [Algebra R A] [Algebra A K]
    [IsScalarTower R A K] [IsLocalization.AtPrime A P] :
    ∀ a : A, algebraMap R K b * D (algebraMap A K a) ∈ (algebraMap A K).range := by
  let m := algebraMap R K
  let n := algebraMap A K
  let T := n.range
  have hMap (r : R) : n (algebraMap R A r) = m r :=
    (IsScalarTower.algebraMap_apply R A K r).symm
  have hR (r : R) : m b * D (m r) ∈ T := by
    obtain ⟨a, ha⟩ := hRegular r
    exact ⟨algebraMap R A a, (IsScalarTower.algebraMap_apply R A K a).symm.trans ha⟩
  intro a
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj P.primeCompl a
  have he := congrArg n hs
  change n (a * algebraMap R A s) = n (algebraMap R A r) at he
  simp only [map_mul, hMap] at he
  have h' := congrArg D he
  rw [D.leibniz] at h'
  simp only [smul_eq_mul] at h'
  have hsUnit := IsLocalization.map_units A s
  let u := hsUnit.unit
  have hu : n (u : A) = m s := by
    rw [hsUnit.unit_spec, ← IsScalarTower.algebraMap_apply R A K]
  have hInv : (m s)⁻¹ ∈ T := by
    refine ⟨(u⁻¹ : Aˣ), eq_inv_of_mul_eq_one_right ?_⟩
    rw [← hu, ← map_mul, Units.mul_inv, map_one]
  have hNonzero : m s ≠ 0 := by rw [← hu]; exact (u.isUnit.map n).ne_zero
  have hEq : m b * D (n a) =
      ((m b * D (m r)) - n a * (m b * D (m s))) * (m s)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hNonzero).mpr
    linear_combination (m b) * h'
  rw [hEq]
  exact T.mul_mem (T.sub_mem (hR r) (T.mul_mem ⟨a, rfl⟩ (hR s))) hInv

/-- A common denominator on an affine domain also clears the poles
    of the derivation on its local ring at a prime. -/
theorem localized_derivation_clear_denominators [Algebra.FiniteType k R] (D : Derivation k K K)
    (P : Ideal R) [P.IsPrime] (A : Type*) [CommRing A] [Algebra R A] [Algebra A K]
    [IsScalarTower R A K] [IsLocalization.AtPrime A P] :
    ∃ b : R, b ≠ 0 ∧ ∀ a : A,
      algebraMap R K b * D (algebraMap A K a) ∈ (algebraMap A K).range := by
  obtain ⟨b, hb, hRegular⟩ := affine_derivation_clear_denominators (R := R) D
  exact ⟨b, hb, localized_derivation_mul_mem D b hRegular P A⟩

/-- On a discrete valuation localization, a power of a uniformizer
    clears the poles of a rational derivation. -/
theorem derivation_regular_after_uniformizer_power [Algebra.FiniteType k R] (D : Derivation k K K)
    (P : Ideal R) [P.IsPrime] (A : Type*) [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra A K] [IsScalarTower R A K] [IsLocalization.AtPrime A P] [IsFractionRing A K]
    [IsDiscreteValuationRing A] {z : A} (hz : Irreducible z) :
    ∃ t : ℕ, ∀ a : A,
      (algebraMap A K z) ^ t * D (algebraMap A K a) ∈ (algebraMap A K).range := by
  obtain ⟨b, hb, hRegular⟩ := localized_derivation_clear_denominators D P A
  let m := algebraMap A K
  let b' := algebraMap R A b
  have hb' : b' ≠ 0 := by
    intro h
    have he := congrArg m h
    rw [map_zero, ← IsScalarTower.algebraMap_apply R A K] at he
    exact hb ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp he)
  obtain ⟨t, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb' hz
  obtain ⟨u, hu⟩ := h.symm
  have he : m z ^ t * m (u : A) = algebraMap R K b := by
    rw [← map_pow, ← map_mul, hu, ← IsScalarTower.algebraMap_apply R A K]
  refine ⟨t, fun a => ?_⟩
  have hMul := m.range.mul_mem (show m (↑(u⁻¹ : Aˣ) : A) ∈ m.range from ⟨_, rfl⟩) (hRegular a)
  have hu' : m (↑(u⁻¹ : Aˣ) : A) * m (u : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hCancel : m (↑(u⁻¹ : Aˣ) : A) * (algebraMap R K b * D (m a)) = m z ^ t * D (m a) := by
    rw [← he]
    calc
      _ = m z ^ t * (m (↑(u⁻¹ : Aˣ) : A) * m (u : A)) * D (m a) := by ring
      _ = _ := by rw [hu', mul_one]
  rwa [hCancel] at hMul

/-- A nonzero derivation can be scaled by an integer power of the
    uniformizer to be regular and to take a unit value somewhere. -/
theorem derivation_primitive_after_uniformizer_power [Algebra.FiniteType k R] (D : Derivation k K K)
    (hD : D ≠ 0) (P : Ideal R) [P.IsPrime] (A : Type*) [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra A K] [IsScalarTower R A K] [IsLocalization.AtPrime A P] [IsFractionRing A K]
    [IsDiscreteValuationRing A] {z : A} (hz : Irreducible z) :
    ∃ t : ℤ, (∀ a : A, (algebraMap A K z) ^ t * D (algebraMap A K a) ∈ (algebraMap A K).range) ∧
      ∃ a : A, ∃ u : Aˣ,
        (algebraMap A K z) ^ t * D (algebraMap A K a) = algebraMap A K (u : A) := by
  classical
  let m := algebraMap A K
  let Z := m z
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hz.ne_zero
  obtain ⟨t, ht⟩ := derivation_regular_after_uniformizer_power D P A hz
  have hNot : ∃ a : A, D (m a) ≠ 0 := by
    by_contra! he
    apply hD
    ext x
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := A) x
    rw [← hab, D.leibniz_div, Derivation.zero_apply]
    have ha : D (algebraMap A K a) = 0 := he a
    have hb : D (algebraMap A K b) = 0 := he b
    simp [ha, hb]
  have hFactor {a : A} (ha : D (m a) ≠ 0) :
      ∃ (n : ℕ) (u : Aˣ), Z ^ t * D (m a) = Z ^ n * m (u : A) := by
    obtain ⟨b, hb⟩ := ht a
    have hb₀ : b ≠ 0 := by
      intro h
      apply mul_ne_zero (pow_ne_zero t hz₀) ha
      exact (by simpa only [h, map_zero] using hb.symm)
    obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb₀ hz
    obtain ⟨u, hu⟩ := h.symm
    refine ⟨n, u, ?_⟩
    change Z ^ t * D (m a) = m z ^ n * m (u : A)
    rw [← map_pow m z n, ← map_mul m (z ^ n) (u : A), hu]
    exact hb.symm
  let S := fun n : ℕ => ∃ (a : A) (u : Aˣ), Z ^ t * D (m a) = Z ^ n * m (u : A)
  have hS : ∃ n, S n := by
    obtain ⟨a, ha⟩ := hNot
    obtain ⟨n, u, he⟩ := hFactor ha
    exact ⟨n, a, u, he⟩
  let n₀ := Nat.find hS
  have hShift {a : A} {n : ℕ} {u : Aˣ} (ha : Z ^ t * D (m a) = Z ^ n * m (u : A)) :
      Z ^ ((t : ℤ) - n₀) * D (m a) = Z ^ ((n : ℤ) - n₀) * m (u : A) := by
    rw [zpow_sub₀ hz₀, zpow_sub₀ hz₀, zpow_natCast, zpow_natCast, zpow_natCast,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ha]
  refine ⟨(t : ℤ) - n₀, ?_, ?_⟩
  · intro a
    change Z ^ ((t : ℤ) - n₀) * D (m a) ∈ m.range
    by_cases ha : D (m a) = 0
    · simpa only [ha, mul_zero] using m.range.zero_mem
    obtain ⟨n, u, h⟩ := hFactor ha
    have hn : n₀ ≤ n := Nat.find_min' hS ⟨a, u, h⟩
    have hn' : (n : ℤ) - n₀ = ((n - n₀ : ℕ) : ℤ) := by omega
    refine ⟨z ^ (n - n₀) * (u : A), ?_⟩
    change m (z ^ (n - n₀) * (u : A)) = Z ^ ((t : ℤ) - n₀) * D (m a)
    rw [hShift h, hn', zpow_natCast, map_mul, map_pow]
  · obtain ⟨a, u, h⟩ := Nat.find_spec hS
    refine ⟨a, u, ?_⟩
    have hZero := hShift (n := n₀) h
    simpa only [sub_self, zpow_zero, one_mul] using hZero

end Affine

section Local

variable {k A K : Type*} [Field k] [CommRing A] [IsLocalRing A] [Field K]
  [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]

private theorem derivation_uniformizer_product (D : Derivation k K K)
    {z u : K} (hz : z ≠ 0) (n : ℤ) :
    D (z ^ n * u) =
      z ^ (n - 1) * ((n : K) * u * D z + z * D u) := by
  have hn : z ^ n = z ^ (n - 1) * z := by
    rw [zpow_sub₀ hz]
    simp [hz]
  rw [D.leibniz, D.leibniz_zpow]
  conv_lhs => rw [hn]
  simp only [smul_eq_mul, zsmul_eq_mul]
  ring

omit [IsScalarTower k A K] in
/-- At a transverse divisor, differentiation drops the order of a
    nonzero-order term by one. The derivative coefficient is a unit in
    the local ring because the residue field has characteristic zero. -/
theorem transverse_derivation_uniformizer_term [CharZero k] (D : Derivation k K K)
    (hRegular : ∀ a : A, ∃ b : A, D (algebraMap A K a) = algebraMap A K b)
    {z : A} (hz₀ : algebraMap A K z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    {d : A} (hd : IsUnit d) (hD : D (algebraMap A K z) = algebraMap A K d)
    (u : Aˣ) {n : ℤ} (hn : n ≠ 0) :
    ∃ v : Aˣ, D ((algebraMap A K z) ^ n * algebraMap A K (u : A)) =
      (algebraMap A K z) ^ (n - 1) * algebraMap A K (v : A) := by
  let m := algebraMap A K
  obtain ⟨b, hb⟩ := hRegular (u : A)
  let c := (n : A) * (u : A) * d
  let e := z * b
  have hnUnit : IsUnit (n : A) := by
    rw [← map_intCast (algebraMap k A)]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map _
  have hc : IsUnit c := (hnUnit.mul u.isUnit).mul hd
  have he : e ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.maximalIdeal A).mul_mem_right b hz
  have hv : IsUnit (c + e) := by
    by_contra h
    have hsum : c + e ∈ IsLocalRing.maximalIdeal A := h
    have hcm := (IsLocalRing.maximalIdeal A).sub_mem hsum he
    rw [add_sub_cancel_right] at hcm
    exact hcm hc
  refine ⟨hv.unit, ?_⟩
  change D (m z ^ n * m (u : A)) = m z ^ (n - 1) * m (hv.unit : A)
  rw [hv.unit_spec, derivation_uniformizer_product D hz₀ n, hD, hb]
  simp only [c, e, map_add, map_mul, map_intCast]
  rfl

omit [IsLocalRing A] [Algebra k A] [IsScalarTower k A K] in
/-- At a tangent divisor, differentiation by a regular tangent
    derivation preserves divisibility by every power of the uniformizer. -/
theorem tangent_derivation_uniformizer_term (D : Derivation k K K)
    (hRegular : ∀ a : A, ∃ b : A, D (algebraMap A K a) = algebraMap A K b)
    {z : A} (hz₀ : algebraMap A K z ≠ 0) {d : A}
    (hD : D (algebraMap A K z) = algebraMap A K (z * d))
    (u : A) (n : ℤ) :
    ∃ v : A, D ((algebraMap A K z) ^ n * algebraMap A K u) =
      (algebraMap A K z) ^ n * algebraMap A K v := by
  let m := algebraMap A K
  obtain ⟨b, hb⟩ := hRegular u
  refine ⟨(n : A) * u * d + b, ?_⟩
  change D (m z ^ n * m u) = m z ^ n * m ((n : A) * u * d + b)
  rw [derivation_uniformizer_product D hz₀ n, hD, hb]
  simp only [map_add, map_mul, map_intCast]
  have hn : m z ^ (n - 1) * m z = m z ^ n := by
    change (algebraMap A K z) ^ (n - 1) * algebraMap A K z = (algebraMap A K z) ^ n
    rw [zpow_sub₀ hz₀, zpow_one, div_mul_cancel₀ _ hz₀]
  linear_combination hn * ((n : K) * m u * m d + m b)

end Local
end
end SaariVerification
