import SaariVerification.LocalDerivation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
Regularity of solutions to linear second-order equations at a finite
transverse place, even with a pole in the inhomogeneous force.
-/
namespace SaariVerification

open scoped BigOperators

/-- If the regularized derivative is transverse, physical differentiation
    decreases a nonzero order by exactly the scaling exponent plus one. -/
theorem scaled_transverse_derivation_uniformizer_term {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Field F]
    [Algebra k A] [Algebra k F] [Algebra A F]
    (D : Derivation k F F) {z : A} (hzF : algebraMap A F z ≠ 0)
    (hz : z ∈ IsLocalRing.maximalIdeal A) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (u : Aˣ) {n : ℤ} (hn : n ≠ 0) :
    ∃ v : Aˣ, D (algebraMap A F z ^ n * algebraMap A F (u : A)) =
      algebraMap A F z ^ (n - (m + 1 : ℕ)) * algebraMap A F (v : A) := by
  let f := algebraMap A F
  let Z := f z
  let Δ : Derivation k F F := Z ^ m • D
  have hReg (a : A) : ∃ b : A, Δ (f a) = f b := by
    obtain ⟨b, hb⟩ := hRegular a
    exact ⟨b, hb.symm⟩
  have hDz : Δ Z = f c := hTransverse
  obtain ⟨v, hv⟩ := transverse_derivation_uniformizer_term Δ hReg hzF hz hc hDz u hn
  refine ⟨v, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m hzF)
  change Δ (Z ^ n * f (u : A)) = Z ^ m * (Z ^ (n - (m + 1 : ℕ)) * f (v : A))
  rw [hv, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hzF]
  congr 2
  omega

set_option maxHeartbeats 2100000 in
/-- A finite family admits a common uniformizer denominator. If a
positive exponent is needed, one scaled element is a unit. -/
theorem discrete_valuation_scaled_family {A F ι : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    {z : A} (hz : Irreducible z) (p : ι → F) :
    ∃ (N : ℕ) (a : ι → A), (∀ i, algebraMap A F (a i) = algebraMap A F z ^ N * p i) ∧
      (N = 0 ∨ N ≠ 0 ∧ ∃ i, IsUnit (a i)) := by
  classical
  let f := algebraMap A F
  let Z := f z
  have hZ : Z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hClear (i : ι) : ∃ n : ℕ, Z ^ n * p i ∈ f.range := by
    obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (A := A) (p i)
    have hb₀ := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb₀ hz
    have hm : f b = f (u : A) * Z ^ n := by rw [hu, map_mul, map_pow]
    refine ⟨n, a * (↑u⁻¹ : A), ?_⟩
    change f (a * (↑u⁻¹ : A)) = Z ^ n * p i
    rw [← he, hm, map_mul, map_units_inv]
    calc
      _ = (Z ^ n * (Z ^ n)⁻¹) * (f a * (f (u : A))⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero n hZ), one_mul]
      _ = _ := by rw [div_eq_mul_inv, mul_inv_rev]; ring
  let P (n : ℕ) : Prop := ∀ i, Z ^ n * p i ∈ f.range
  have hExists : ∃ n, P n := by
    choose n hn using hClear
    let N := Finset.univ.sup n
    refine ⟨N, fun i => ?_⟩
    have hN : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have heq : Z ^ N * p i = Z ^ (N - n i) * (Z ^ n i * p i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]
    rw [heq]
    exact f.range.mul_mem ⟨z ^ (N - n i), map_pow f z _⟩ (hn i)
  let N := Nat.find hExists
  have hPN : P N := Nat.find_spec hExists
  choose a ha using hPN
  by_cases hN : N = 0
  · exact ⟨N, a, ha, Or.inl hN⟩
  have hUnit : ∃ i, IsUnit (a i) := by
    by_contra! hNo
    obtain ⟨n, hSucc⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hP : P n := by
      intro j
      have hLift : a j ∈ IsLocalRing.maximalIdeal A := hNo j
      rw [hz.maximalIdeal_eq, Ideal.mem_span_singleton] at hLift
      obtain ⟨b, hb⟩ := hLift
      refine ⟨b, ?_⟩
      apply mul_left_cancel₀ hZ
      calc
        Z * f b = f (a j) := by rw [hb, map_mul]
        _ = Z * (Z ^ n * p j) := by rw [ha, hSucc, pow_succ', mul_assoc]
    have hMin : N ≤ n := Nat.find_min' hExists hP
    omega
  exact ⟨N, a, ha, Or.inr ⟨hN, hUnit⟩⟩

set_option maxHeartbeats 2900000 in
/-- At a transverse place, a finite system of linear second-order equations
    with regular coefficients has only regular function-field solutions if
    the force has pole order at most twice the derivative's order drop. -/
theorem transverse_linear_second_order_solution_regular {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (M : ι → ι → A) (p source : ι → F)
    (hEq : ∀ i, D (D (p i)) = (∑ j, algebraMap A F (M i j) * p j) + source i)
    (hSource : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * source i ∈ (algebraMap A F).range) :
    ∀ i, p i ∈ (algebraMap A F).range := by
  classical
  let f := algebraMap A F
  let Z := f z
  let ρ := IsLocalRing.residue A
  let e := m + 1
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  obtain ⟨N, a, ha, hPrim⟩ := discrete_valuation_scaled_family (F := F) hz p
  rcases hPrim with hN | ⟨hN, i, hUi⟩
  · intro i
    exact ⟨a i, by simpa only [hN, pow_zero, one_mul] using ha i⟩
  have hp : p i = Z ^ (-(N : ℤ)) * f (hUi.unit : A) := by
    rw [hUi.unit_spec, ha, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hZ), one_mul]
  have hN₁ : -(N : ℤ) ≠ 0 := by omega
  have hN₂ : -(N : ℤ) - (m + 1 : ℕ) ≠ 0 := by omega
  obtain ⟨u, hu⟩ := scaled_transverse_derivation_uniformizer_term D hZ hzM m hRegular hc hTransverse
    hUi.unit hN₁
  obtain ⟨v, hv⟩ := scaled_transverse_derivation_uniformizer_term D hZ hzM m hRegular hc hTransverse u hN₂
  have hExponent : -(N : ℤ) - (m + 1 : ℕ) - (m + 1 : ℕ) = -((N + 2 * e : ℕ) : ℤ) := by
    dsimp only [e]
    omega
  have hAccel : f (v : A) = Z ^ (N + 2 * e) * D (D (p i)) := by
    rw [hp, hu, hv, hExponent, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hZ,
      add_neg_cancel, zpow_zero, one_mul]
  obtain ⟨b, hb⟩ := hSource i
  have hSourceLift : f b = Z ^ (2 * e) * source i := hb
  have hId : (v : A) = z ^ (2 * e) * (∑ j, M i j * a j) + z ^ N * b := by
    apply hf
    calc
      _ = Z ^ (N + 2 * e) * D (D (p i)) := hAccel
      _ = Z ^ (2 * e) * (∑ j, f (M i j) * (Z ^ N * p j)) + Z ^ N * (Z ^ (2 * e) * source i) := by
        rw [hEq, pow_add, mul_add, ← mul_assoc (Z ^ N) (Z ^ (2 * e)) (source i)]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        have hA (j : ι) : f (a j) = Z ^ N * p j := ha j
        simp only [map_add, map_mul, map_pow, map_sum, hA, hSourceLift, Z]
  have hRes := congrArg ρ hId
  have he : 2 * e ≠ 0 := by dsimp only [e]; omega
  simp only [map_add, map_mul, map_pow, hzρ, zero_pow he, zero_pow hN, zero_mul, add_zero] at hRes
  exact False.elim ((IsLocalRing.residue_ne_zero_iff_isUnit (v : A)).mpr v.isUnit hRes)

end SaariVerification
