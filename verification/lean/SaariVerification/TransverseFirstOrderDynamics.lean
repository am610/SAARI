import SaariVerification.TransverseLinearDynamics

namespace SaariVerification

open scoped BigOperators

private theorem transverse_derivation_pole_step {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (j : ℤ) (hj : j < 0) (u : Aˣ) : ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A) := by
  have hzZero : algebraMap A F z ≠ 0 :=
    (map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A :=
    hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  exact scaled_transverse_derivation_uniformizer_term D hzZero hzM m hRegular hc hTransverse u (ne_of_lt hj)

set_option maxHeartbeats 2100000 in
/-- A first-order system with regular matrix coefficients loses one derivative
order from its source's pole bound whenever the derivation lowers negative
orders by that fixed amount. -/
theorem transverse_linear_first_order_solution_bound_of_pole_step {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (b : ℕ) (M : ι → ι → A) (p source : ι → F)
    (hEq : ∀ i, D (p i) = (∑ j, algebraMap A F (M i j) * p j) + source i)
    (hSource : ∀ i, algebraMap A F z ^ (b + (m + 1)) * source i ∈ (algebraMap A F).range) :
    ∀ i, algebraMap A F z ^ b * p i ∈ (algebraMap A F).range := by
  let f := algebraMap A F
  let Z := f z
  let ρ := IsLocalRing.residue A
  let e := m + 1
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  obtain ⟨N, a, ha, hPrim⟩ := discrete_valuation_scaled_family (F := F) hz p
  by_cases hN : N ≤ b
  · intro i
    have heq : Z ^ b * p i = Z ^ (b - N) * (Z ^ N * p i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]
    rw [heq]
    exact f.range.mul_mem ⟨z ^ (b - N), map_pow f z _⟩ ⟨a i, ha i⟩
  have hSmall : b < N := Nat.lt_of_not_ge hN
  have hPos : 0 < N := (Nat.zero_le b).trans_lt hSmall
  obtain ⟨i, hUi⟩ := (hPrim.resolve_left hPos.ne').2
  have hp : p i = Z ^ (-(N : ℤ)) * f (hUi.unit : A) := by
    rw [hUi.unit_spec, ha, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hZ), one_mul]
  have hExp : -(N : ℤ) < 0 := by omega
  obtain ⟨v, hv⟩ := hPoleStep _ hExp hUi.unit
  have hExponent : -(N : ℤ) - (m + 1 : ℕ) = -((N + e : ℕ) : ℤ) := by
    dsimp only [e]
    omega
  have hDer : f (v : A) = Z ^ (N + e) * D (p i) := by
    rw [hp, hv, hExponent, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hZ,
      add_neg_cancel, zpow_zero, one_mul]
  obtain ⟨r, hr⟩ := hSource i
  have hSourceLift : f r = Z ^ (b + e) * source i := hr
  have hPower : Z ^ (N + e) = Z ^ (N - b) * Z ^ (b + e) := by
    rw [← pow_add]
    congr 1
    dsimp only [e]
    omega
  have hId : (v : A) = z ^ e * (∑ j, M i j * a j) + z ^ (N - b) * r := by
    apply hf
    calc
      _ = Z ^ (N + e) * D (p i) := hDer
      _ = Z ^ e * (∑ j, f (M i j) * (Z ^ N * p j)) +
          Z ^ (N - b) * (Z ^ (b + e) * source i) := by
        rw [hEq, mul_add]
        congr 1
        · rw [pow_add, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        · rw [hPower, mul_assoc]
      _ = _ := by
        have hA (j : ι) : f (a j) = Z ^ N * p j := ha j
        simp only [map_add, map_mul, map_pow, map_sum, hA, hSourceLift, Z]
  have hRes := congrArg ρ hId
  have he : e ≠ 0 := by dsimp only [e]; omega
  simp only [map_add, map_mul, map_pow, hzρ, zero_pow he,
    zero_pow (Nat.sub_ne_zero_of_lt hSmall), zero_mul, add_zero] at hRes
  exact False.elim ((IsLocalRing.residue_ne_zero_iff_isUnit (v : A)).mpr v.isUnit hRes)

/-- At a transverse place a first-order system with regular matrix
coefficients loses one derivative order from the bound on its source. -/
theorem transverse_linear_first_order_solution_bound {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (b : ℕ) (M : ι → ι → A) (p source : ι → F)
    (hEq : ∀ i, D (p i) = (∑ j, algebraMap A F (M i j) * p j) + source i)
    (hSource : ∀ i, algebraMap A F z ^ (b + (m + 1)) * source i ∈ (algebraMap A F).range) :
    ∀ i, algebraMap A F z ^ b * p i ∈ (algebraMap A F).range :=
  transverse_linear_first_order_solution_bound_of_pole_step D hz m (transverse_derivation_pole_step D hz m hRegular hc hTransverse)
    b M p source hEq hSource

set_option maxHeartbeats 2500000 in
/-- For a position-velocity system with the specified derivative order at
poles, a pole in the acceleration source leaves the position regular and
bounds the velocity pole by at most one derivative order. -/
theorem transverse_position_velocity_solution_bound_of_pole_step {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (b : ℕ) (hb : b ≤ m + 1) (PP PV VP VV : ι → ι → A)
    (p v sourceP sourceV : ι → F)
    (hEqP : ∀ i, D (p i) = (∑ j, algebraMap A F (PP i j) * p j) +
      ((∑ j, algebraMap A F (PV i j) * v j) + sourceP i))
    (hEqV : ∀ i, D (v i) = (∑ j, algebraMap A F (VP i j) * p j) +
      ((∑ j, algebraMap A F (VV i j) * v j) + sourceV i))
    (hP : ∀ i, sourceP i ∈ (algebraMap A F).range)
    (hV : ∀ i, algebraMap A F z ^ (b + (m + 1)) * sourceV i ∈ (algebraMap A F).range) :
    (∀ i, p i ∈ (algebraMap A F).range) ∧
      ∀ i, algebraMap A F z ^ b * v i ∈ (algebraMap A F).range := by
  let f := algebraMap A F
  let Z := f z
  let e := m + 1
  let M : (ι ⊕ ι) → (ι ⊕ ι) → A :=
    Sum.elim (fun i => Sum.elim (PP i) (PV i)) (fun i => Sum.elim (VP i) (VV i))
  let w : (ι ⊕ ι) → F := Sum.elim p v
  let source : (ι ⊕ ι) → F := Sum.elim sourceP sourceV
  have hEq (i : ι ⊕ ι) : D (w i) = (∑ j, f (M i j) * w j) + source i := by
    cases i with
    | inl i =>
      rw [Fintype.sum_sum_type]
      exact (hEqP i).trans (add_assoc _ _ _).symm
    | inr i =>
      rw [Fintype.sum_sum_type]
      exact (hEqV i).trans (add_assoc _ _ _).symm
  have hSrc (i : ι ⊕ ι) : Z ^ (b + e) * source i ∈ f.range := by
    cases i with
    | inl i => exact f.range.mul_mem ⟨z ^ (b + e), map_pow f z _⟩ (hP i)
    | inr i => exact hV i
  have hW := transverse_linear_first_order_solution_bound_of_pole_step D hz m hPoleStep b M w source hEq hSrc
  have hVel (i : ι) : Z ^ b * v i ∈ f.range := hW (.inr i)
  let sourceP' (i : ι) := (∑ j, f (PV i j) * v j) + sourceP i
  have hSrcP (i : ι) : Z ^ (0 + e) * sourceP' i ∈ f.range := by
    dsimp only [sourceP']
    rw [zero_add, mul_add, Finset.mul_sum]
    apply f.range.add_mem
    · apply f.range.sum_mem
      intro j _
      rw [← mul_assoc, mul_comm (Z ^ e), mul_assoc, show Z ^ e = Z ^ (e - b) * Z ^ b by
        rw [← pow_add, Nat.sub_add_cancel hb], mul_assoc]
      exact f.range.mul_mem ⟨PV i j, rfl⟩
        (f.range.mul_mem ⟨z ^ (e - b), map_pow f z _⟩ (hVel j))
    · exact f.range.mul_mem ⟨z ^ e, map_pow f z _⟩ (hP i)
  have hPos := transverse_linear_first_order_solution_bound_of_pole_step D hz m hPoleStep 0 PP p sourceP'
    hEqP hSrcP
  exact ⟨fun i => by simpa only [pow_zero, one_mul] using hPos i, hVel⟩

/-- For a position-velocity system, a pole in the acceleration source
does not produce a pole in the position. At most one derivative order
of pole may remain in the velocity. -/
theorem transverse_position_velocity_solution_bound {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (b : ℕ) (hb : b ≤ m + 1) (PP PV VP VV : ι → ι → A)
    (p v sourceP sourceV : ι → F)
    (hEqP : ∀ i, D (p i) = (∑ j, algebraMap A F (PP i j) * p j) +
      ((∑ j, algebraMap A F (PV i j) * v j) + sourceP i))
    (hEqV : ∀ i, D (v i) = (∑ j, algebraMap A F (VP i j) * p j) +
      ((∑ j, algebraMap A F (VV i j) * v j) + sourceV i))
    (hP : ∀ i, sourceP i ∈ (algebraMap A F).range)
    (hV : ∀ i, algebraMap A F z ^ (b + (m + 1)) * sourceV i ∈ (algebraMap A F).range) :
    (∀ i, p i ∈ (algebraMap A F).range) ∧
      ∀ i, algebraMap A F z ^ b * v i ∈ (algebraMap A F).range :=
  transverse_position_velocity_solution_bound_of_pole_step D hz m (transverse_derivation_pole_step D hz m hRegular hc hTransverse)
    b hb PP PV VP VV p v sourceP sourceV hEqP hEqV hP hV

/-- Under the derivative order rule at poles, a coefficient recurrence stays
regular up to the exterior acceleration degree. At that degree the
twice-derivative force bound keeps the positions regular. -/
theorem transverse_position_velocity_recurrence_of_pole_step {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Aˣ, ∃ v : Aˣ,
      D ((algebraMap A F z) ^ j * algebraMap A F (u : A)) =
        (algebraMap A F z) ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A))
    (N : ℕ) (p v : ℕ → ι → F) (exterior : ι → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * exterior i ∈ (algebraMap A F).range)
    (hP₀ : ∀ i, p 0 i ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, v 0 i ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (p 0 i) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (v 0 i) ∈ (algebraMap A F).range)
    (hRecurrence : ∀ n, 0 < n → n ≤ N →
      (∀ j, j < n → ∀ i, p j i ∈ (algebraMap A F).range ∧ v j i ∈ (algebraMap A F).range ∧
        D (p j i) ∈ (algebraMap A F).range ∧ D (v j i) ∈ (algebraMap A F).range) →
      ∃ (PP PV VP VV : ι → ι → A) (gP gV : ι → A),
        (∀ i, D (p n i) = (∑ j, algebraMap A F (PP i j) * p n j) +
          ((∑ j, algebraMap A F (PV i j) * v n j) + algebraMap A F (gP i))) ∧
        ∀ i, D (v n i) = (∑ j, algebraMap A F (VP i j) * p n j) +
          ((∑ j, algebraMap A F (VV i j) * v n j) +
            (algebraMap A F (gV i) + if n = N then exterior i else 0))) :
    ∀ n, n ≤ N → ∀ i, p n i ∈ (algebraMap A F).range ∧
      (n < N → v n i ∈ (algebraMap A F).range ∧
        D (p n i) ∈ (algebraMap A F).range ∧ D (v n i) ∈ (algebraMap A F).range) := by
  let f := algebraMap A F
  let Z := f z
  let e := m + 1
  have hSum (M : ι → A) (a : ι → F) (ha : ∀ j, a j ∈ f.range) :
      (∑ j, f (M j) * a j) ∈ f.range :=
    f.range.sum_mem (fun j _ => f.range.mul_mem ⟨M j, rfl⟩ (ha j))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h₀ : n = 0
    · subst n
      exact fun i => ⟨hP₀ i, fun _ => ⟨hV₀ i, hDP₀ i, hDV₀ i⟩⟩
    have hLower (j : ℕ) (hj : j < n) (i : ι) :
        p j i ∈ f.range ∧ v j i ∈ f.range ∧ D (p j i) ∈ f.range ∧ D (v j i) ∈ f.range := by
      obtain ⟨hP, hRest⟩ := ih j hj (hj.le.trans hn) i
      exact ⟨hP, hRest (hj.trans_le hn)⟩
    obtain ⟨PP, PV, VP, VV, gP, gV, hEqP, hEqV⟩ :=
      hRecurrence n (Nat.pos_of_ne_zero h₀) hn hLower
    let b := if n < N then 0 else e
    let sourceV (i : ι) := f (gV i) + if n = N then exterior i else 0
    have hbe : b ≤ e := by dsimp only [b]; split_ifs <;> omega
    have hSrc (i : ι) : Z ^ (b + e) * sourceV i ∈ f.range := by
      have hZ : Z ^ (b + e) ∈ f.range := ⟨z ^ (b + e), map_pow f z _⟩
      dsimp only [sourceV]
      rw [mul_add]
      apply f.range.add_mem (f.range.mul_mem hZ ⟨gV i, rfl⟩)
      by_cases heq : n = N
      · have hNL : ¬n < N := heq ▸ Nat.lt_irrefl _
        simpa only [heq, if_true, b, if_neg hNL, ← two_mul] using hExterior i
      · rw [if_neg heq, mul_zero]
        exact f.range.zero_mem
    obtain ⟨hP, hVB⟩ := transverse_position_velocity_solution_bound_of_pole_step D hz m hPoleStep b hbe
      PP PV VP VV (p n) (v n) (fun i => f (gP i)) sourceV hEqP hEqV (fun i => ⟨gP i, rfl⟩) hSrc
    intro i
    refine ⟨hP i, fun hLt => ?_⟩
    have hV (j : ι) : v n j ∈ f.range := by
      simpa only [b, if_pos hLt, pow_zero, one_mul] using hVB j
    have hDP : D (p n i) ∈ f.range := by
      rw [hEqP]
      exact f.range.add_mem (hSum (PP i) _ hP)
        (f.range.add_mem (hSum (PV i) _ hV) ⟨gP i, rfl⟩)
    have hDV : D (v n i) ∈ f.range := by
      rw [hEqV, if_neg (Nat.ne_of_lt hLt), add_zero]
      exact f.range.add_mem (hSum (VP i) _ hP)
        (f.range.add_mem (hSum (VV i) _ hV) ⟨gV i, rfl⟩)
    exact ⟨hV i, hDP, hDV⟩

/-- A transverse coefficient recurrence stays regular through every
degree before the exterior acceleration enters. At the exterior degree
the positions remain regular under the twice-derivative force bound. -/
theorem transverse_position_velocity_recurrence {k A F ι : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F] [Fintype ι]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (N : ℕ) (p v : ℕ → ι → F) (exterior : ι → F)
    (hExterior : ∀ i, algebraMap A F z ^ (2 * (m + 1)) * exterior i ∈ (algebraMap A F).range)
    (hP₀ : ∀ i, p 0 i ∈ (algebraMap A F).range)
    (hV₀ : ∀ i, v 0 i ∈ (algebraMap A F).range)
    (hDP₀ : ∀ i, D (p 0 i) ∈ (algebraMap A F).range)
    (hDV₀ : ∀ i, D (v 0 i) ∈ (algebraMap A F).range)
    (hRecurrence : ∀ n, 0 < n → n ≤ N →
      (∀ j, j < n → ∀ i, p j i ∈ (algebraMap A F).range ∧ v j i ∈ (algebraMap A F).range ∧
        D (p j i) ∈ (algebraMap A F).range ∧ D (v j i) ∈ (algebraMap A F).range) →
      ∃ (PP PV VP VV : ι → ι → A) (gP gV : ι → A),
        (∀ i, D (p n i) = (∑ j, algebraMap A F (PP i j) * p n j) +
          ((∑ j, algebraMap A F (PV i j) * v n j) + algebraMap A F (gP i))) ∧
        ∀ i, D (v n i) = (∑ j, algebraMap A F (VP i j) * p n j) +
          ((∑ j, algebraMap A F (VV i j) * v n j) +
            (algebraMap A F (gV i) + if n = N then exterior i else 0))) :
    ∀ n, n ≤ N → ∀ i, p n i ∈ (algebraMap A F).range ∧
      (n < N → v n i ∈ (algebraMap A F).range ∧
        D (p n i) ∈ (algebraMap A F).range ∧ D (v n i) ∈ (algebraMap A F).range) :=
  transverse_position_velocity_recurrence_of_pole_step D hz m (transverse_derivation_pole_step D hz m hRegular hc hTransverse)
    N p v exterior hExterior hP₀ hV₀ hDP₀ hDV₀ hRecurrence

end SaariVerification
