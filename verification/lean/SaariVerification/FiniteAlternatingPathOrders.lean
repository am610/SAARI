import SaariVerification.FiniteAlternatingPathCritical

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3200000 in
/-- A regular sum of the three path reciprocals requires either three
maximal length orders or two maximal orders with opposite signed leads. -/
theorem alternating_path_maximal_orders {A F : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (s : ℕ) (hs : 0 < s) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ)
    (hMax : ∀ i, n i ≤ s) (hAttained : ∃ i, n i = s)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.range) :
    let β (i : Fin 3) := IsLocalRing.residue A (u i : A)
    (n 0 = s ∧ n 1 = s ∧ n 2 = s ∧ (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0) ∨
    (n 0 = s ∧ n 1 = s ∧ n 2 < s ∧ β 1 = -β 0) ∨
    (n 0 < s ∧ n 1 = s ∧ n 2 = s ∧ β 2 = -β 1) ∨
    (n 0 = s ∧ n 1 < s ∧ n 2 = s ∧ β 2 = -β 0) := by
  intro β
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have he := residue_reciprocal_sum_at_max_order f hf hz.ne_zero hzR n u s hs hMax hPotential
  have hSum : (if n 0 = s then (β 0)⁻¹ else 0) + (if n 1 = s then (β 1)⁻¹ else 0) +
      (if n 2 = s then (β 2)⁻¹ else 0) = 0 := by
    simpa only [Fin.sum_univ_three, add_assoc] using he
  have hNZ (i : Fin 3) : (β i)⁻¹ ≠ 0 :=
    inv_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit)
  have hOpp (a b : Fin 3) (h : (β a)⁻¹ + (β b)⁻¹ = 0) : β b = -β a := by
    apply inv_injective
    rw [inv_neg]
    exact eq_neg_of_add_eq_zero_right h
  by_cases h₀ : n 0 = s <;> by_cases h₁ : n 1 = s <;> by_cases h₂ : n 2 = s
  all_goals simp only [h₀, h₁, h₂, if_true, if_false, zero_add, add_zero] at hSum
  · exact Or.inl ⟨h₀, h₁, h₂, hSum⟩
  · exact Or.inr (Or.inl ⟨h₀, h₁, lt_of_le_of_ne (hMax 2) h₂, hOpp 0 1 hSum⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h₀, lt_of_le_of_ne (hMax 1) h₁, h₂, hOpp 0 2 hSum⟩))
  · exact (hNZ 0 hSum).elim
  · exact Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne (hMax 0) h₀, h₁, h₂, hOpp 1 2 hSum⟩))
  · exact (hNZ 1 hSum).elim
  · exact (hNZ 2 hSum).elim
  · obtain ⟨i, hi⟩ := hAttained
    fin_cases i
    · exact (h₀ hi).elim
    · exact (h₁ hi).elim
    · exact (h₂ hi).elim

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 9200000 in
/-- For any signed length orders on a horizontal path chart, the time
order strictly exceeds the largest inverse-cube force order. All six
relative coordinate residues are therefore affine. -/
theorem finite_alternating_path_large_residues_affine {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (hMax : ∀ i, n i ≤ s) (hAttained : ∃ i, n i = s)
    (x y extX extY : Fin 3 → A)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.toRingHom.range)
    (hForceX : ∀ i, Dtime (Dtime (f (x i))) =
      alternatingPathRelativeForce (f ∘ x) (fun i => (f (z ^ n i * (u i : A)))⁻¹ ^ 3) i + f (extX i))
    (hForceY : ∀ i, Dtime (Dtime (f (y i))) =
      alternatingPathRelativeForce (f ∘ y) (fun i => (f (z ^ n i * (u i : A)))⁻¹ ^ 3) i + f (extY i)) :
    let ρ := IsLocalRing.residue A
    ρ (x 0) = 0 → ρ (y 1) = 0 → ρ (x 2) = 0 →
    ρ (y 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    3 * s < 2 * m ∧ ∀ i, d (d (ρ (x i))) = 0 ∧ d (d (ρ (y i))) = 0 := by
  intro ρ hx₀ hy₁ hx₂ hp hh hq
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  let v := alternatingPathScaledWeight z s n u
  let force (d ext : Fin 3 → A) (i : Fin 3) :=
    alternatingPathRelativeForce d v i + z ^ (3 * s) * ext i
  have hScaleX := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax x extX hForceX
  have hScaleY := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax y extY hForceY
  have hCase := alternating_path_maximal_orders f.toRingHom hf hz s hs n u hMax hAttained hPotential
  have hAtEnd : n 0 = s ∨ n 2 = s := by
    rcases hCase with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h.2.2.1
    · exact Or.inl h.1
  have hEnds (h : n 1 ≠ s) : n 0 = s ∧ n 2 = s ∧ β 2 = -β 0 := by
    rcases hCase with he | he | he | he
    · exact (h he.2.1).elim
    · exact (h he.2.1).elim
    · exact (h he.2.1).elim
    · exact ⟨he.1, he.2.2.1, he.2.2.2⟩
  have hRes (i : Fin 3) (hi : n i = s) : ρ (v i) = (β i)⁻¹ ^ 3 := by
    change ρ (z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3) = _
    rw [hi, Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv]
  have hExt (a : A) : ρ (z ^ (3 * s) * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  let p := ρ (y 0)
  let h := ρ (x 1)
  let q := ρ (y 2)
  have hLeft : ρ (force y extY 0) = -2 * p * ρ (v 0) := by
    change ρ (-2 * y 0 * v 0 - y 1 * v 1 + z ^ (3 * s) * extY 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, hy₁, hExt, zero_mul, sub_zero, add_zero]
    rfl
  have hMiddle : ρ (force y extY 1) = -p * ρ (v 0) + q * ρ (v 2) := by
    change ρ (-y 0 * v 0 - 2 * y 1 * v 1 + y 2 * v 2 + z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, hy₁, hExt, mul_zero, zero_mul, sub_zero, add_zero]
    rfl
  have hRight : ρ (force y extY 2) = -2 * q * ρ (v 2) := by
    change ρ (y 1 * v 1 - 2 * y 2 * v 2 + z ^ (3 * s) * extY 2) = _
    simp only [map_add, map_sub, map_mul, map_ofNat, hy₁, hExt, zero_mul, zero_sub, add_zero]
    ring
  have hEndSmall : ρ (force x extX 0) = -h * ρ (v 1) := by
    change ρ (-2 * x 0 * v 0 - x 1 * v 1 + z ^ (3 * s) * extX 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, hx₀, hExt, mul_zero, zero_mul, neg_zero,
      zero_sub, add_zero, neg_mul]
    rfl
  have hTwo : (2 : K) ≠ 0 := by norm_num
  have hLower : 3 * s ≤ 2 * m := by
    have hlift (i : Fin 3) (he : ρ (force y extY i) ≠ 0) : 3 * s ≤ 2 * m := by
      have h := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz m hD
        (y i) (force y extY i) 0 (3 * s) (by simpa only [pow_zero, one_mul] using hScaleY i) he
      simpa only [zero_add] using h
    rcases hAtEnd with he | he
    · apply hlift 0
      rw [hLeft, hRes 0 he]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hTwo) hp) (pow_ne_zero _ (inv_ne_zero (hβ 0)))
    · apply hlift 2
      rw [hRight, hRes 2 he]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hTwo) hq) (pow_ne_zero _ (inv_ne_zero (hβ 2)))
  have hStrict : 3 * s < 2 * m := by
    apply lt_of_le_of_ne hLower
    intro he
    have hLead (a ext : Fin 3 → A) (hs : ∀ i, f (force a ext i) =
        f z ^ (3 * s) * Dtime (Dtime (f (a i)))) (i : Fin 3) : d (d (ρ (a i))) = ρ (force a ext i) := by
      have h := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
        (a i) (force a ext i) 0 (3 * s) 0 (by omega) (by simpa only [pow_zero, one_mul] using hs i)
      rw [hd, hd, h, pow_zero, one_mul]
    by_cases hm : n 1 = s
    · have hEq := hLead x extX hScaleX 0
      rw [hx₀, map_zero, map_zero, hEndSmall, hRes 1 hm] at hEq
      exact (mul_ne_zero (neg_ne_zero.mpr hh) (pow_ne_zero _ (inv_ne_zero (hβ 1)))) hEq.symm
    · obtain ⟨hl, hr, hOpp⟩ := hEnds hm
      have hvOpp : ρ (v 2) = -((β 0)⁻¹ ^ 3) := by
        rw [hRes 2 hr, hOpp, inv_neg]
        ring
      have h := hLead y extY hScaleY 1
      rw [hy₁, map_zero, map_zero, hMiddle, hRes 0 hl, hvOpp] at h
      have hSum : (p + q) * (β 0)⁻¹ ^ 3 = 0 := by linear_combination h
      have hOppLarge : q = -p := eq_neg_of_add_eq_zero_right
        ((mul_eq_zero.mp hSum).resolve_right (pow_ne_zero 3 (inv_ne_zero (hβ 0))))
      have hP : d (d p) = -2 * p * (β 0)⁻¹ ^ 3 := (hLead y extY hScaleY 0).trans
        (hLeft.trans (by rw [hRes 0 hl]))
      have hQ : d (d q) = -2 * q * (-((β 0)⁻¹ ^ 3)) := (hLead y extY hScaleY 2).trans
        (hRight.trans (by rw [hvOpp]))
      rw [hOppLarge, map_neg, map_neg, hP] at hQ
      have hBad : 4 * p * (β 0)⁻¹ ^ 3 = 0 := by linear_combination hQ
      exact (mul_ne_zero (mul_ne_zero (by norm_num) hp) (pow_ne_zero 3 (inv_ne_zero (hβ 0)))) hBad
  have hAffine (a ext : Fin 3 → A) (he : ∀ i,
      f (force a ext i) = f z ^ (3 * s) * Dtime (Dtime (f (a i)))) (i : Fin 3) :
      d (d (ρ (a i))) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      (a i) (force a ext i) 0 (3 * s) (by omega) (by simpa only [pow_zero, one_mul] using he i)
  exact ⟨hStrict, fun i => ⟨hAffine x extX hScaleX i, hAffine y extY hScaleY i⟩⟩

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 10000000 in
/-- When the first end and the middle have maximal order, the time order
lies strictly above the adjacent critical bound. The potential also fixes
the first nonzero coefficient of their divided square difference. -/
theorem finite_alternating_path_adjacent_maximum_order {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y extX extY : Fin 3 → A) (a b : A)
    (hXA : x 0 = z ^ (2 * s) * a) (hYB : y 1 = z ^ (2 * s) * b)
    (hASq : y 0 * a = (u 0 : A) ^ 2) (hBSq : x 1 * b = (u 1 : A) ^ 2) :
    let n : Fin 3 → ℕ := ![s, s, t]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = alternatingPathRelativeForce (f ∘ x)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = alternatingPathRelativeForce (f ∘ y)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    ρ (x 2) = 0 → ρ (y 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    5 * s < 2 * m ∧ ∃ correction : Aˣ,
      (u 0 : A) ^ 2 - (u 1 : A) ^ 2 = z ^ (s - t) * (correction : A) ∧
      ρ (correction : A) = 2 * ρ (u 0 : A) ^ 3 / ρ (u 2 : A) := by
  intro n r hPotential hForceX hForceY ρ hx₂ hp hh hq
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hs : 0 < s := ht.trans hst
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hMax (i : Fin 3) : n i ≤ s := by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hst.le
  have hAttained : ∃ i, n i = s := ⟨0, rfl⟩
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hCase := alternating_path_maximal_orders f.toRingHom hf hz s hs n u hMax hAttained hPotential
  have hOpp : β 1 = -β 0 := by
    rcases hCase with he | he | he | he
    · exact (hst.ne he.2.2.1).elim
    · exact he.2.2.2
    · exact (lt_irrefl s he.1).elim
    · exact (lt_irrefl s he.2.1).elim
  have hSmallZero (z₀ : A) : ρ (z ^ (2 * s) * z₀) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 2 * s ≠ 0), zero_mul]
  have hx₀ : ρ (x 0) = 0 := by rw [hXA, hSmallZero]
  have hy₁ : ρ (y 1) = 0 := by rw [hYB, hSmallZero]
  obtain ⟨_, hAff⟩ := finite_alternating_path_large_residues_affine f hf Dtime D d hd hz hDz m s hs
    hD n u hMax hAttained x y extX extY hPotential hForceX hForceY hx₀ hy₁ hx₂ hp hh hq
  let p := ρ (y 0)
  let h := ρ (x 1)
  let v := alternatingPathScaledWeight z s n u
  let cA := alternatingPathRelativeForce x v 0 + z ^ (3 * s) * extX 0
  let cB := alternatingPathRelativeForce y v 1 + z ^ (3 * s) * extY 1
  have hV (i : Fin 3) (he : n i = s) : ρ (v i) = (β i)⁻¹ ^ 3 := by
    change ρ (z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3) = _
    rw [he, Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv]
  have hV₂ : ρ (v 2) = 0 := by
    change ρ (z ^ (3 * (s - t)) * (↑(u 2)⁻¹ : A) ^ 3) = _
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 3 * (s - t) ≠ 0), zero_mul]
  have hDelay (a : A) : ρ (z ^ (3 * s) * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  have hResA : ρ cA = h * (β 0)⁻¹ ^ 3 := by
    change ρ (-2 * x 0 * v 0 - x 1 * v 1 + z ^ (3 * s) * extX 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, hx₀, hDelay, zero_mul, mul_zero, add_zero,
      zero_sub, ← neg_mul, hV 1 rfl, hOpp, inv_neg]
    ring
  have hResB : ρ cB = -p * (β 0)⁻¹ ^ 3 := by
    change ρ (-y 0 * v 0 - 2 * y 1 * v 1 + y 2 * v 2 + z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, hy₁, hV₂, hDelay, zero_mul, mul_zero, add_zero,
      sub_zero, hV 0 rfl]
    rfl
  have hAccelA := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax x extX hForceX 0
  have hAccelB := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax y extY hForceY 1
  have hSmallA : f cA = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f a)) := by
    change f cA = f z ^ (3 * s) * Dtime (Dtime (f (x 0))) at hAccelA
    rw [hXA, map_mul, map_pow] at hAccelA
    exact hAccelA
  have hSmallB : f cB = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f b)) := by
    change f cB = f z ^ (3 * s) * Dtime (Dtime (f (y 1))) at hAccelB
    rw [hYB, map_mul, map_pow] at hAccelB
    exact hAccelB
  have hLower := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz m hD
    a cA (2 * s) (3 * s) hSmallA (hResA.trans_ne (mul_ne_zero hh (pow_ne_zero 3 (inv_ne_zero (hβ 0)))))
  have hStrict : 5 * s < 2 * m := by
    have hLe : 5 * s ≤ 2 * m := by omega
    apply lt_of_le_of_ne hLe
    intro he
    have hCrit (a c : A) (hA : f c = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f a))) :
        d (d (ρ a)) = ρ c := by
      have he' := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD a c
        (2 * s) (3 * s) 0 (by omega) hA
      rw [hd, hd, he', pow_zero, one_mul]
    have ha : ρ a = (β 0) ^ 2 / p := by
      apply (eq_div_iff hp).mpr
      rw [mul_comm]
      simpa only [map_mul, map_pow] using congrArg ρ hASq
    have hb : ρ b = (β 0) ^ 2 / h := by
      apply (eq_div_iff hh).mpr
      rw [mul_comm, ← neg_sq (β 0), ← hOpp]
      simpa only [map_mul, map_pow] using congrArg ρ hBSq
    have hA := (hCrit _ _ hSmallA).trans hResA
    have hB := (hCrit _ _ hSmallB).trans hResB
    rw [ha] at hA
    rw [hb] at hB
    exact adjacent_tangential_critical_exclusion d p h (β 0) hp hh (hβ 0)
      (hAff 0).2 (hAff 1).1 (by simpa only [div_eq_mul_inv, inv_pow] using hA)
      (by simpa only [div_eq_mul_inv, inv_pow, neg_mul] using hB)
  refine ⟨hStrict, ?_⟩
  exact triangle_divided_square_difference f.toRingHom hf hz s t ht hst (u 0) (u 1) (u 2) hOpp
    (by simpa only [Fin.sum_univ_three, add_assoc] using hPotential)

set_option maxHeartbeats 7800000 in
/-- When the two ends are maximal and the middle is smaller, the middle
force bounds the time order and the potential fixes the first divided
square correction of the two end lengths. -/
theorem finite_alternating_path_end_maximum_order {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (y extY : Fin 3 → A) (b : A) (hYB : y 1 = z ^ (2 * t) * b) :
    let n : Fin 3 → ℕ := ![s, t, s]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (y i))) = alternatingPathRelativeForce (f ∘ y)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    d (ρ (y 0)) ≠ 0 → d (ρ (y 2) - ρ (y 0)) = 0 →
    3 * s + 2 * t ≤ 2 * m ∧
    (2 * m = 3 * s + 2 * t →
      d (d (ρ b)) = -(ρ (y 0) + ρ (y 2)) * (ρ (u 0 : A))⁻¹ ^ 3) ∧
    ρ (u 2 : A) = -ρ (u 0 : A) ∧ ∃ correction : Aˣ,
      (u 0 : A) ^ 2 - (u 2 : A) ^ 2 = z ^ (s - t) * (correction : A) ∧
      ρ (correction : A) = 2 * ρ (u 0 : A) ^ 3 / ρ (u 1 : A) := by
  intro n r hPotential hForceY ρ hMove hDiff
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hs : 0 < s := ht.trans hst
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hMax (i : Fin 3) : n i ≤ s := by
    fin_cases i
    · exact le_rfl
    · exact hst.le
    · exact le_rfl
  let β (i : Fin 3) := ρ (u i : A)
  have hβ : β 0 ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u 0).isUnit
  have hCase := alternating_path_maximal_orders f.toRingHom hf hz s hs n u hMax ⟨0, rfl⟩ hPotential
  have hOpp : β 2 = -β 0 := by
    rcases hCase with he | he | he | he
    · exact (hst.ne he.2.1).elim
    · exact (hst.ne he.2.1).elim
    · exact (hst.ne he.2.1).elim
    · exact he.2.2.2
  let p := ρ (y 0)
  let q := ρ (y 2)
  have hNonzero : p + q ≠ 0 := by
    intro he
    have hDerivative := congrArg d he
    rw [map_add, map_zero] at hDerivative
    change d (q - p) = 0 at hDiff
    rw [map_sub] at hDiff
    have he' : 2 * d p = 0 := by linear_combination hDerivative - hDiff
    exact (mul_ne_zero (by norm_num) hMove) he'
  let v := alternatingPathScaledWeight z s n u
  let cB := alternatingPathRelativeForce y v 1 + z ^ (3 * s) * extY 1
  have hV (i : Fin 3) (he : n i = s) : ρ (v i) = (β i)⁻¹ ^ 3 := by
    change ρ (z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3) = _
    rw [he, Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv]
  have hy₁ : ρ (y 1) = 0 := by
    rw [hYB, map_mul, map_pow, hzR, zero_pow (by omega : 2 * t ≠ 0), zero_mul]
  have hDelay (a : A) : ρ (z ^ (3 * s) * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  have hRes : ρ cB = -(p + q) * (β 0)⁻¹ ^ 3 := by
    change ρ (-y 0 * v 0 - 2 * y 1 * v 1 + y 2 * v 2 + z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, hy₁, hDelay, zero_mul, mul_zero, add_zero, sub_zero,
      hV 0 rfl, hV 2 rfl, hOpp, inv_neg, p, q]
    ring
  have hAccel := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax y extY hForceY 1
  have hSmall : f cB = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * t) * f b)) := by
    change f cB = f z ^ (3 * s) * Dtime (Dtime (f (y 1))) at hAccel
    rw [hYB, map_mul, map_pow] at hAccel
    exact hAccel
  have hLower := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz m hD
    b cB (2 * t) (3 * s) hSmall (hRes.trans_ne
      (mul_ne_zero (neg_ne_zero.mpr hNonzero) (pow_ne_zero 3 (inv_ne_zero hβ))))
  refine ⟨by omega, ?_, hOpp, ?_⟩
  · intro hEqual
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      b cB (2 * t) (3 * s) 0 (by omega) hSmall
    rw [hd, hd, he, pow_zero, one_mul]
    exact hRes
  apply triangle_divided_square_difference f.toRingHom hf hz s t ht hst (u 0) (u 2) (u 1) hOpp
  have he : (f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹ ∈ f.toRingHom.range := by
    simpa only [Fin.sum_univ_three, add_assoc] using hPotential
  simpa only [add_right_comm] using he

end SaariVerification
