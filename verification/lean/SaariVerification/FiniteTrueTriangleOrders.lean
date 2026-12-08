import SaariVerification.FiniteTriangleOrders

namespace SaariVerification

open scoped BigOperators

private theorem residue_uniformizer_eq_zero {A : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {z : A} (hz : Irreducible z) :
    IsLocalRing.residue A z = 0 := by
  by_contra h
  exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)

private theorem uniformizer_factor_order {A : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {z : A} (hz : Irreducible z)
    {x : A} (n : ℕ) (u : Aˣ) (hx : x = z ^ n * (u : A)) :
    IsDiscreteValuationRing.addVal A x = n :=
  IsDiscreteValuationRing.addVal_def x u hz n (hx.trans (mul_comm _ _))

private theorem eq_uniformizer_power_mul_unit {A : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {z x : A}
    (hz : Irreducible z) (hx : x ≠ 0) : ∃ n : ℕ, ∃ u : Aˣ, x = z ^ n * (u : A) := by
  obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hz
  exact ⟨n, u, h.trans (mul_comm _ _)⟩

set_option maxHeartbeats 1500000 in
/-- Multiplication by the longest power of the uniformizer clears
each signed reciprocal before mapping the divided sum into the field. -/
theorem map_scaled_reciprocal_sum {A K ι : Type*}
    [CommRing A] [IsDomain A] [Field K] [Fintype ι]
    (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (n : ι → ℕ) (u : ι → Aˣ) (M : ℕ) (hLe : ∀ i, n i ≤ M) :
    f (∑ i, z ^ (M - n i) * (↑(u i)⁻¹ : A)) =
      f z ^ M * (∑ i, (f (z ^ n i * (u i : A)))⁻¹) := by
  rw [map_sum f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hNZ : f z ^ n a ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff f hf).mpr hz)
  have hFactorZ : f z ^ M = f z ^ (M - n a) * f z ^ n a := by
    rw [← pow_add, Nat.sub_add_cancel (hLe a)]
  have huNZ : f (u a : A) ≠ 0 := ((u a).isUnit.map f).ne_zero
  rw [hFactorZ]
  simp only [map_mul, map_pow, map_units_inv, mul_inv_rev]
  field_simp [hNZ, huNZ]
  ring

/-- Clearing the longest vanishing order in a regular reciprocal sum
produces an identity in the local ring. -/
theorem scaled_reciprocal_sum_of_regular {A K ι : Type*}
    [CommRing A] [IsDomain A] [Field K] [Fintype ι]
    (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (n : ι → ℕ) (u : ι → Aˣ) (M : ℕ) (hLe : ∀ i, n i ≤ M)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.range) :
    ∃ U : A, (∑ i, z ^ (M - n i) * (↑(u i)⁻¹ : A)) = z ^ M * U := by
  obtain ⟨U, hU⟩ := hPotential
  refine ⟨U, hf ?_⟩
  rw [map_mul, map_pow, hU]
  exact map_scaled_reciprocal_sum f hf hz n u M hLe

/-- The exact constant potential gives the weighted local-ring identity
with the original constant and the exterior reciprocals. -/
theorem scaled_total_potential_eq {k A F ι κ : Type*}
    [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]
    [Field F] [Algebra k F] [Fintype ι] [Fintype κ]
    (f : A →ₐ[k] F) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (n : ι → ℕ) (u : ι → Aˣ) (v : κ → Aˣ) (M : ℕ) (hLe : ∀ i, n i ≤ M) (U : k)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) + (∑ i, (f (v i : A))⁻¹) =
      algebraMap k F U) :
    (∑ i, z ^ (M - n i) * (↑(u i)⁻¹ : A)) + z ^ M * (∑ i, (↑(v i)⁻¹ : A)) =
      z ^ M * algebraMap k A U := by
  apply hf
  have hScaled := map_scaled_reciprocal_sum f.toRingHom hf hz n u M hLe
  change f (∑ i, z ^ (M - n i) * (↑(u i)⁻¹ : A)) = _ at hScaled
  rw [map_add, hScaled, map_mul, map_mul, map_pow, map_sum, f.commutes]
  simp only [map_units_inv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← mul_add, hPotential]

set_option maxHeartbeats 1500000 in
/-- At a positive maximal vanishing order, the signed reciprocal
coefficients at that order cancel whenever the reciprocal sum is regular. -/
theorem residue_reciprocal_sum_at_max_order {A K ι : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [Field K] [Fintype ι]
    (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (hzR : IsLocalRing.residue A z = 0) (n : ι → ℕ) (u : ι → Aˣ)
    (M : ℕ) (hM : 0 < M) (hLe : ∀ i, n i ≤ M)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.range) :
    let ρ := IsLocalRing.residue A
    (∑ i, if n i = M then (ρ (u i : A))⁻¹ else 0) = 0 := by
  intro ρ
  have hzρ : ρ z = 0 := hzR
  let c (a : ι) := z ^ (M - n a) * (↑(u a)⁻¹ : A)
  obtain ⟨U, hSum⟩ := scaled_reciprocal_sum_of_regular f hf hz n u M hLe hPotential
  change (∑ a, c a) = z ^ M * U at hSum
  have hCoefficient (a : ι) : ρ (c a) = if n a = M then (ρ (u a : A))⁻¹ else 0 := by
    by_cases he : n a = M
    · rw [if_pos he]
      simp only [c, he, Nat.sub_self, pow_zero, one_mul, map_units_inv]
    · have hn : M - n a ≠ 0 := by have h := hLe a; omega
      simp only [c, map_mul, map_pow, hzρ, zero_pow hn, zero_mul, if_neg he]
  simpa only [map_sum, map_mul, map_pow, hCoefficient, hzρ, zero_pow hM.ne', zero_mul]
    using congrArg ρ hSum

set_option maxHeartbeats 4300000 in
/-- In a triangle with one true edge, that length ties exactly one of
the two nontrue lengths for maximal order. The maximal signed leads are
opposite, and the two small circular components of the true edge have
orders twice the order gap and twice the smaller length order. -/
theorem finite_true_triangle_orders {A K : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (x y : Fin 3 → A) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (hn : ∀ i, 0 < n i)
    (hX₀ : IsLocalRing.residue A (x 0) = 0) (hX₁ : IsUnit (x 1)) (hX₂ : IsUnit (x 2))
    (hY : y 0 = y 1 - y 2)
    (hSquare : ∀ i, x i * y i = (z ^ n i * (u i : A)) ^ 2)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.range) :
    let ρ := IsLocalRing.residue A
    ∃ t : ℕ, 0 < t ∧ t < n 0 ∧
      ((n 1 = n 0 ∧ n 2 = t ∧ ρ (u 0 : A) = -ρ (u 1 : A)) ∨
        (n 2 = n 0 ∧ n 1 = t ∧ ρ (u 0 : A) = -ρ (u 2 : A))) ∧
      ∃ a b : Aˣ, x 0 = z ^ (2 * (n 0 - t)) * (a : A) ∧ y 0 = z ^ (2 * t) * (b : A) := by
  intro ρ
  have hzR : ρ z = 0 := residue_uniformizer_eq_zero hz
  have hR₂ (i : Fin 3) : (z ^ n i * (u i : A)) ^ 2 = z ^ (2 * n i) * (↑(u i ^ 2) : A) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm]
    rfl
  have hF (i : Fin 3) (hi : IsUnit (x i)) : ∃ c : Aˣ, y i = z ^ (2 * n i) * (c : A) := by
    let v := hi.unit
    let c := v⁻¹ * u i ^ 2
    have hC : x i * (c : A) = (↑(u i ^ 2) : A) := by
      change x i * (↑v⁻¹ * (↑(u i ^ 2) : A)) = _
      rw [← hi.unit_spec, ← mul_assoc, Units.mul_inv, one_mul]
    refine ⟨c, mul_left_cancel₀ hi.ne_zero ?_⟩
    rw [hSquare i, hR₂, mul_left_comm, hC]
  obtain ⟨c₁, hc₁⟩ := hF 1 hX₁
  obtain ⟨c₂, hc₂⟩ := hF 2 hX₂
  have hNonzero : x 0 ≠ 0 := by
    intro hx
    exact (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hz.ne_zero) (u 0).ne_zero))
      ((hSquare 0).symm.trans (by rw [hx, zero_mul]))
  obtain ⟨a, v, ha⟩ := eq_uniformizer_power_mul_unit hz hNonzero
  have ha₀ : 0 < a := by
    by_contra! h
    have ha' : a = 0 := by omega
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr v.isUnit)
      (by simpa only [ha, ha', pow_zero, one_mul] using hX₀)
  have hNotMax (i : Fin 3) (hi : ∀ j, j ≠ i → n j < n i) : False := by
    have hLe (j : Fin 3) : n j ≤ n i := by
      by_cases h : j = i
      · simp only [h, le_refl]
      · exact (hi j h).le
    have h := residue_reciprocal_sum_at_max_order f hf hz.ne_zero hzR n u (n i) (hn i) hLe hPotential
    change (∑ j, if n j = n i then (ρ (u j : A))⁻¹ else 0) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · exact (inv_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit))
        (by simpa only [if_pos rfl] using h)
    · intro j _ hj
      exact if_neg (hi j hj).ne
    · simp
  have hNe : n 1 ≠ n 2 := by
    intro he
    have hy : y 0 = z ^ (2 * n 1) * ((c₁ : A) - (c₂ : A)) := by rw [hY, hc₁, hc₂, ← he, mul_sub]
    have hDvd : z ^ (a + 2 * n 1) ∣ (z ^ n 0 * (u 0 : A)) ^ 2 := by
      refine ⟨(v : A) * ((c₁ : A) - (c₂ : A)), ?_⟩
      rw [← hSquare 0, ha, hy, pow_add]
      ring
    have hVal := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hDvd
    rw [hz.addVal_pow, uniformizer_factor_order hz _ _ (hR₂ 0)] at hVal
    have hLe : a + 2 * n 1 ≤ 2 * n 0 := by exact_mod_cast hVal
    apply hNotMax 0
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change n 1 < n 0
      omega
    · change n 2 < n 0
      omega
  have hOrdered {l s : Fin 3} (hl : n s < n l) (cL cS : Aˣ)
      (hyL : y l = z ^ (2 * n l) * (cL : A)) (hyS : y s = z ^ (2 * n s) * (cS : A))
      (hDiff : y 0 = y l - y s ∨ y 0 = y s - y l) :
      ∃ b : Aˣ, y 0 = z ^ (2 * n s) * (b : A) ∧ a = 2 * (n 0 - n s) ∧ n s < n 0 := by
    let q := z ^ (2 * n l - 2 * n s) * (cL : A) - (cS : A)
    have hd : 2 * n l - 2 * n s ≠ 0 := by omega
    have hu : IsUnit q := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      change ρ q ≠ 0
      simp only [q, map_sub, map_mul, map_pow, hzR, zero_pow hd, zero_mul, zero_sub, neg_ne_zero]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit (cS : A)).mpr cS.isUnit
    have hy : y l - y s = z ^ (2 * n s) * q := by
      rw [hyL, hyS, show z ^ (2 * n l) = z ^ (2 * n s) * z ^ (2 * n l - 2 * n s) by
        rw [← pow_add, show 2 * n s + (2 * n l - 2 * n s) = 2 * n l by omega]]
      simp only [q, mul_sub, mul_assoc]
    have hB : ∃ b : Aˣ, y 0 = z ^ (2 * n s) * (b : A) := by
      rcases hDiff with h | h
      · exact ⟨hu.unit, h.trans (by rw [hy, hu.unit_spec])⟩
      · refine ⟨-hu.unit, ?_⟩
        rw [h, ← neg_sub, hy, Units.val_neg, hu.unit_spec, mul_neg]
    obtain ⟨b, hb⟩ := hB
    have hOrder := congrArg (IsDiscreteValuationRing.addVal A) (hSquare 0)
    rw [IsDiscreteValuationRing.addVal_mul, uniformizer_factor_order hz _ _ ha,
      uniformizer_factor_order hz _ _ hb, uniformizer_factor_order hz _ _ (hR₂ 0)] at hOrder
    have he : a + 2 * n s = 2 * n 0 := by exact_mod_cast hOrder
    exact ⟨b, hb, by omega, by omega⟩
  rcases lt_or_gt_of_ne hNe with h | h
  · obtain ⟨b, hb, ha', ht⟩ := hOrdered h c₂ c₁ hc₂ hc₁ (Or.inr hY)
    have he : n 2 = n 0 := by
      by_cases hn' : n 2 = n 0
      · exact hn'
      exfalso
      by_cases hh : n 2 < n 0
      · apply hNotMax 0
        intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · exact ht
        · exact hh
      · apply hNotMax 2
        intro i hi
        fin_cases i
        · change n 0 < n 2
          omega
        · exact h
        · exact (hi rfl).elim
    have hLe (i : Fin 3) : n i ≤ n 0 := by fin_cases i <;> first | exact le_rfl | exact ht.le | exact he.le
    have hLead := residue_reciprocal_sum_at_max_order f hf hz.ne_zero hzR n u (n 0) (hn 0) hLe hPotential
    have hCancel : (ρ (u 0 : A))⁻¹ + (ρ (u 2 : A))⁻¹ = 0 := by
      simpa only [Fin.sum_univ_three, if_pos rfl, if_pos he, if_neg ht.ne, add_zero, zero_add] using hLead
    have hOpp : ρ (u 0 : A) = -ρ (u 2 : A) := by
      apply inv_injective
      rw [inv_neg]
      exact eq_neg_of_add_eq_zero_left hCancel
    exact ⟨n 1, hn 1, ht, Or.inr ⟨he, rfl, hOpp⟩, v, b, by simpa only [ha'] using ha, hb⟩
  · obtain ⟨b, hb, ha', ht⟩ := hOrdered h c₁ c₂ hc₁ hc₂ (Or.inl hY)
    have he : n 1 = n 0 := by
      by_cases hn' : n 1 = n 0
      · exact hn'
      exfalso
      by_cases hh : n 1 < n 0
      · apply hNotMax 0
        intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · exact hh
        · exact ht
      · apply hNotMax 1
        intro i hi
        fin_cases i
        · change n 0 < n 1
          omega
        · exact (hi rfl).elim
        · exact h
    have hLe (i : Fin 3) : n i ≤ n 0 := by fin_cases i <;> first | exact le_rfl | exact ht.le | exact he.le
    have hLead := residue_reciprocal_sum_at_max_order f hf hz.ne_zero hzR n u (n 0) (hn 0) hLe hPotential
    have hCancel : (ρ (u 0 : A))⁻¹ + (ρ (u 1 : A))⁻¹ = 0 := by
      simpa only [Fin.sum_univ_three, if_pos rfl, if_pos he, if_neg ht.ne, add_zero, zero_add] using hLead
    have hOpp : ρ (u 0 : A) = -ρ (u 1 : A) := by
      apply inv_injective
      rw [inv_neg]
      exact eq_neg_of_add_eq_zero_left hCancel
    exact ⟨n 2, hn 2, ht, Or.inl ⟨he, rfl, hOpp⟩, v, b, by simpa only [ha'] using ha, hb⟩

set_option maxHeartbeats 3500000 in
/-- For two maximal lengths and a smaller third length, regularity of
the potential determines the first coefficient of the difference of
the two divided squares. -/
theorem triangle_divided_square_difference {A K : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
    [CharZero (IsLocalRing.ResidueField A)] (f : A →+* K) (hf : Function.Injective f)
    {z : A} (hz : Irreducible z) (s t : ℕ) (ht : 0 < t) (hst : t < s) (u v w : Aˣ)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (w : A)))⁻¹ ∈ f.range) :
    let ρ := IsLocalRing.residue A
    ∃ c : Aˣ, (u : A) ^ 2 - (v : A) ^ 2 = z ^ (s - t) * (c : A) ∧
      ρ (c : A) = 2 * ρ (u : A) ^ 3 / ρ (w : A) := by
  intro ρ
  let n : Fin 3 → ℕ := ![s, s, t]
  let lengths : Fin 3 → Aˣ := ![u, v, w]
  have hLe : ∀ a, n a ≤ s := by
    intro a
    fin_cases a
    · exact le_rfl
    · exact le_rfl
    · exact hst.le
  have hPot : (∑ i, (f (z ^ n i * (lengths i : A)))⁻¹) ∈ f.range := by
    rw [Fin.sum_univ_three]
    exact hPotential
  obtain ⟨U, hExact⟩ := scaled_reciprocal_sum_of_regular f hf hz.ne_zero n lengths s hLe hPot
  rw [Fin.sum_univ_three] at hExact
  change z ^ (s - s) * (↑u⁻¹ : A) + z ^ (s - s) * (↑v⁻¹ : A) +
    z ^ (s - t) * (↑w⁻¹ : A) = z ^ s * U at hExact
  rw [Nat.sub_self, pow_zero, one_mul, one_mul] at hExact
  have hScaled : z ^ s = z ^ (s - t) * z ^ t := by rw [← pow_add, Nat.sub_add_cancel hst.le]
  have hSum : (u : A) + (v : A) = z ^ (s - t) * ((u : A) * (v : A)) * (z ^ t * U - (↑w⁻¹ : A)) := by
    calc
      _ = ((↑u⁻¹ : A) + (↑v⁻¹ : A)) * ((u : A) * (v : A)) := by
        rw [add_mul, ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul,
          mul_left_comm (↑v⁻¹ : A), Units.inv_mul, mul_one, add_comm]
      _ = (z ^ s * U - z ^ (s - t) * (↑w⁻¹ : A)) * ((u : A) * (v : A)) := by
        rw [eq_sub_of_add_eq hExact]
      _ = _ := by rw [hScaled]; ring
  let c := ((u : A) - (v : A)) * ((u : A) * (v : A)) * (z ^ t * U - (↑w⁻¹ : A))
  have hDiff : (u : A) ^ 2 - (v : A) ^ 2 = z ^ (s - t) * c := by
    calc
      _ = ((u : A) - (v : A)) * ((u : A) + (v : A)) := by ring
      _ = _ := by rw [hSum]; dsimp only [c]; ring
  have hzρ : ρ z = 0 := residue_uniformizer_eq_zero hz
  have hOpp' : ρ (v : A) = -ρ (u : A) := hOpp
  have hResidue : ρ c = 2 * ρ (u : A) ^ 3 / ρ (w : A) := by
    simp only [c, map_mul, map_sub, map_pow, map_units_inv, hOpp', hzρ,
      zero_pow ht.ne', zero_mul, zero_sub, div_eq_mul_inv]
    ring
  have hu : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hw : ρ (w : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr w.isUnit
  have hUnit : IsUnit c := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp <| by
    rw [hResidue]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu)) hw
  exact ⟨hUnit.unit, by simpa only [hUnit.unit_spec] using hDiff,
    by simpa only [hUnit.unit_spec] using hResidue⟩

/-- The smaller edge joins the endpoints of the other two relative
separations. Its divided square reduces to the negative product of
the two large circular residues. -/
theorem finite_true_triangle_smaller_residue_square {A : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {z : A} (hz : Irreducible z) (s t : ℕ) (hst : t < s)
    (H B r : Aˣ) (P Q : A)
    (hSquare : ((H : A) - z ^ (2 * (s - t)) * P) *
      (z ^ (2 * s) * Q - z ^ (2 * t) * (B : A)) = (z ^ t * (r : A)) ^ 2) :
    let ρ := IsLocalRing.residue A
    ρ (r : A) ^ 2 = -(ρ (B : A) * ρ (H : A)) := by
  intro ρ
  let a := 2 * (s - t)
  have ha : a ≠ 0 := by dsimp [a]; omega
  have hzR : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hFactor : z ^ (2 * s) * Q - z ^ (2 * t) * (B : A) =
      z ^ (2 * t) * (z ^ a * Q - (B : A)) := by
    rw [mul_sub, ← mul_assoc, ← pow_add, show 2 * t + a = 2 * s by dsimp [a]; omega]
  have hDivided : ((H : A) - z ^ a * P) * (z ^ a * Q - (B : A)) = (r : A) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) hz.ne_zero)
    rw [hFactor, mul_left_comm, mul_pow, ← pow_mul, Nat.mul_comm t 2] at hSquare
    exact hSquare
  have hR := congrArg ρ hDivided
  simp only [map_mul, map_pow, map_sub, hzR, zero_pow ha, zero_mul, sub_zero, zero_sub,
    mul_neg] at hR
  exact hR.symm.trans (congrArg Neg.neg (mul_comm _ _))

end SaariVerification
