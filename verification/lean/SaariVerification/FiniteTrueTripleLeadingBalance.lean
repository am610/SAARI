import SaariVerification.FiniteTriangleCriticalShape
import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4600000 in
/-- At a true triple with common edge order and matched force and
acceleration orders, both centered columns have physical-time order
two thirds, and the three leading signed lengths have equal cubes. -/
theorem true_triple_leading_balance_profile
    {K : Type*} [Field K] [CharZero K]
    (N p q s : ℤ) (hN : 0 < N) (hOrder : p + q = 2 * s) (hTime : 3 * s = 2 * N)
    (a : K) (ha : a ≠ 0) (β x y : Fin 3 → K)
    (hβ : ∀ i, β i ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hU : ∑ i, (β i)⁻¹ = 0) (hCX : ∑ i, x i = 0) (hCY : ∑ i, y i = 0)
    (hX : ∀ i, triangleNewtonForce β x i = (a ^ 2 * (p : K) * ((p : K) - (N : K))) * x i)
    (hY : ∀ i, triangleNewtonForce β y i = (a ^ 2 * (q : K) * ((q : K) - (N : K))) * y i) :
    p = s ∧ q = s ∧ (∀ i, β i ^ 3 = β 0 ^ 3) ∧
      (∑ i, x i * y i) = 0 ∧ ∃ k : K, k ≠ 0 ∧ ∀ i, y i = k * x i := by
  let P := a ^ 2 * (p : K) * ((p : K) - (N : K))
  let Q := a ^ 2 * (q : K) * ((q : K) - (N : K))
  have hXS : ∀ i, triangleNewtonForce β x i = P * x i := hX
  have hYS : ∀ i, triangleNewtonForce β y i = Q * y i := hY
  have hSquared := critical_triangle_squared_lengths_sum_eq_zero β x y hβ hSq hU hCX P Q hXS hYS
  have hCube := triangle_signed_lengths_cubes_eq β hβ hU hSquared
  have hC (i : Fin 3) : β i ^ 3 = β 0 ^ 3 := (hCube i).trans (hCube 0).symm
  have hFx := triangle_force_of_equal_signed_cubes β x hC hCX
  have hFy := triangle_force_of_equal_signed_cubes β y hC hCY
  have hXY : (x 1 - x 0) * (y 1 - y 0) ≠ 0 := (hSq 0).symm.trans_ne (pow_ne_zero 2 (hβ 0))
  have hP : P = -(3 / β 0 ^ 3) := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul hXY)
    have h₀ := (hXS 0).symm.trans (hFx 0)
    have h₁ := (hXS 1).symm.trans (hFx 1)
    linear_combination h₁ - h₀
  have hQ : Q = -(3 / β 0 ^ 3) := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul hXY)
    have h₀ := (hYS 0).symm.trans (hFy 0)
    have h₁ := (hYS 1).symm.trans (hFy 1)
    linear_combination h₁ - h₀
  have hPQ := hP.trans hQ.symm
  have hNZ : ((p + q - N : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hAlg : (a ^ 2 * ((p + q - N : ℤ) : K)) * ((p : K) - (q : K)) = 0 := by
    dsimp only [P, Q] at hPQ
    push_cast
    linear_combination hPQ
  have hEqual : p = q := Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hAlg).resolve_left
    (mul_ne_zero (pow_ne_zero 2 ha) hNZ)))
  have hNull := critical_triangle_circular_pairing_eq_zero β x y hβ hSq hU P Q hXS hYS
  obtain ⟨k, hk, hCols, _⟩ := critical_triangle_proportional_null_columns β x y hβ hSq hU
    hCX hCY P Q hXS hYS
  exact ⟨by omega, by omega, hC, hNull, k, hk, hCols⟩

open scoped LaurentSeries

set_option maxHeartbeats 4600000 in
/-- The leading acceleration and force terms in a uniform true triple
must have the same order, and the resulting shape is the cube-root
profile with both circular orders equal. -/
theorem true_triple_profile_of_acceleration_terms
    {K : Type*} [Field K] [CharZero K] (N p q s : ℤ)
    (hN : 0 < N) (hp : 0 < p) (hq : 0 < q) (hOrder : p + q = 2 * s)
    (a : K) (ha : a ≠ 0) (β x y : Fin 3 → K) (F G : Fin 3 → K⸨X⸩)
    (hβ : ∀ i, β i ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hU : ∑ i, (β i)⁻¹ = 0) (hCX : ∑ i, x i = 0) (hCY : ∑ i, y i = 0)
    (hdX : ∀ i, LaurentTermAt (F i) (p - 2 * N) ((a ^ 2 * (p : K) * ((p : K) - (N : K))) * x i))
    (hdY : ∀ i, LaurentTermAt (G i) (q - 2 * N) ((a ^ 2 * (q : K) * ((q : K) - (N : K))) * y i))
    (hfX : ∀ i, LaurentTermAt (F i) (p - 3 * s) (triangleNewtonForce β x i))
    (hfY : ∀ i, LaurentTermAt (G i) (q - 3 * s) (triangleNewtonForce β y i)) :
    3 * s = 2 * N ∧ p = s ∧ q = s ∧ (∀ i, β i ^ 3 = β 0 ^ 3) ∧
      (∑ i, x i * y i) = 0 ∧ ∃ k : K, k ≠ 0 ∧ ∀ i, y i = k * x i := by
  have hTime : 3 * s = 2 * N := by
    rcases lt_trichotomy (3 * s) (2 * N) with h | h | h
    · exfalso
      have hx (i : Fin 3) : (a ^ 2 * (p : K) * ((p : K) - (N : K))) * x i = 0 :=
        (hdX i).coeff.symm.trans ((hfX i).earlier (by omega)).coeff
      have hy (i : Fin 3) : (a ^ 2 * (q : K) * ((q : K) - (N : K))) * y i = 0 :=
        (hdY i).coeff.symm.trans ((hfY i).earlier (by omega)).coeff
      have hPair : (x 1 - x 0) * (y 1 - y 0) ≠ 0 :=
        (hSq 0).symm.trans_ne (pow_ne_zero 2 (hβ 0))
      have hPX : p = N := by
        have hz : (a ^ 2 * (p : K) * ((p : K) - (N : K))) * (x 1 - x 0) = 0 := by
          linear_combination hx 1 - hx 0
        have hCoeff := (mul_eq_zero.mp hz).resolve_right (left_ne_zero_of_mul hPair)
        exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hCoeff).resolve_left
          (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr (ne_of_gt hp)))))
      have hQY : q = N := by
        have hz : (a ^ 2 * (q : K) * ((q : K) - (N : K))) * (y 1 - y 0) = 0 := by
          linear_combination hy 1 - hy 0
        have hCoeff := (mul_eq_zero.mp hz).resolve_right (right_ne_zero_of_mul hPair)
        exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hCoeff).resolve_left
          (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr (ne_of_gt hq)))))
      omega
    · exact h
    · exfalso
      have hx (i : Fin 3) : triangleNewtonForce β x i = 0 :=
        (hfX i).coeff.symm.trans ((hdX i).earlier (by omega)).coeff
      have hy (i : Fin 3) : triangleNewtonForce β y i = 0 :=
        (hfY i).coeff.symm.trans ((hdY i).earlier (by omega)).coeff
      exact triangle_newton_force_kernel_false β x y hβ hSq hx hy
  have hx (i : Fin 3) : triangleNewtonForce β x i =
      (a ^ 2 * (p : K) * ((p : K) - (N : K))) * x i := by
    have hh := hfX i
    rw [hTime] at hh
    exact hh.coeff.symm.trans (hdX i).coeff
  have hy (i : Fin 3) : triangleNewtonForce β y i =
      (a ^ 2 * (q : K) * ((q : K) - (N : K))) * y i := by
    have hh := hfY i
    rw [hTime] at hh
    exact hh.coeff.symm.trans (hdY i).coeff
  exact ⟨hTime, true_triple_leading_balance_profile N p q s hN hOrder hTime a ha β x y
    hβ hSq hU hCX hCY hx hy⟩

/-- The three circular edge differences of a triangle cannot have
a unique smallest Laurent order. -/
theorem triangle_circular_orders_no_unique_minimum
    {K : Type*} [Field K] (X : Fin 3 → K⸨X⸩) (p : Fin 3 → ℤ) (x : Fin 3 → K)
    (hx : ∀ i, x i ≠ 0) (hX : ∀ i, LaurentTermAt (X i) (p i) (x i))
    (hSum : ∑ i, X i = 0) (i : Fin 3) :
    ¬ (∀ j, j ≠ i → p i < p j) := by
  classical
  intro hUnique
  have hCoeff : ∑ j, (X j).coeff (p i) = 0 := by
    simpa only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] using
      congrArg (fun u : K⸨X⸩ => u.coeff (p i)) hSum
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hji => ((hX j).earlier (hUnique j hji)).coeff), (hX i).coeff] at hCoeff
  exact hx i hCoeff

/-- Two equal, strictly maximal squared orders at a triple force
opposite inequalities in the circular orders of those edges. -/
theorem true_triple_two_maximal_orders_opposite
    (p q : Fin 3 → ℤ)
    (hp : ∀ i, ¬ (∀ j, j ≠ i → p i < p j))
    (hq : ∀ i, ¬ (∀ j, j ≠ i → q i < q j))
    (hEqual : p 0 + q 0 = p 1 + q 1)
    (hBelow : p 2 + q 2 < p 0 + q 0) :
    (p 0 < p 1 ∧ q 1 < q 0 ∧ p 2 = p 0 ∧ q 2 = q 1) ∨
    (p 1 < p 0 ∧ q 0 < q 1 ∧ p 2 = p 1 ∧ q 2 = q 0) := by
  have hRest {a : Fin 3 → ℤ} (h : ∀ i, ¬ (∀ j, j ≠ i → a i < a j)) :
      (a 0 < a 1 → a 2 = a 0) ∧ (a 1 < a 0 → a 2 = a 1) ∧
        (a 0 = a 1 → a 0 ≤ a 2) := by
    have h₀ : ¬ (a 0 < a 1 ∧ a 0 < a 2) := by
      rintro ⟨hl, hl'⟩
      apply h 0
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact hl
      · exact hl'
    have h₁ : ¬ (a 1 < a 0 ∧ a 1 < a 2) := by
      rintro ⟨hl, hl'⟩
      apply h 1
      intro j hj
      fin_cases j
      · exact hl
      · exact (hj rfl).elim
      · exact hl'
    have h₂ : ¬ (a 2 < a 0 ∧ a 2 < a 1) := by
      rintro ⟨hl, hl'⟩
      apply h 2
      intro j hj
      fin_cases j
      · exact hl
      · exact hl'
      · exact (hj rfl).elim
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨hp₀, hp₁, hp₂⟩ := hRest hp
  obtain ⟨hq₀, hq₁, hq₂⟩ := hRest hq
  rcases lt_trichotomy (p 0) (p 1) with h | h | h
  · exact Or.inl ⟨h, by omega, hp₀ h, hq₁ (by omega)⟩
  · have hp' := hp₂ h
    have hq' := hq₂ (by omega)
    omega
  · exact Or.inr ⟨h, by omega, hp₁ h, hq₀ (by omega)⟩

/-- If two circular accelerations have the same exact leading force
order, the smaller coordinate order is a resonance of Euler time. -/
theorem true_triple_shared_acceleration_order_resonance
    {K : Type*} [Field K] [CharZero K] (N p q f : ℤ) (hp : 0 < p) (hpq : p < q)
    (a x y u v : K) (ha : a ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (A B : K⸨X⸩)
    (hdA : LaurentTermAt A (p - 2 * N) ((a ^ 2 * (p : K) * ((p : K) - (N : K))) * x))
    (hdB : LaurentTermAt B (q - 2 * N) ((a ^ 2 * (q : K) * ((q : K) - (N : K))) * y))
    (hfA : LaurentTermAt A f u) (hfB : LaurentTermAt B f v) : p = N := by
  by_contra hn
  have hNZ : (a ^ 2 * (p : K) * ((p : K) - (N : K))) * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha)
      (Int.cast_ne_zero.mpr (ne_of_gt hp))) (sub_ne_zero.mpr (Int.cast_injective.ne hn))) hx
  have he := (hdA.compare hfA hNZ hu).1
  have hge := hdB.index_le_of hfB hv
  omega

/-- When three squared edge orders agree, the two circular columns
have constant orders individually. -/
theorem uniform_triangle_circular_orders
    (p q : Fin 3 → ℤ) (s : ℤ)
    (hSum : ∀ i, p i + q i = 2 * s)
    (hp : ∀ i, ¬ (∀ j, j ≠ i → p i < p j))
    (hq : ∀ i, ¬ (∀ j, j ≠ i → q i < q j)) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  have hTriple (u : Fin 3 → ℤ) (h : ∀ i, ¬ (∀ j, j ≠ i → u i < u j)) :
      ¬ (u 0 < u 1 ∧ u 0 < u 2) ∧
      ¬ (u 1 < u 0 ∧ u 1 < u 2) ∧
      ¬ (u 2 < u 0 ∧ u 2 < u 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      apply h 0
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact h1
      · exact h2
    · rintro ⟨h0, h2⟩
      apply h 1
      intro i hi
      fin_cases i
      · exact h0
      · exact (hi rfl).elim
      · exact h2
    · rintro ⟨h0, h1⟩
      apply h 2
      intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact (hi rfl).elim
  obtain ⟨hp0, hp1, hp2⟩ := hTriple p hp
  obtain ⟨hq0, hq1, hq2⟩ := hTriple q hq
  have h0 := hSum 0
  have h1 := hSum 1
  have h2 := hSum 2
  have he1 : p 1 = p 0 := by omega
  have he2 : p 2 = p 0 := by omega
  constructor
  · intro i
    fin_cases i
    · rfl
    · exact he1
    · exact he2
  · intro i
    fin_cases i
    · rfl
    · change q 1 = q 0
      omega
    · change q 2 = q 0
      omega

/-- Centering a three-body column preserves the lower bound shared
by its Laurent differences. -/
theorem centered_triangle_column_order_bound
    {K : Type*} [Field K] [CharZero K] (X : Fin 3 → K⸨X⸩)
    (p : ℤ) (hCenter : ∑ i, X i = 0)
    (hDiff : ∀ i j, LaurentTermAt (X i - X j) p ((X i - X j).coeff p)) :
    ∀ i, LaurentTermAt (X i) p ((X i).coeff p) := by
  intro i
  have h := LaurentTermAt.finset_sum Finset.univ (fun j _ => hDiff i j)
  have he : (∑ j : Fin 3, (X i - X j)) = 3 * X i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hCenter, sub_zero]
    rfl
  rw [he] at h
  have ht := (LaurentTermAt.const ((3 : K)⁻¹)).mul h
  have h3 : (3 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 3]
    exact (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := K))
      (HahnSeries.C (Γ := ℤ) (R := K)).injective).mpr (by norm_num)
  change LaurentTermAt (HahnSeries.C ((3 : K)⁻¹) * (3 * X i)) _ _ at ht
  rw [map_inv₀, map_ofNat, ← mul_assoc, inv_mul_cancel₀ h3, one_mul, zero_add] at ht
  exact ⟨ht.lower, rfl⟩

end SaariVerification
