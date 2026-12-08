import SaariVerification.FiniteTriangleGaugeDimension
import SaariVerification.FiniteTriangleNullInertia
import SaariVerification.FiniteTriangleConstantRatios
import SaariVerification.FiniteTriangleCriticalMetric

namespace SaariVerification

open scoped BigOperators

private theorem algebraic_star_time_of_power_times {F : Type*} [Field F]
    (E : Subfield F) (t p q : F) (n : ℕ) (hn : 0 < n) (hq : q ≠ 0)
    (hp : p ∈ E) (hqm : q ∈ E) (h : p = t ^ n * q) : IsAlgebraic E t := by
  apply isAlgebraic_of_positive_pow_mem_subfield E t n hn
  have he : t ^ n = p / q := by rw [h, mul_div_cancel_right₀ _ hq]
  exact he.symm ▸ E.div_mem hp hqm

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 6400000 in
/-- The time unit is algebraic over the original residue curve and the
differential constants. In the affine case a large-column Wronskian
gives a nonzero constant. At the critical order the two cross pairings
and the moment give the required power of the unit. -/
theorem infinity_star_time_unit_isAlgebraic {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D δ : Derivation k F F) (E : Subfield F)
    (hConst : ∀ a, D a = 0 → a ∈ E) (hStable : ∀ a ∈ E, δ a ∈ E)
    (t c : F) (ht : t ≠ 0) (hc : c ∈ E)
    (m n s : ℕ) (hs : 0 < s) (hm : 0 < m)
    (hD : ∀ a, D a = t ^ m * δ a) (hLog : δ t = c * t)
    (β x y x₀ y₀ : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, x i = t ^ (2 * (n : ℤ)) * x₀ i)
    (hY : ∀ i, y i = t ^ (-(2 * ((n : ℤ) + (s : ℤ)))) * y₀ i)
    (hX₀ : ∀ i, x₀ i ∈ E) (hY₀ : ∀ i, y₀ i ∈ E)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hU : (∑ i, (β i)⁻¹) = 0)
    (pivot : Fin 3) (hVar : ∃ i, D (x i / x pivot) ≠ 0)
    (hDynamics :
      ((∀ i, D (D (x i)) = 0) ∧ (∀ i, D (D (y i)) = 0)) ∨
      (2 * m = 3 * s ∧ (∑ i, D (x i) * D (y i)) = 0 ∧
        (∀ i, D (D (x i)) = triangleNewtonForce β x i) ∧
        (∀ i, D (D (y i)) = triangleNewtonForce β y i))) :
    IsAlgebraic E t := by
  let a : ℤ := 2 * (n : ℤ)
  let b : ℤ := -(2 * ((n : ℤ) + (s : ℤ)))
  let e (r : ℤ) (v : F) := δ v + (r : F) * c * v
  have hMem (r : ℤ) (v : F) (hv : v ∈ E) : e r v ∈ E :=
    E.add_mem (hStable v hv) (E.mul_mem (E.mul_mem (intCast_mem E r) hc) hv)
  have hDer (r : ℤ) (v : F) : D (t ^ r * v) = t ^ ((m : ℤ) + r) * e r v := by
    have hPow : δ (t ^ r) = (r : F) * c * t ^ r := by
      rw [δ.leibniz_zpow, hLog, zsmul_eq_mul, zpow_sub₀ ht, zpow_one]
      field_simp [ht]
      ring
    rw [hD, δ.leibniz, smul_eq_mul, smul_eq_mul, hPow, zpow_add₀ ht, zpow_natCast]
    dsimp only [e]
    ring
  have hDx (i : Fin 3) : D (x i) = t ^ ((m : ℤ) + a) * e a (x₀ i) := (congrArg D (hX i)).trans (hDer a _)
  have hDy (i : Fin 3) : D (y i) = t ^ ((m : ℤ) + b) * e b (y₀ i) := (congrArg D (hY i)).trans (hDer b _)
  have hCancel (r p q : ℤ) (h : r + p + q = 0) (v w : F) :
      t ^ r * ((t ^ p * v) * (t ^ q * w)) = v * w := by
    calc
      _ = (t ^ r * t ^ p * t ^ q) * (v * w) := by ring
      _ = _ := by rw [← zpow_add₀ ht, ← zpow_add₀ ht, h, zpow_zero, one_mul]
  obtain ⟨i, hi⟩ := hVar
  rcases hDynamics with ⟨hAff, _⟩ | ⟨hCrit, hT, hForceX, hForceY⟩
  · let P := x pivot * D (x i) - x i * D (x pivot)
    let Q := x₀ pivot * e a (x₀ i) - x₀ i * e a (x₀ pivot)
    have hP₀ : P ≠ 0 := by
      intro h
      apply hi
      rw [D.leibniz_div]
      simp only [smul_eq_mul]
      change (x pivot)⁻¹ ^ 2 * P = 0
      rw [h, mul_zero]
    have hP : D P = 0 := by
      simp only [P, map_sub, D.leibniz, smul_eq_mul, hAff, mul_zero, zero_add]
      ring
    have he : P = t ^ (m + 4 * n) * Q := by
      have hExp : a + ((m : ℤ) + a) = ((m + 4 * n : ℕ) : ℤ) := by dsimp only [a]; push_cast; omega
      dsimp only [P, Q]
      rw [hDx, hDx, hX i, hX pivot, ← zpow_natCast t (m + 4 * n), ← hExp,
        zpow_add₀ ht a ((m : ℤ) + a)]
      ring
    have hQ₀ : Q ≠ 0 := fun h => hP₀ (by rw [he, h, mul_zero])
    exact algebraic_star_time_of_power_times E t P Q _ (by omega) hQ₀ (hConst _ hP)
      (E.sub_mem (E.mul_mem (hX₀ pivot) (hMem a _ (hX₀ i))) (E.mul_mem (hX₀ i) (hMem a _ (hX₀ pivot)))) he
  · let P := ∑ i, D (x i) * y i
    let R := ∑ i, x i * D (y i)
    let Q := ∑ i, x i * y i
    let d := 2 * s - m
    have hd : 0 < d := by dsimp only [d]; omega
    have hExp (p q : ℤ) (hpq : p + q = (m : ℤ) + a + b) : (d : ℤ) + p + q = 0 := by
      dsimp only [d, a, b] at hpq ⊢
      have hms : m ≤ 2 * s := by omega
      rw [Nat.cast_sub hms]
      push_cast at hpq ⊢
      omega
    obtain ⟨hP, hR⟩ := critical_triangle_cross_pairings_constant D β x y hβ hSq hU hT hForceX hForceY
    have hLiftP : t ^ d * P ∈ E := by
      change t ^ d * (∑ i, D (x i) * y i) ∈ E
      rw [Finset.mul_sum]
      apply E.toSubring.sum_mem
      intro j _
      rw [hDx, hY, ← zpow_natCast t d, hCancel _ _ _ (hExp _ _ rfl)]
      exact E.mul_mem (hMem a _ (hX₀ j)) (hY₀ j)
    have hLiftR : t ^ d * R ∈ E := by
      change t ^ d * (∑ i, x i * D (y i)) ∈ E
      rw [Finset.mul_sum]
      apply E.toSubring.sum_mem
      intro j _
      rw [hX, hDy, ← zpow_natCast t d, hCancel _ _ _ (hExp _ _ (by omega))]
      exact E.mul_mem (hX₀ j) (hMem b _ (hY₀ j))
    have hLiftQ : t ^ (2 * s) * Q ∈ E := by
      change t ^ (2 * s) * (∑ i, x i * y i) ∈ E
      have hSum : ((2 * s : ℕ) : ℤ) + a + b = 0 := by dsimp only [a, b]; push_cast; omega
      rw [Finset.mul_sum]
      apply E.toSubring.sum_mem
      intro j _
      rw [hX, hY, ← zpow_natCast t (2 * s), hCancel _ a b hSum]
      exact E.mul_mem (hX₀ j) (hY₀ j)
    have hPower (v : F) (j : ℕ) (hj : 0 < j) (hv : v ≠ 0) (hC : D v = 0)
        (hW : t ^ j * v ∈ E) : IsAlgebraic E t :=
      algebraic_star_time_of_power_times E t _ v j hj hv hW (hConst _ hC) rfl
    by_cases hP₀ : P = 0
    · by_cases hR₀ : R = 0
      · by_cases hQ₀ : Q = 0
        · obtain ⟨hRatio, _, _, _⟩ := critical_triangle_null_inertia_scalar_dynamics D β x y
            hβ hSq hU hx hy hQ₀ hForceX hForceY
          obtain ⟨hEdge, _, hXr, _⟩ := triangle_divided_columns_of_constant_length_ratios D β x y
            (hβ 0) hSq hx hy (hRatio 1) (hRatio 2)
          have he : x i / x pivot = (x i / (x 1 - x 0)) / (x pivot / (x 1 - x 0)) := by
            rw [div_div_div_cancel_right₀ hEdge]
          exact (hi (by rw [he, D.leibniz_div, hXr i, hXr pivot]; simp)).elim
        · have hQ : D Q = 0 := by
            change D (∑ i, x i * y i) = 0
            simp only [map_sum, D.leibniz, smul_eq_mul, Finset.sum_add_distrib, mul_comm (y _)]
            change R + P = 0
            rw [hR₀, hP₀, add_zero]
          exact hPower Q (2 * s) (by omega) hQ₀ hQ hLiftQ
      · exact hPower R d hd hR₀ hR hLiftR
    · exact hPower P d hd hP₀ hP hLiftP

universe u

set_option maxHeartbeats 4500000 in
/-- The two star gauge units preserve curve dimension after enlarging
the base to the differential constants. A nonzero constant center
controls the rotation unit, and the divided system controls the time unit. -/
theorem infinity_star_gauged_residue_trdeg_le_one {k K F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field F] [CharZero F]
    [Algebra k K] [Algebra k F] (ι : K →ₐ[k] F) (d₀ : Derivation k K K)
    (D δ : Derivation k F F) (hd : ∀ a, δ (ι a) = ι (d₀ a))
    (r : K) (hr : d₀ r ≠ 0) (hDim : Algebra.trdeg k K ≤ 1)
    (rotation time : F) (ht : time ≠ 0) (m n s : ℕ) (hm : 0 < m) (hs : 0 < s)
    (hD : ∀ a, D a = time ^ m * δ a)
    (w₀ c : K) (hw₀ : w₀ ≠ 0) (hRot : D (rotation * ι w₀) = 0)
    (hLog : δ time = ι c * time)
    (x₀ y₀ : Fin 3 → K) (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, x i = time ^ (2 * (n : ℤ)) * (rotation * ι (x₀ i)))
    (hY : ∀ i, y i = time ^ (-(2 * ((n : ℤ) + (s : ℤ)))) * (rotation⁻¹ * ι (y₀ i)))
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (pivot : Fin 3) (hVar : ∃ i, D (x i / x pivot) ≠ 0)
    (hDynamics :
      ((∀ i, D (D (x i)) = 0) ∧ (∀ i, D (D (y i)) = 0)) ∨
      (2 * m = 3 * s ∧ (∑ i, D (x i) * D (y i)) = 0 ∧
        (∀ i, D (D (x i)) = triangleNewtonForce β x i) ∧
        (∀ i, D (D (y i)) = triangleNewtonForce β y i)))
    (hGenerators : let C := derivationConstantSubfield D
      ∀ E : IntermediateField C F, (∀ a, ι a ∈ E) → rotation ∈ E → time ∈ E → E = ⊤) :
    Algebra.trdeg (derivationConstantSubfield D) F ≤ 1 := by
  refine triangle_gauged_residue_trdeg_le_one_of_time_algebraic ι d₀ D δ hd r hr hDim rotation time ht
    m hD w₀ hw₀ hRot ?_ hGenerators
  intro C G hRotation hConst hStable
  have hBase (a : K) : ι a ∈ G := IntermediateField.subset_adjoin C _ ⟨a, rfl⟩
  exact infinity_star_time_unit_isAlgebraic D δ G.toSubfield hConst hStable time (ι c) ht (hBase c)
    m n s hs hm hD hLog β x y (fun i => rotation * ι (x₀ i)) (fun i => rotation⁻¹ * ι (y₀ i))
    hβ hX hY (fun i => G.mul_mem hRotation (hBase (x₀ i)))
    (fun i => G.mul_mem (G.inv_mem hRotation) (hBase (y₀ i))) hx hy hSq hU pivot hVar hDynamics

end SaariVerification
