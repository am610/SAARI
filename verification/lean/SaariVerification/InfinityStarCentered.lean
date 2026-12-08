import SaariVerification.FiniteTriangleCenteredInvariants
import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.InfinityStarOrders

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4900000 in
/-- Split a scaled star into its center separation and its divided
inner triangle. The center factors in the circular frame of weights
`-2*n, 0` are both units, and the inner weights are `-2*n, 2*(n+s)`. -/
theorem infinity_star_centered_coordinates {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] (f : A →+* F) (hf : Function.Injective f)
    {z : A} (hz : Irreducible z) (n : ℕ) (X Y : Fin 4 → A)
    (hX : (∑ i, X i) = 0) (hY : (∑ i, Y i) = 0)
    (hLarge : Function.Injective (IsLocalRing.residue A ∘ X ∘ Fin.succ))
    (hOutside : IsUnit (Y 0))
    (R : Fin 3 → A) (hR : ∀ i, R i ≠ 0)
    (hSq : ∀ i, R i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i)
    (hZeros : ∃ i j : Fin 3, i ≠ j ∧ z ^ (n + 1) ∣ R i ∧ z ^ (n + 1) ∣ R j)
    (hPotential : (∑ i, f z ^ n * (f (R i))⁻¹) ∈ f.range)
    (I : k) (hI₀ : I ≠ 0)
    (hI : (∑ i, X i * Y i) = z ^ (2 * n) * algebraMap k A I) :
    ∃ (s : ℕ) (u : Fin 3 → Aˣ) (x y : Fin 3 → A) (p q : Aˣ),
      0 < s ∧ (∀ i, R i = z ^ (n + s) * (u i : A)) ∧
      (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
      X = Fin.cons (α := fun _ => A) (3 * (z ^ (2 * n) * (p : A)))
        (fun j => x j - z ^ (2 * n) * (p : A)) ∧
      Y = Fin.cons (α := fun _ => A) (3 * (q : A))
        (fun j => z ^ (2 * (n + s)) * y j - (q : A)) ∧
      (∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) ∧
      12 * ((p : A) * (q : A)) + z ^ (2 * s) * (∑ i, x i * y i) = algebraMap k A I := by
  let ρ := IsLocalRing.residue A
  let c := algebraMap k A (3 : k)⁻¹
  have hc : 3 * c = 1 := by
    rw [show (3 : A) = algebraMap k A 3 from (map_ofNat (algebraMap k A) 3).symm,
      ← map_mul, mul_inv_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
  let p₀ := c * X 0
  let q₀ := c * Y 0
  have hq₀ : IsUnit q₀ :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero (by norm_num : (3 : k) ≠ 0))).map (algebraMap k A)).mul hOutside
  have hUnit (i : Fin 3) : IsUnit (triangleCircularDifferences (X ∘ Fin.succ) i) := by
    have hd (a b : Fin 3) (h : a ≠ b) : IsUnit (X a.succ - X b.succ) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      rw [map_sub]
      exact sub_ne_zero.mpr (hLarge.ne h)
    fin_cases i
    · exact hd 1 0 (by decide)
    · exact hd 2 1 (by decide)
    · exact hd 0 2 (by decide)
  let H (i : Fin 3) := (hUnit i).unit
  let S := triangleCircularDifferences (Y ∘ Fin.succ)
  have hHS (i : Fin 3) : (H i : A) * S i = R i ^ 2 := by
    rw [show (H i : A) = _ from (hUnit i).unit_spec, hSq, triangle_edge_product_eq_circular_differences]
  obtain ⟨s, hs, u, v, hv⟩ := infinity_star_inner_lengths_common_order f hf hz n R S H
    hR hHS (triangle_circular_differences_sum_zero _) hZeros hPotential
  let t := z ^ (2 * (n + s))
  have ht : t ≠ 0 := pow_ne_zero _ hz.ne_zero
  have hSin (i : Fin 3) : t ∣ S i := ⟨v i, (hv i).2⟩
  let x (i : Fin 3) := X i.succ + p₀
  choose y hy using triangle_centered_column_dvd (k := k) t Y hY (hSin 0) (hSin 2)
  change ∀ i, Y i.succ + q₀ = t * y i at hy
  have hCenter (P : Fin 4 → A) (hP : (∑ i, P i) = 0) :
      (∑ i : Fin 3, (P i.succ + c * P 0)) = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hP
    rw [Fin.sum_univ_three]
    linear_combination hP + P 0 * hc
  have hxSum : ∑ i, x i = 0 := hCenter X hX
  have hySum : ∑ i, y i = 0 := by
    apply mul_left_cancel₀ ht
    rw [mul_zero, Finset.mul_sum]
    simp only [← hy]
    exact hCenter Y hY
  have hOuter (P : Fin 4 → A) : P 0 = 3 * (c * P 0) := by rw [← mul_assoc, hc, one_mul]
  have hXrep : X = Fin.cons (α := fun _ => A) (3 * p₀) (fun j => x j - p₀) := by
    apply funext
    refine Fin.cases (hOuter X) (fun i => ?_)
    simp only [Fin.cons_succ, x, add_sub_cancel_right]
  have hYrep : Y = Fin.cons (α := fun _ => A) (3 * q₀) (fun j => t * y j - q₀) := by
    apply funext
    refine Fin.cases (hOuter Y) (fun i => ?_)
    simp only [Fin.cons_succ, ← hy, add_sub_cancel_right]
  have hSmallDiff (i j : Fin 3) : Y i.succ - Y j.succ = t * (y i - y j) := by
    rw [mul_sub, ← hy, ← hy, add_sub_add_right_eq_sub]
  have hLargeDiff (i j : Fin 3) : X i.succ - X j.succ = x i - x j := by
    simp only [x, add_sub_add_right_eq_sub]
  have hProd (i : Fin 3) : triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i =
      t * triangleEdgeProduct x y i := by
    have hPair (i j : Fin 3) : (X i.succ - X j.succ) * (Y i.succ - Y j.succ) =
        t * ((x i - x j) * (y i - y j)) := by
      rw [hLargeDiff, hSmallDiff]
      ring
    fin_cases i
    · exact hPair 1 0
    · exact hPair 2 1
    · exact hPair 0 2
  have hLift (i : Fin 3) : (u i : A) ^ 2 = triangleEdgeProduct x y i := by
    apply mul_left_cancel₀ ht
    have he := hSq i
    rw [(hv i).1, mul_pow, ← pow_mul, Nat.mul_comm (n + s) 2, hProd] at he
    exact he
  let B := ∑ i, x i * y i
  let Q := algebraMap k A I - z ^ (2 * s) * B
  have hInner : (∑ i, x i * (t * y i)) = t * B := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hy₀ : (∑ i, t * y i) = 0 := by rw [← Finset.mul_sum, hySum, mul_zero]
  have hT : t = z ^ (2 * n) * z ^ (2 * s) := by rw [← pow_add, ← Nat.mul_add]
  have hC : 12 * (p₀ * q₀) = z ^ (2 * n) * Q := by
    have h := hI
    rw [hXrep, hYrep, four_centered_pairing x (fun i => t * y i) p₀ q₀ hxSum hy₀, hInner, hT] at h
    dsimp only [Q]
    linear_combination h
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z)
  have hQ : IsUnit Q := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit Q).mp
    change ρ (algebraMap k A I - z ^ (2 * s) * B) ≠ 0
    rw [map_sub, map_mul, map_pow, hzρ, zero_pow (show 2 * s ≠ 0 by omega), zero_mul, sub_zero]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (algebraMap k A I)).mpr
      ((isUnit_iff_ne_zero.mpr hI₀).map (algebraMap k A))
  have hTwelve : IsUnit (12 : A) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (12 : k) ≠ 0)).map (algebraMap k A))
  let q := hq₀.unit
  let d := (hTwelve.mul hq₀).unit
  let p := d⁻¹ * hQ.unit
  have hD : (d : A) = 12 * q₀ := (hTwelve.mul hq₀).unit_spec
  have hP : (d : A) * (p : A) = Q := by
    change (d : A) * (↑d⁻¹ * (hQ.unit : A)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul, hQ.unit_spec]
  have hP₀ : p₀ = z ^ (2 * n) * (p : A) := by
    apply mul_left_cancel₀ d.ne_zero
    calc
      (d : A) * p₀ = 12 * (p₀ * q₀) := by rw [hD]; ring
      _ = z ^ (2 * n) * Q := hC
      _ = (d : A) * (z ^ (2 * n) * (p : A)) := by rw [mul_left_comm, hP]
  refine ⟨s, u, x, y, p, q, hs, fun i => (hv i).1, hxSum, hySum, ?_, ?_, hLift, ?_⟩
  · rw [hXrep, hP₀]
  · rw [hYrep, hq₀.unit_spec]
  · have he : (12 * q₀) * (p : A) = Q := hD ▸ hP
    change 12 * ((p : A) * (q : A)) + z ^ (2 * s) * B = _
    rw [show (q : A) = q₀ from hq₀.unit_spec]
    dsimp only [Q] at he
    linear_combination he

end SaariVerification
