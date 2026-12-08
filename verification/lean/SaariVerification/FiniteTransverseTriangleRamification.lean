import SaariVerification.FiniteTriangleCenteredDynamics
import SaariVerification.MonomialTimeCoefficientRecurrence
import SaariVerification.PowerSeriesSupportedSubring

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

private theorem triangle_weighted_force_mem_subring {A : Type*} [CommRing A]
    (S : Subring A) (w p : Fin 3 → A) (hw : ∀ i, w i ∈ S) (hp : ∀ i, p i ∈ S) (i : Fin 3) :
    triangleWeightedForce w p i ∈ S := by
  have h (i j l : Fin 3) : (p i - p j) * w l ∈ S := S.mul_mem (S.sub_mem (hp i) (hp j)) (hw l)
  fin_cases i
  · exact S.add_mem (h 1 0 0) (h 2 0 2)
  · exact S.add_mem (h 0 1 0) (h 2 1 1)
  · exact S.add_mem (h 1 2 1) (h 0 2 2)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 14000000 in
/-- The centered transverse triangle equations force every regular
coordinate and signed length to have support only at multiples of `n`. -/
theorem finite_transverse_triangle_powerSeries_supported {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (a : K) (ha : a ≠ 0) (u e : Fin 3 → K⟦X⟧ˣ)
    (x y : Fin 3 → K⟦X⟧) (wPlus wMinus : K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let N := 2 * n
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let cPlus (i : Fin 3) := 4 * wPlus - x i
    let cMinus (i : Fin 3) := 4 * wMinus - z ^ N * y i
    let G (c : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ * (∑ i, c i * (↑(e i)⁻¹ : A) ^ 3))
    (∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) →
    (∀ i, (e i : A) ^ 2 = cPlus i * cMinus i) →
    (∀ i, D (D (f (x i))) = (t ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) +
      f (triangleCenteredExteriorForce (k := k) e cPlus i)) →
    (∀ i, D (D (f (z ^ N * y i))) = (t ^ n)⁻¹ * f (triangleLiftedForce u y i) +
      f (triangleCenteredExteriorForce (k := k) e cMinus i)) →
    D (D (f wPlus)) = f (G cPlus) → D (D (f wMinus)) = f (G cMinus) →
    ∀ j, let S := supportedPowerSeriesThrough K n j
    (∀ i, x i ∈ S) ∧ (∀ i, y i ∈ S) ∧ wPlus ∈ S ∧ wMinus ∈ S ∧
      (∀ i, (u i : A) ∈ S) ∧ (∀ i, (↑(u i)⁻¹ : A) ∈ S) ∧
      (∀ i, (e i : A) ∈ S) ∧ (∀ i, (↑(e i)⁻¹ : A) ∈ S) := by
  intro A L z f t N D cPlus cMinus G hU hE hX hY hWP hWM
  let S := supportedPowerSeriesThrough K n
  let P (j : ℕ) := (∀ i, x i ∈ S j) ∧ (∀ i, y i ∈ S j) ∧ wPlus ∈ S j ∧ wMinus ∈ S j ∧
    (∀ i, (u i : A) ∈ S j) ∧ (∀ i, (↑(u i)⁻¹ : A) ∈ S j) ∧
    (∀ i, (e i : A) ∈ S j) ∧ (∀ i, (↑(e i)⁻¹ : A) ∈ S j)
  change ∀ j, P j
  have hnN : n ∣ N := ⟨2, by dsimp only [N]; omega⟩
  have hn3 : n ∣ 3 * n := ⟨3, by omega⟩
  have hn4 : n ∣ 4 * n := ⟨4, by omega⟩
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : f z = t := PowerSeries.coe_X
  have hOuter (j : ℕ) (w : A) (hw : w ∈ S j) (p : Fin 3 → A) (hp : ∀ i, p i ∈ S j)
      (d : ℕ) (hd : n ∣ d) (i : Fin 3) : 4 * w - z ^ d * p i ∈ S j :=
    (S j).sub_mem ((S j).mul_mem (ofNat_mem (S j) 4) hw)
      (powerSeries_monomial_mul_mem_supportedThrough hd (hp i))
  let F (b : ℕ) (p c : Fin 3 → A) (i : Fin 3) :=
    triangleLiftedForce u p i + z ^ b * triangleCenteredExteriorForce (k := k) e c i
  have hG (j : ℕ) (c : Fin 3 → A) (hc : ∀ i, c i ∈ S j)
      (he : ∀ i, (↑(e i)⁻¹ : A) ∈ S j) : G c ∈ S j := by
    have hC : algebraMap k A (3 : k)⁻¹ ∈ S j := by
      rw [PowerSeries.algebraMap_apply]
      exact powerSeries_constant_mem_supportedThrough n j _
    exact (S j).neg_mem ((S j).mul_mem hC ((S j).sum_mem (fun i _ =>
      (S j).mul_mem (hc i) ((S j).pow_mem (he i) 3))))
  have hF (j b : ℕ) (hb : n ∣ b) (p c : Fin 3 → A)
      (hp : ∀ i, p i ∈ S j) (hc : ∀ i, c i ∈ S j)
      (hu : ∀ i, (↑(u i)⁻¹ : A) ∈ S j) (he : ∀ i, (↑(e i)⁻¹ : A) ∈ S j)
      (i : Fin 3) : F b p c i ∈ S j := by
    have hInside : triangleLiftedForce u p i ∈ S j :=
      triangle_weighted_force_mem_subring (S j) _ p (fun l => (S j).pow_mem (hu l) 3) hp i
    have hOutside : triangleCenteredExteriorForce (k := k) e c i =
        c i * (↑(e i)⁻¹ : A) ^ 3 + G c := by
      change c i * (↑(e i)⁻¹ : A) ^ 3 - (algebraMap k A (3 : k)⁻¹ *
        (∑ j, c j * (↑(e j)⁻¹ : A) ^ 3)) = _
      exact sub_eq_add_neg _ _
    have hExt : triangleCenteredExteriorForce (k := k) e c i ∈ S j := by
      rw [hOutside]
      exact (S j).add_mem ((S j).mul_mem (hc i) ((S j).pow_mem (he i) 3)) (hG j c hc he)
    exact (S j).add_mem hInside (powerSeries_monomial_mul_mem_supportedThrough hb hExt)
  have hScale (b : ℕ) (p c : Fin 3 → A) (l : A) (i : Fin 3)
      (h : D (D (f l)) = (t ^ b)⁻¹ * f (triangleLiftedForce u p i) +
        f (triangleCenteredExteriorForce (k := k) e c i)) :
      f (F b p c i) = t ^ b * D (D (f l)) := by
    dsimp only [F]
    rw [map_add f, map_mul f, map_pow f, hz, h, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]
  have hFX (i : Fin 3) : f (F (3 * n) x cPlus i) = t ^ (3 * n) * D (D (f (z ^ 0 * x i))) := by
    rw [pow_zero, one_mul]
    exact hScale (3 * n) x cPlus (x i) i (hX i)
  have hFY (i : Fin 3) : f (F n y cMinus i) = t ^ n * D (D (f (z ^ N * y i))) :=
    hScale n y cMinus (z ^ N * y i) i (hY i)
  have hGW (w : A) (c : Fin 3 → A) (h : D (D (f w)) = f (G c)) :
      f (G c) = t ^ 0 * D (D (f (z ^ 0 * w))) := by
    rw [pow_zero, pow_zero, one_mul, one_mul, h]
  intro j
  induction j using Nat.strong_induction_on with
  | h j previous =>
    have hLower (p : A) (hp : ∀ i < j, p ∈ S i) (i : ℕ) (hi : i < j) (hni : ¬ n ∣ i) :
        coeff K i p = 0 := hp i hi i le_rfl hni
    have hEarlier (i : ℕ) (hi : i < j) :
        (∀ l, F (3 * n) x cPlus l ∈ S i) ∧ (∀ l, F n y cMinus l ∈ S i) ∧
          G cPlus ∈ S i ∧ G cMinus ∈ S i := by
      obtain ⟨hx, hy, hwP, hwM, _, huInv, _, heInv⟩ := previous i hi
      have hp (l : Fin 3) : cPlus l ∈ S i := by
        simpa only [pow_zero, one_mul] using hOuter i wPlus hwP x hx 0 (dvd_zero n) l
      have hm (l : Fin 3) : cMinus l ∈ S i := hOuter i wMinus hwM y hy N hnN l
      exact ⟨hF i (3 * n) hn3 x cPlus hx hp huInv heInv,
        hF i n (dvd_refl n) y cMinus hy hm huInv heInv, hG i cPlus hp heInv, hG i cMinus hm heInv⟩
    have hPosition (b d δ : ℕ) (hb : b + d + δ = 2 * N) (hd : n ∣ d) (hδ : n ∣ δ) (hδ₀ : 0 < δ)
        (p q : A) (hp : ∀ i < j, p ∈ S i) (hq : ∀ i < j, q ∈ S i)
        (h : f q = t ^ b * D (D (f (z ^ d * p)))) : p ∈ S j :=
      powerSeries_mem_supportedThrough_of_coeff (hLower p hp) (fun hj =>
        monomial_time_acceleration_coefficient_zero_of_nonmultiple (k := k) N b d δ n j hb hδ₀
          hδ hnN hd hj a ha p q (hLower q hq) h)
    have hx (l : Fin 3) : x l ∈ S j :=
      hPosition (3 * n) 0 n (by dsimp only [N]; omega) (dvd_zero n) (dvd_refl n) hn
        (x l) (F (3 * n) x cPlus l) (fun i hi => (previous i hi).1 l) (fun i hi => (hEarlier i hi).1 l) (hFX l)
    have hy (l : Fin 3) : y l ∈ S j :=
      hPosition n N n (by dsimp only [N]; omega) hnN (dvd_refl n) hn
        (y l) (F n y cMinus l) (fun i hi => (previous i hi).2.1 l) (fun i hi => (hEarlier i hi).2.1 l) (hFY l)
    have hwp : wPlus ∈ S j :=
      hPosition 0 0 (4 * n) (by dsimp only [N]; omega) (dvd_zero n) hn4 (by omega)
        wPlus (G cPlus) (fun i hi => (previous i hi).2.2.1) (fun i hi => (hEarlier i hi).2.2.1) (hGW wPlus cPlus hWP)
    have hwm : wMinus ∈ S j :=
      hPosition 0 0 (4 * n) (by dsimp only [N]; omega) (dvd_zero n) hn4 (by omega)
        wMinus (G cMinus) (fun i hi => (previous i hi).2.2.2.1) (fun i hi => (hEarlier i hi).2.2.2) (hGW wMinus cMinus hWM)
    have huSq (l : Fin 3) : (u l : A) ^ 2 ∈ S j := by
      rw [hU, triangle_edge_product_eq_circular_differences]
      have hc (p : Fin 3 → A) (hp : ∀ i, p i ∈ S j) (i : Fin 3) :
          triangleCircularDifferences p i ∈ S j := by
        fin_cases i <;> exact (S j).sub_mem (hp _) (hp _)
      exact (S j).mul_mem (hc x hx l) (hc y hy l)
    have heSq (l : Fin 3) : (e l : A) ^ 2 ∈ S j := by
      rw [hE]
      apply (S j).mul_mem
      · simpa only [pow_zero, one_mul] using hOuter j wPlus hwp x hx 0 (dvd_zero n) l
      · exact hOuter j wMinus hwm y hy N hnN l
    have huBoth (l : Fin 3) := powerSeries_unit_mem_supportedThrough_of_square (u l)
      (hLower _ (fun i hi => (previous i hi).2.2.2.2.1 l))
      (hLower _ (fun i hi => (previous i hi).2.2.2.2.2.1 l)) (huSq l)
    have heBoth (l : Fin 3) := powerSeries_unit_mem_supportedThrough_of_square (e l)
      (hLower _ (fun i hi => (previous i hi).2.2.2.2.2.2.1 l))
      (hLower _ (fun i hi => (previous i hi).2.2.2.2.2.2.2 l)) (heSq l)
    exact ⟨hx, hy, hwp, hwm, fun l => (huBoth l).1, fun l => (huBoth l).2,
      fun l => (heBoth l).1, fun l => (heBoth l).2⟩

end

end SaariVerification
