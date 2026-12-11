import SaariVerification.FiniteClosedAttachedCriticalFalse
import SaariVerification.FiniteClosedAttachedExteriorForces
import SaariVerification.FiniteClosedAttachedRelabel
import SaariVerification.FiniteTriangleCenteredDynamics
import SaariVerification.FourCenteredChiralPairing

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 5100 in
set_option maxHeartbeats 21900000 in
/-- The finite closed nontrue attached triangle is excluded for every
body order, using the exact inertial forces and conserved quantities. -/
theorem closed_attached_triangle_false {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) (π : Equiv.Perm (Fin 4)) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (π 0))) (ρ (S.x (π 1))) (ρ (S.x (π 2))) (ρ (S.x (π 3))) =
        ⟨true, false, false, false, false, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (π 0))) (ρ (S.y (π 1))) (ρ (S.y (π 2))) (ρ (S.y (π 3))) =
        ⟨false, false, false, true, true, true⟩ → False := by
  intro L t D ρ S hXmask hYmask
  letI : CharZero L := ⟨by
    intro m n h
    let C : K →+* L := HahnSeries.C
    have he : C (m : K) = C (n : K) := by simpa only [map_natCast] using h
    exact Nat.cast_injective (HahnSeries.C_injective he)⟩
  let F := K⟦X⟧
  let f := HahnSeries.ofPowerSeries ℤ K
  let z := (PowerSeries.X : F)
  let T := S.reindex π
  obtain ⟨s, d, u, hd, hds, hOrder, hTime, hFact⟩ := closed_attached_triangle_critical_profile
    N a ha I J U π S hXmask hYmask
  let r₀ (i : Fin 6) := ρ (S.edge i)
  have hSq0 (i : Fin 6) : r₀ i ^ 2 =
      ((ρ ∘ S.x) (fourPairs i).1 - (ρ ∘ S.x) (fourPairs i).2) *
      ((ρ ∘ S.y) (fourPairs i).1 - (ρ ∘ S.y) (fourPairs i).2) := by
    simpa only [map_mul, map_sub, map_pow] using
      (congrArg ρ (S.length_sq (fourPairs i).1 (fourPairs i).2)).symm
  obtain ⟨_, _, _, hLarge₀, hLarge₁, _, hLargeA, _, hOuter⟩ :=
    attached_triangle_reindexed_data π (ρ ∘ S.x) (ρ ∘ S.y) r₀ hSq0 hXmask hYmask
  have hr₀ : T.length 1 2 = z ^ s * (u 0 : F) := hFact 0
  have hr₁ : T.length 1 3 = z ^ s * (u 1 : F) := hFact 1
  have hr₂ : T.length 2 3 = z ^ s * (u 2 : F) := hFact 2
  have hr₃ : T.length 0 1 = z ^ d * (u 3 : F) := hFact 3
  have hUnit (v : F) (h : ρ v ≠ 0) : IsUnit v :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have hU₀ : IsUnit (T.x 2 - T.x 1) := hUnit _ (by rw [map_sub]; exact sub_ne_zero.mpr hLarge₀.symm)
  have hU₁ : IsUnit (T.x 3 - T.x 1) := hUnit _ (by rw [map_sub]; exact sub_ne_zero.mpr hLarge₁.symm)
  have hUA : IsUnit (T.y 0 - T.y 1) := hUnit _ (by rw [map_sub]; exact sub_ne_zero.mpr hLargeA)
  obtain ⟨v₀, hv₀, _⟩ := path_small_factor (z := z) (s := s) (T.x 2 - T.x 1) (T.y 2 - T.y 1) hU₀ (u 0)
    (by rw [← hr₀, ← T.length_symm 2 1]; exact T.length_sq 2 1)
  obtain ⟨v₁, hv₁, _⟩ := path_small_factor (z := z) (s := s) (T.x 3 - T.x 1) (T.y 3 - T.y 1) hU₁ (u 1)
    (by rw [← hr₁, ← T.length_symm 3 1]; exact T.length_sq 3 1)
  obtain ⟨vA, hvA, _⟩ := path_small_factor (z := z) (s := d) (T.y 0 - T.y 1) (T.x 0 - T.x 1) hUA (u 3)
    (by rw [← hr₃, mul_comm]; exact T.length_sq 0 1)
  let P := f ∘ T.x
  let Q := f ∘ T.y
  let p := P 0 / 3
  let q := Q 0 / 3
  let X (i : Fin 3) := P i.succ + p
  let Y (i : Fin 3) := Q i.succ + q
  let W (i j : Fin 4) := (f (T.length i j))⁻¹
  let r (i : Fin 3) := f (![T.length 1 2, T.length 2 3, T.length 1 3] i)
  let β : Fin 3 → K := ![ρ (u 0 : F), ρ (u 2 : F), ρ (u 1 : F)]
  let rA := f (T.length 0 1)
  let A := ρ (vA : F)
  let B := ρ (T.y 0 - T.y 1)
  let βA := ρ (u 3 : F)
  have hβA : βA ≠ 0 := ((u 3).map ρ.toMonoidHom).ne_zero
  have hβ (i : Fin 3) : β i ≠ 0 := by
    fin_cases i
    · exact ((u 0).map ρ.toMonoidHom).ne_zero
    · exact ((u 2).map ρ.toMonoidHom).ne_zero
    · exact ((u 1).map ρ.toMonoidHom).ne_zero
  have hMon (m : ℕ) (v : F) : LaurentTermAt (f (z ^ m * v)) (m : ℤ) (ρ v) := by
    have he := laurent_zpow_mul_powerSeries_coeff (K := K) (m : ℤ) v
    have hz : f z = t := PowerSeries.coe_X
    rw [map_mul f, map_pow f, hz, ← zpow_natCast]
    exact ⟨(LaurentTermAt.of_coeffs he.1).lower, he.2⟩
  have hReg (v : F) : LaurentTermAt (f v) 0 (ρ v) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero] using hMon 0 v
  have hThree : LaurentTermAt (3 : L) 0 (3 : K) := by
    simpa only [L, ← HahnSeries.C_apply, map_ofNat] using LaurentTermAt.const (3 : K)
  have hThree₀ : (3 : L) ≠ 0 := hThree.ne_zero (by norm_num)
  have hFour : LaurentTermAt (4 : L) 0 (4 : K) := by
    simpa only [L, ← HahnSeries.C_apply, map_ofNat] using LaurentTermAt.const (4 : K)
  have hThird := hThree.inv (by norm_num : (3 : K) ≠ 0)
  have hp : LaurentTermAt p 0 (ρ (T.x 0) / 3) := by
    simpa only [p, P, Function.comp_apply, div_eq_mul_inv, neg_zero, add_zero] using (hReg (T.x 0)).mul hThird
  have hq : LaurentTermAt q 0 (ρ (T.y 0) / 3) := by
    simpa only [q, Q, Function.comp_apply, div_eq_mul_inv, neg_zero, add_zero] using (hReg (T.y 0)).mul hThird
  have hPx : P 0 = 3 * p := by
    dsimp only [p]
    field_simp [hThree₀] <;> ring
  have hQy : Q 0 = 3 * q := by
    dsimp only [q]
    field_simp [hThree₀] <;> ring
  have hPos (R : Fin 4 → L) (w : L) (h : R 0 = 3 * w) :
      R = Fin.cons (α := fun _ => L) (3 * w) (fun i => R i.succ + w - w) := by
    funext i
    refine Fin.cases h (fun j => ?_) i
    change R j.succ = R j.succ + w - w
    ring
  have hSX : P = Fin.cons (α := fun _ => L) (3 * p) (fun i => X i - p) := hPos P p hPx
  have hSY : Q = Fin.cons (α := fun _ => L) (3 * q) (fun i => Y i - q) := hPos Q q hQy
  have hCentered (R : Fin 4 → F) (w : L) (h : f (R 0) = 3 * w) (hR : ∑ i, R i = 0) :
      (∑ i : Fin 3, (f (R i.succ) + w)) = 0 := by
    have he := congrArg f hR
    rw [map_sum f, Fin.sum_univ_succ, h, Fin.sum_univ_three, map_zero] at he
    rw [Fin.sum_univ_three]
    linear_combination he
  have hCX : ∑ i, X i = 0 := hCentered T.x p hPx T.centered_x
  have hCY : ∑ i, Y i = 0 := hCentered T.y q hQy T.centered_y
  let x (i : Fin 3) := ρ (T.x i.succ) + ρ (T.x 0) / 3
  let y (i : Fin 3) := (Y i).coeff (2 * (s : ℤ))
  have hX (i : Fin 3) : LaurentTermAt (X i) 0 (x i) := (hReg (T.x i.succ)).add hp
  have hD₀ : LaurentTermAt (Y 1 - Y 0) (2 * (s : ℤ)) (ρ (v₀ : F)) := by
    change LaurentTermAt (f (T.y 2) + q - (f (T.y 1) + q)) _ _
    rw [add_sub_add_right_eq_sub, ← map_sub f, hv₀]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * s) (v₀ : F)
  have hD₁ : LaurentTermAt (Y 2 - Y 0) (2 * (s : ℤ)) (ρ (v₁ : F)) := by
    change LaurentTermAt (f (T.y 3) + q - (f (T.y 1) + q)) _ _
    rw [add_sub_add_right_eq_sub, ← map_sub f, hv₁]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * s) (v₁ : F)
  have hD₂ : LaurentTermAt (Y 0) (2 * (s : ℤ)) (-(ρ (v₀ : F) + ρ (v₁ : F)) / 3) := by
    have h := ((hD₀.add hD₁).neg.mul hThird)
    have he : -((Y 1 - Y 0) + (Y 2 - Y 0)) * (3 : L)⁻¹ = Y 0 := by
      rw [Fin.sum_univ_three] at hCY
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hThree₀).mpr
      linear_combination -hCY
    rw [he] at h
    simpa only [neg_zero, add_zero, div_eq_mul_inv] using h
  have hY (i : Fin 3) : LaurentTermAt (Y i) (2 * (s : ℤ)) (y i) := by
    fin_cases i
    · exact ⟨hD₂.lower, rfl⟩
    · have h := hD₀.add hD₂
      rw [sub_add_cancel] at h
      exact ⟨h.lower, rfl⟩
    · have h := hD₁.add hD₂
      rw [sub_add_cancel] at h
      exact ⟨h.lower, rfl⟩
  have hR (i : Fin 3) : LaurentTermAt (r i) (s : ℤ) (β i) := by
    fin_cases i
    · change LaurentTermAt (f (T.length 1 2)) _ (ρ (u 0 : F))
      rw [hr₀]
      exact hMon _ _
    · change LaurentTermAt (f (T.length 2 3)) _ (ρ (u 2 : F))
      rw [hr₂]
      exact hMon _ _
    · change LaurentTermAt (f (T.length 1 3)) _ (ρ (u 1 : F))
      rw [hr₁]
      exact hMon _ _
  have hRA : LaurentTermAt rA (d : ℤ) βA := by
    change LaurentTermAt (f (T.length 0 1)) _ _
    rw [hr₃]
    exact hMon _ _
  have hInside (i j : Fin 3) : (X i - X j) * (Y i - Y j) = f (T.length i.succ j.succ) ^ 2 := by
    change (f (T.x i.succ) + p - (f (T.x j.succ) + p)) *
      (f (T.y i.succ) + q - (f (T.y j.succ) + q)) = _
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← map_sub f, ← map_sub f,
      ← map_mul f, T.length_sq, map_pow f]
  have hsR (i : Fin 3) : triangleEdgeProduct X Y i = (r i) ^ 2 := by
    fin_cases i
    · exact (hInside 1 0).trans (congrArg (fun v : F => (f v) ^ 2) (T.length_symm 2 1))
    · exact (hInside 2 1).trans (congrArg (fun v : F => (f v) ^ 2) (T.length_symm 3 2))
    · exact hInside 0 2
  let XA (i : Fin 3) := 4 * p - X i
  let YA (i : Fin 3) := 4 * q - Y i
  have hXA (i : Fin 3) : XA i = f (T.x 0 - T.x i.succ) := by
    rw [map_sub f]
    change 4 * p - (P i.succ + p) = P 0 - P i.succ
    rw [hPx]
    ring
  have hYA (i : Fin 3) : YA i = f (T.y 0 - T.y i.succ) := by
    rw [map_sub f]
    change 4 * q - (Q i.succ + q) = Q 0 - Q i.succ
    rw [hQy]
    ring
  have hA : LaurentTermAt (XA 0) (2 * (d : ℤ)) A := by
    rw [hXA]
    change LaurentTermAt (f (T.x 0 - T.x 1)) _ _
    rw [hvA]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * d) (vA : F)
  have hB : LaurentTermAt (YA 0) 0 B := by rw [hYA]; exact hReg _
  have hBA : A * B = βA ^ 2 := by
    have he := (hA.mul hB).coeff
    have hu : XA 0 * YA 0 = rA ^ 2 := by
      rw [hXA, hYA, ← map_mul f, T.length_sq, map_pow f]
      rfl
    rw [add_zero, hu, hRA.sq.coeff] at he
    exact he.symm
  have hQ₀ : LaurentTermAt q 0 (B / 4) := by
    have h : (Y 0).coeff 0 = 0 := ((hY 0).earlier (by omega : 0 < 2 * (s : ℤ))).coeff
    have he := hB.coeff
    change (4 * q - Y 0).coeff 0 = B at he
    have h4q : ((4 : L) * q).coeff 0 = 4 * (ρ (T.y 0) / 3) := (hFour.mul hq).coeff
    rw [HahnSeries.coeff_sub, h, sub_zero, h4q] at he
    refine ⟨hq.lower, (eq_div_iff (by norm_num : (4 : K) ≠ 0)).mpr ?_⟩
    linear_combination he + 4 * hq.coeff
  have hW (i j : Fin 4) : W i j = W j i := congrArg (fun v : F => (f v)⁻¹) (T.length_symm i j)
  have h20 : W 3 1 = (r 2)⁻¹ := hW 3 1
  let EP (i : Fin 3) := XA i * W 0 i.succ ^ 3
  let EQ (i : Fin 3) := YA i * W 0 i.succ ^ 3
  obtain ⟨hDP, hFX⟩ := finite_triangle_centered_field_acceleration D P X p hSX W hW
    (fun i => (r i)⁻¹) rfl rfl h20 T.acceleration_x
  obtain ⟨hDQ, hFY⟩ := finite_triangle_centered_field_acceleration D Q Y q hSY W hW
    (fun i => (r i)⁻¹) rfl rfl h20 T.acceleration_y
  let E (i : Fin 3) := EP i - (∑ j, EP j) / 3
  let H (i : Fin 3) := EQ i - (∑ j, EQ j) / 3
  have hEP₀ : LaurentTermAt (EP 0) (-(d : ℤ)) (A * βA⁻¹ ^ 3) := by
    convert hA.mul (hRA.inv hβA).cube using 1
    omega
  have hEQ₀ : LaurentTermAt (EQ 0) (-3 * (d : ℤ)) (B * βA⁻¹ ^ 3) := by
    simpa only [EQ, zero_add, mul_neg, neg_mul] using hB.mul (hRA.inv hβA).cube
  have hOuterUnit (j : Fin 2) : IsUnit (T.edge (![1, 2] j)) := by
    apply hUnit
    change ρ ((S.reindex π).edge (![1, 2] j)) ≠ 0
    rw [edge_reindex]
    exact hOuter j
  let Q₀ := (hOuterUnit 0).unit
  let Q₁ := (hOuterUnit 1).unit
  have hNU₀ : ρ (T.length 0 2) ≠ 0 := ((hOuterUnit 0).map ρ).ne_zero
  have hNU₁ : ρ (T.length 0 3) ≠ 0 := ((hOuterUnit 1).map ρ).ne_zero
  have hOut (v q₀ : F) (h : ρ q₀ ≠ 0) : LaurentTermAt (f v * (f q₀)⁻¹ ^ 3) 0
      ((f v * (f q₀)⁻¹ ^ 3).coeff 0) := by
    have hL := (hReg v).mul (((hReg q₀).inv h).cube)
    exact ⟨hL.lower, rfl⟩
  have hEP₁ : LaurentTermAt (EP 1) 0 ((EP 1).coeff 0) := by
    dsimp only [EP]
    rw [hXA]
    exact hOut _ _ hNU₀
  have hEP₂ : LaurentTermAt (EP 2) 0 ((EP 2).coeff 0) := by
    dsimp only [EP]
    rw [hXA]
    exact hOut _ _ hNU₁
  have hEQ₁ : LaurentTermAt (EQ 1) 0 ((EQ 1).coeff 0) := by
    dsimp only [EQ]
    rw [hYA]
    exact hOut _ _ hNU₀
  have hEQ₂ : LaurentTermAt (EQ 2) 0 ((EQ 2).coeff 0) := by
    dsimp only [EQ]
    rw [hYA]
    exact hOut _ _ hNU₁
  obtain ⟨hpAcc, hE⟩ := attached_exterior_force_terms (-(d : ℤ)) (by omega) EP _ hEP₀ hEP₁ hEP₂
  obtain ⟨hqAcc, hH⟩ := attached_exterior_force_terms (-3 * (d : ℤ)) (by omega) EQ _ hEQ₀ hEQ₁ hEQ₂
  have hOrderZ : (3 * (d : ℤ)) = (s : ℤ) := by exact_mod_cast hOrder
  rw [neg_mul, hOrderZ] at hqAcc hH
  have hpAcc' : LaurentTermAt (D (D p)) (-(d : ℤ)) (-(A * βA⁻¹ ^ 3) / 3) := by
    rw [hDP]
    exact hpAcc
  have hqAcc' : LaurentTermAt (D (D q)) (-(s : ℤ)) (-(B * βA⁻¹ ^ 3) / 3) := by
    rw [hDQ]
    exact hqAcc
  let U₀ : F := algebraMap k F U - ((↑Q₀⁻¹ : F) + (↑Q₁⁻¹ : F))
  have hPot : f U₀ = (∑ i, (r i)⁻¹) + rA⁻¹ := by
    have he := T.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at he
    change (f (T.length 0 1))⁻¹ + ((f (T.length 0 2))⁻¹ + ((f (T.length 0 3))⁻¹ +
      ((f (T.length 1 2))⁻¹ + ((f (T.length 1 3))⁻¹ + (f (T.length 2 3))⁻¹)))) = algebraMap k L U at he
    rw [Fin.sum_univ_three]
    dsimp only [U₀]
    simp only [map_sub f, map_add f, map_units_inv]
    change algebraMap k L U - ((f (T.length 0 2))⁻¹ + (f (T.length 0 3))⁻¹) =
      (f (T.length 1 2))⁻¹ + (f (T.length 2 3))⁻¹ + (f (T.length 1 3))⁻¹ + (f (T.length 0 1))⁻¹
    linear_combination -he
  obtain ⟨_, hJ⟩ := four_centered_chiral_pairings D X Y p q I J hCX hCY
    (by rw [← hSX, ← hSY]; exact T.moment) (by rw [← hSX, ← hSY]; exact T.angular)
  let η := -(algebraMap k K J) / 2
  have hJ' : 12 * (D p * q) + ∑ i, Y i * D (X i) = HahnSeries.single 0 η := by
    have he : 12 * (D p * q) + ∑ i, D (X i) * Y i = -(algebraMap k L J) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : L) ≠ 0)).mpr
      linear_combination hJ
    simp_rw [mul_comm (Y _) (D (X _))]
    rw [he]
    let C₀ : K →+* L := HahnSeries.C
    have hMap : algebraMap k L J = C₀ (algebraMap k K J) := by
      simp only [C₀, L, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    rw [hMap, ← map_neg C₀, ← map_ofNat C₀ 2, ← map_div₀ C₀]
    rfl
  exact closed_attached_critical_centered_false (k := k) (N : ℤ) (s : ℤ) (d : ℤ) (by exact_mod_cast hd)
    hOrderZ (by exact_mod_cast hTime) a ha X Y E H x y (fun i => _ ) β p q rA (f U₀) r A B βA η hβA
    hβ hR hX hY hCX hsR hRA hBA ⟨hp.lower, rfl⟩ hQ₀ hA (fun i => hE i)
    ⟨(hReg U₀).lower, rfl⟩ hPot hpAcc' hqAcc' hH
    (by intro i; simpa only [E, EP, XA, add_sub_assoc] using hFX i)
    (by intro i; simpa only [H, EQ, YA, add_sub_assoc] using hFY i) hJ'

end

end SaariVerification.FiniteLaurentNewtonianSystem
