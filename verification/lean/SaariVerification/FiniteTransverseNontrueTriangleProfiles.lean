import SaariVerification.FiniteCubicTriangleCentered
import SaariVerification.FiniteTransverseNontrueTriangleNewtonian
import SaariVerification.FiniteTransverseTriangleBodyResonance
import SaariVerification.Newtonian

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8500000 in
/-- A finite transverse nontrue triangle on a varying distance curve has
one of the three noncubic reciprocal profiles. -/
theorem finite_transverse_nontrue_triangle_non_cubic_profiles {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (X Y : Fin 4 → K⟦X⟧)
    (R : Fin 4 → Fin 4 → K⟦X⟧) (I U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let ρ := PowerSeries.constantCoeff K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    (∀ i j, R i j = R j i) →
    (∀ i j, i ≠ j → R i j ≠ 0) →
    (∀ i j, (X i - X j) * (Y i - Y j) = R i j ^ 2) →
    (∀ i j : Fin 3, i ≠ j → IsUnit (X i.succ - X j.succ)) →
    (∀ i j : Fin 3, i ≠ j → ρ (R i.succ j.succ) = 0) →
    (∀ i : Fin 3, IsUnit (R 0 i.succ)) →
    (∃ i : Fin 3, ρ (R 0 i.succ) ∉ (algebraMap k K).range) →
    (∑ i, X i) = 0 → (∑ i, Y i) = 0 →
    (∀ i, D (D (X i : L)) = ∑ j, ((X j : L) - X i) * (↑(R i j) : L)⁻¹ ^ 3) →
    (∀ i, D (D (Y i : L)) = ∑ j, ((Y j : L) - Y i) * (↑(R i j) : L)⁻¹ ^ 3) →
    (∑ i, (X i : L) * Y i) = algebraMap k L I →
    (∑ e : Fin 6, (↑(R (fourPairs e).1 (fourPairs e).2) : L)⁻¹) = algebraMap k L U →
    ∃ (n : ℕ) (u : Fin 3 → Aˣ), 0 < n ∧ 2 * n = N ∧
      R 1 2 = PowerSeries.X ^ n * (u 0 : A) ∧
      R 2 3 = PowerSeries.X ^ n * (u 1 : A) ∧
      R 3 1 = PowerSeries.X ^ n * (u 2 : A) ∧
      let z (i : Fin 3) := (ρ (u i : A))⁻¹
      let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
      let s := z 0 * z 1 * z 2
      q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := by
  intro A L ρ t D hSym hNZ hSquare hLarge hZero hExterior hVar hX hY hFX hFY hMoment hU
  let f := HahnSeries.ofPowerSeries ℤ K
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let e (i : Fin 3) := (hExterior i).unit
  have hE (i : Fin 3) : (e i : A) = R 0 i.succ := (hExterior i).unit_spec
  let r : Fin 3 → A := ![R 2 1, R 3 2, R 1 3]
  have hr₀ : r 0 = R 1 2 := hSym _ _
  have hr₁ : r 1 = R 2 3 := hSym _ _
  have hr₂ : r 2 = R 3 1 := hSym _ _
  have hRne (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact hNZ 2 1 (by decide)
    · exact hNZ 3 2 (by decide)
    · exact hNZ 1 3 (by decide)
  have hRzero (i : Fin 3) : IsLocalRing.residue A (r i) = 0 := by
    let b : IsLocalRing.ResidueField A ≃+* K := PowerSeries.residueFieldOfPowerSeries
    apply b.injective
    rw [map_zero]
    change ρ (r i) = 0
    fin_cases i
    · exact hZero 1 0 (by decide)
    · exact hZero 2 1 (by decide)
    · exact hZero 0 2 (by decide)
  have hLengths (i : Fin 3) : r i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i := by
    fin_cases i
    · exact (hSquare 2 1).symm
    · exact (hSquare 3 2).symm
    · exact (hSquare 1 3).symm
  have hSum : (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k L U := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hE, hE, hE, hr₀, hr₁, hr₂, hSym 3 1]
    change ((f (R 1 2))⁻¹ + (f (R 2 3))⁻¹ + (f (R 1 3))⁻¹) +
      ((f (R 0 1))⁻¹ + (f (R 0 2))⁻¹ + (f (R 0 3))⁻¹) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hU
    change (f (R 0 1))⁻¹ + ((f (R 0 2))⁻¹ + ((f (R 0 3))⁻¹ +
      ((f (R 1 2))⁻¹ + ((f (R 1 3))⁻¹ + (f (R 2 3))⁻¹)))) = _ at hU
    linear_combination hU
  have hPot : (∑ i, (f (r i))⁻¹) ∈ f.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    rw [map_sub f, map_sum f]
    simp only [map_units_inv]
    change algebraMap k L U - (∑ i, (f (e i : A))⁻¹) = _
    linear_combination -hSum
  let c := (Units.mk0 a ha).map (PowerSeries.C K).toMonoidHom
  have hc : HahnSeries.ofPowerSeries ℤ K (c : A) = HahnSeries.C a :=
    HahnSeries.ofPowerSeries_C (Γ := ℤ) a
  let W (i j : Fin 4) : L := (f (R i j))⁻¹
  have hW (i j : Fin 4) : W i j = W j i := by simp only [W, hSym i j]
  obtain ⟨n, u, x, y, hn, hN, hr, hCX, hCY, hXR, hYR, hSq, hFx, hFy⟩ :=
    finite_transverse_nontrue_triangle_centered_newtonian (k := k) N c X Y r
      hX hY hRne hRzero hLarge hLengths e W hW hPot
      (fun i => by rw [hE]) (by rw [hr₀]) (by rw [hr₁]) (by rw [hr₂])
      (by simpa only [← hc, D, t, W] using hFX) (by simpa only [← hc, D, t, W] using hFY)
  let p := (PowerSeries.X : A)
  let wX := algebraMap k A (3 : k)⁻¹ * X 0
  let wY := algebraMap k A (3 : k)⁻¹ * Y 0
  let z (i : Fin 3) := (ρ (u i : A))⁻¹
  have hN' : (N : ℤ) = 2 * (n : ℤ) := by exact_mod_cast hN.symm
  obtain ⟨V, hV⟩ := hPot
  have hp : f p = t := PowerSeries.coe_X
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hInner : (∑ i, z i) = 0 := by
    have hTerm (i : Fin 3) : f (↑(u i)⁻¹ : A) = t ^ n * (f (r i))⁻¹ := by
      rw [hr i, map_mul f, map_pow f, hp, map_units_inv f, mul_inv_rev, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero n ht), mul_one]
    have hLead : (∑ i, (↑(u i)⁻¹ : A)) = p ^ n * V := by
      apply hf
      rw [map_sum f, map_mul f, map_pow f, hp, hV, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hTerm i)
    simpa only [map_sum, map_mul, map_pow, map_units_inv, PowerSeries.constantCoeff_X,
      zero_pow hn.ne', zero_mul, z, p, ρ] using congrArg ρ hLead
  let eX := triangleCenteredExteriorForce (k := k) e (fun j => 4 * wX - x j)
  let eY := triangleCenteredExteriorForce (k := k) e (fun j => 4 * wY - p ^ (2 * n) * y j)
  have hInverse (m : ℕ) : ((HahnSeries.single 1 1 : L) ^ m)⁻¹ =
      (HahnSeries.single 1 1 : L) ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast]
  have hExp : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  have hSmall (i : Fin 3) : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ (2 * n) * y i) =
      (HahnSeries.single 1 1 : L) ^ (2 * (n : ℤ)) * HahnSeries.ofPowerSeries ℤ K (y i) := by
    change f (p ^ (2 * n) * y i) = t ^ (2 * (n : ℤ)) * f (y i)
    rw [← hExp, zpow_natCast, map_mul f, map_pow f, hp]
  obtain ⟨hProfiles, hCancel⟩ :=
    transverse_triangle_reciprocal_profiles_of_centered_equations (k := k) n hn a ha u x y eX eY hSq
      hInner
      (by simpa only [hc, hN', hInverse, Nat.cast_mul, Nat.cast_ofNat, neg_mul] using hFx)
      (by simpa only [hc, hN', hSmall, hInverse] using hFy)
  refine ⟨n, u, hn, hN, hr₀.symm.trans (hr 0), hr₁.symm.trans (hr 1), hr₂.symm.trans (hr 2), ?_⟩
  rcases hProfiles with hCubic | hOther
  · exfalso
    have hMomentA : (∑ i, X i * Y i) = algebraMap k A I := by
      apply hf
      simpa only [map_sum f, map_mul f] using hMoment
    have hOuterSq (i : Fin 3) : (e i : A) ^ 2 = (4 * wX - x i) * (4 * wY - p ^ (2 * n) * y i) := by
      rw [hE, ← hSquare, hXR, hYR, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, Fin.cons_succ]
      ring
    have hSum' : (∑ i, (f (p ^ n * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k L U := by
      simp_rw [hr] at hSum
      exact hSum
    have hConst := finite_cubic_triangle_centered_exterior_lengths_constant n hn u e x y wX wY
      I U hI hCX hCY hSq hInner (hCancel hCubic) hCubic
      (by rw [← hXR, ← hYR]; exact hMomentA) hOuterSq hSum'
    obtain ⟨i, hi⟩ := hVar
    exact hi (by simpa only [hE] using hConst i)
  · exact hOther

end

end SaariVerification
