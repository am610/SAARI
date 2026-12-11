import SaariVerification.FiniteTrueTriangleResidueCurveExclusion
import SaariVerification.FiniteTrueTriangleAbsoluteForces

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 16000000 in
/-- An ordered finite triangle with one true edge is impossible on a
horizontal Newtonian chart with a varying exterior residue. The true
edge and the first nontrue edge have order `s`, and the other edge
has order `t < s`. -/
theorem finite_true_triangle_false_on_ordered_horizontal_chart {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t : ℕ) (hm : 0 < m) (ht : 0 < t) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (u e : Fin 3 → Aˣ) (hExterior : ∀ i, (e i : A) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ))
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹) :
    let n : Fin 3 → ℕ := ![s, s, t]
    let r : Fin 3 → A := fun i => z ^ n i * (u i : A)
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    ∀ I U : k, I ≠ 0 → (∑ i, X i * Y i) = algebraMap k A I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U →
    let ρ := IsLocalRing.residue A
    let x : Fin 3 → A := ![X 2 - X 1, X 3 - X 1, X 3 - X 2]
    let y : Fin 3 → A := ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 2]
    (∀ i, r i ^ 2 = x i * y i) → ρ (X 2) = ρ (X 1) → ρ (X 3) ≠ ρ (X 1) →
    ρ (Y 2) = ρ (Y 1) → ρ (Y 3) = ρ (Y 1) → (∃ i, d (ρ (e i : A)) ≠ 0) → False := by
  intro n r h12 h13 h23 hForceX hForceY I U hI hInertia hPotential ρ x y
    hSq hTrue hLarge hY₂ hY₃ hVar
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzR : ρ z = 0 :=
    (IsLocalRing.residue_eq_zero_iff z).mpr (hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hU : (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_sub, map_sum, map_units_inv, f.commutes]
    exact (eq_sub_of_add_eq hPotential).symm
  have hX₀ : ρ (x 0) = 0 := by
    change ρ (X 2 - X 1) = 0
    rw [map_sub, hTrue, sub_self]
  have hX₁ : IsUnit (x 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (X 3 - X 1) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.mpr hLarge
  have hX₂ : IsUnit (x 2) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (X 3 - X 2) ≠ 0
    rw [map_sub, hTrue]
    exact sub_ne_zero.mpr hLarge
  have hYdiff : y 0 = y 1 - y 2 := by
    change Y 2 - Y 1 = (Y 3 - Y 1) - (Y 3 - Y 2)
    ring
  have hn (i : Fin 3) : 0 < n i := by
    fin_cases i
    · exact ht.trans hst
    · exact ht.trans hst
    · exact ht
  have hOrders := finite_true_triangle_orders f.toRingHom hf hz x y n u hn hX₀ hX₁ hX₂
    hYdiff (fun i => (hSq i).symm) hU
  obtain ⟨short, _, hShort, hOrder, p, b, hp, hb⟩ := hOrders
  change short < s at hShort
  have hSorted : short = t ∧ ρ (u 0 : A) = -ρ (u 1 : A) := by
    rcases hOrder with ⟨_, hq, hOpp⟩ | ⟨hq, _, _⟩
    · exact ⟨hq.symm, hOpp⟩
    · change t = s at hq
      omega
  obtain ⟨hShortOrder, hOpp⟩ := hSorted
  rw [hShortOrder] at hp hb
  let a := 2 * (s - t)
  let H := hX₁.unit
  let Q := H⁻¹ * (u 1) ^ 2
  have hH : (H : A) = X 3 - X 1 := hX₁.unit_spec
  have hP : X 2 - X 1 = z ^ a * (p : A) := hp
  have hB : Y 2 - Y 1 = z ^ (2 * t) * (b : A) := hb
  have hHQ : (H : A) * (Q : A) = (u 1 : A) ^ 2 := by
    change (↑(H * (H⁻¹ * u 1 ^ 2)) : A) = (u 1 : A) ^ 2
    rw [← mul_assoc, mul_inv_cancel, one_mul, Units.val_pow_eq_pow_val]
  have hY₁ : Y 3 - Y 1 = z ^ (2 * s) * (Q : A) := by
    apply mul_left_cancel₀ H.ne_zero
    have he : (H : A) * (Y 3 - Y 1) = (z ^ s * (u 1 : A)) ^ 2 := by
      rw [hH]
      exact (hSq 1).symm
    rw [he, mul_pow, ← pow_mul, Nat.mul_comm s 2, ← hHQ]
    ring
  have hA : a + 2 * t = 2 * s := by dsimp only [a]; omega
  have hPB : (p : A) * (b : A) = (u 0 : A) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz.ne_zero)
    calc
      z ^ (2 * s) * ((p : A) * (b : A)) = (X 2 - X 1) * (Y 2 - Y 1) := by
        rw [hP, hB, ← hA, pow_add]
        ring
      _ = _ := by
        have h : (X 2 - X 1) * (Y 2 - Y 1) = (z ^ s * (u 0 : A)) ^ 2 := (hSq 0).symm
        rw [h, mul_pow, ← pow_mul, Nat.mul_comm s 2]
  have hR : ((H : A) - z ^ a * (p : A)) * (z ^ (2 * s) * (Q : A) - z ^ (2 * t) * (b : A)) =
      (z ^ t * (u 2 : A)) ^ 2 := by
    rw [← hP, hH, ← hB, ← hY₁]
    have he : (X 3 - X 2) * (Y 3 - Y 2) = (z ^ t * (u 2 : A)) ^ 2 := (hSq 2).symm
    convert he using 1
    ring
  have hShortSquare : (u 2 : A) ^ 2 = ((H : A) - z ^ a * (p : A)) *
      (z ^ a * (Q : A) - (b : A)) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) hz.ne_zero)
    calc
      z ^ (2 * t) * (u 2 : A) ^ 2 = (z ^ t * (u 2 : A)) ^ 2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm t 2]
      _ = _ := by rw [← hR, ← hA, pow_add]; ring
  obtain ⟨hOuterX, eP, eH, hPX, hHX⟩ :=
    finite_true_triangle_relative_forces_of_newtonian f Dtime X (f ∘ r) e W hSym hExt h12 h13 h23 hForceX
  obtain ⟨hOuterY, eB, eQ, hBY, hQY⟩ :=
    finite_true_triangle_relative_forces_of_newtonian f Dtime Y (f ∘ r) e W hSym hExt h12 h13 h23 hForceY
  obtain ⟨ha, hv, hDX, hDY, hMove, hPair, _, hThird⟩ :=
    finite_true_triangle_newtonian_outer_residues f hf Dtime D d hd hz hDz m hm hD X Y hX hY
      e hExterior hOuterX hOuterY I hI hInertia hTrue hY₂ hY₃ hVar
  let A₀ := 4 * ρ (X 0) / 3
  let V₀ := 4 * ρ (Y 0) / 3
  have hMoveH : d (ρ (H : A)) ≠ 0 := by
    rw [hH, map_sub]
    exact hMove
  have hOpp' : ρ (u 1 : A) = -ρ (u 0 : A) := by rw [hOpp, neg_neg]
  have hPX' : Dtime (Dtime (f z ^ a * f (p : A))) =
      triangleRelativeNewtonForce (f z ^ a * f (p : A)) (f (H : A))
        (f z ^ s * f (u 0 : A)) (f z ^ s * f (u 1 : A)) (f z ^ t * f (u 2 : A)) (f eP) := by
    simpa only [← hH, hP, Function.comp_apply, r, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, map_mul, map_pow] using hPX
  have hHX' : Dtime (Dtime (f (H : A))) =
      triangleRelativeNewtonForce (f (H : A)) (f z ^ a * f (p : A))
        (f z ^ s * f (u 1 : A)) (f z ^ s * f (u 0 : A)) (f z ^ t * f (u 2 : A)) (f eH) := by
    simpa only [← hH, hP, Function.comp_apply, r, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, map_mul, map_pow] using hHX
  have hBY' : Dtime (Dtime (f z ^ (2 * t) * f (b : A))) =
      triangleRelativeNewtonForce (f z ^ (2 * t) * f (b : A)) (f z ^ (2 * s) * f (Q : A))
        (f z ^ s * f (u 0 : A)) (f z ^ s * f (u 1 : A)) (f z ^ t * f (u 2 : A)) (f eB) := by
    simpa only [hB, hY₁, Function.comp_apply, r, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, map_mul, map_pow] using hBY
  have hQY' : Dtime (Dtime (f z ^ (2 * s) * f (Q : A))) =
      triangleRelativeNewtonForce (f z ^ (2 * s) * f (Q : A)) (f z ^ (2 * t) * f (b : A))
        (f z ^ s * f (u 1 : A)) (f z ^ s * f (u 0 : A)) (f z ^ t * f (u 2 : A)) (f eQ) := by
    simpa only [hB, hY₁, Function.comp_apply, r, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, map_mul, map_pow] using hQY
  have hU' : ((f (z ^ s * (u 0 : A)))⁻¹ + (f (z ^ s * (u 1 : A)))⁻¹ +
      (f (z ^ t * (u 2 : A)))⁻¹) ∈ f.toRingHom.range := by
    simpa only [Fin.sum_univ_three, add_assoc] using hU
  obtain ⟨hStrict, hIdentity⟩ :=
    finite_true_triangle_newtonian_strict_gap f hf Dtime D d hd hz hDz m s t ht hst hD
      (u 0) (u 1) (u 2) H b p Q eP eH eB eQ hPB (by rw [mul_comm]; exact hHQ)
      hOpp' hR hU' hMoveH hPX' hHX' hBY' hQY'
  have hTime : 3 * s + a < 2 * m := by dsimp only [a]; omega
  let j := 2 * m - (3 * s + a)
  let δ := 2 * m - 3 * s
  have hExp : 2 * m - (3 * s + 2 * (s - t)) + 2 * (s - t) = δ := by
    dsimp only [δ]
    omega
  obtain ⟨hFC₀, hFC₁, hFC₂, hFC₃⟩ := finite_true_triangle_divided_accelerations f hf Dtime D
    hzF hDz m s t hst hTime hD (u 0) (u 1) (u 2) p H b Q eP eH eB eQ hPX' hHX' hBY' hQY'
  let c : Fin 4 → A := ![p, H, b, Q]
  let ext : Fin 4 → A := ![eP, eH, eB, eQ]
  let order : Fin 4 → ℕ := ![a, 0, 2 * t, 2 * s]
  have hForce (i : Fin 4) : D (D (c i)) =
      trueTriangleDividedInteriorForce z (s - t) j δ c (fun l => ↑(u l)⁻¹) i +
        z ^ (2 * m - order i) * ext i := by
    fin_cases i
    · exact hFC₀
    · change _ = z ^ δ * _ + z ^ (2 * m) * eH
      simpa only [hExp] using hFC₁
    · change _ = z ^ δ * _ + z ^ (2 * m - 2 * t) * eB
      simpa only [hExp] using hFC₂
    · exact hFC₃
  let outerForce (Z : Fin 4 → A) : A := ∑ i, (Z i.succ - Z 0) * (↑(e i)⁻¹ : A) ^ 3
  let α : k := 3⁻¹
  let center : Fin 2 → A := ![algebraMap k A α * (4 * X 0), algebraMap k A α * (4 * Y 0)]
  let centerForce : Fin 2 → A :=
    ![algebraMap k A α * (4 * outerForce X), algebraMap k A α * (4 * outerForce Y)]
  obtain ⟨hFX, hFY, hSqExterior⟩ := finite_true_triangle_center_data_of_newtonian f hf Dtime D
    hzF hDz m s t hD X Y hX hY c hP hH.symm hB hY₁ (outerForce X) (outerForce Y)
    (by simpa only [outerForce, map_sum, map_mul, map_sub, map_pow, map_units_inv] using hOuterX)
    (by simpa only [outerForce, map_sum, map_mul, map_sub, map_pow, map_units_inv] using hOuterY)
    (e 2) (hExterior 2)
  have hCF (i : Fin 2) : D (D (center i)) = z ^ (2 * m) * centerForce i := by
    fin_cases i
    · exact hFX
    · exact hFY
  have hDelayed (n : ℕ) (hn : n ≠ 0) (x : A) : ρ (z ^ n * x) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hn, zero_mul]
  have hj : j ≠ 0 := by dsimp only [j]; omega
  have hδ : δ ≠ 0 := by dsimp only [δ]; omega
  have hOuterOrder (i : Fin 4) : 2 * m - order i ≠ 0 := by
    fin_cases i
    · change 2 * m - a ≠ 0
      omega
    · change 2 * m - 0 ≠ 0
      omega
    · change 2 * m - 2 * t ≠ 0
      omega
    · change 2 * m - 2 * s ≠ 0
      omega
  have hAffine (i : Fin 4 ⊕ Fin 2) : d (d (ρ (Sum.elim c center i))) = 0 := by
    rw [hd, hd]
    cases i with
    | inl i =>
      change ρ (D (D (c i))) = 0
      rw [hForce, map_add, hDelayed _ (hOuterOrder i), add_zero]
      fin_cases i
      · exact hDelayed j hj _
      · exact hDelayed δ hδ _
      · exact hDelayed δ hδ _
      · exact hDelayed j hj _
    | inr i =>
      change ρ (D (D (center i))) = 0
      rw [hCF, hDelayed _ (by omega : 2 * m ≠ 0)]
  have hMax (i : Fin 3) : n i ≤ s := by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hst.le
  have hPot := scaled_total_potential_eq f hf hz.ne_zero n u e s hMax U hPotential
  have hZero (v : K) (hv : d v = 0) : d (4 * v / 3) = 0 := by
    have h₃ : d (3 : K) = 0 := d.map_natCast 3
    have h₄ : d (4 : K) = 0 := d.map_natCast 4
    simp only [d.leibniz_div, d.leibniz, h₃, h₄, smul_eq_mul, hv,
      mul_zero, zero_mul, add_zero, sub_zero]
  let xx := X 0 - X 1
  let yy := Y 0 - Y 1
  have hYY : ρ yy = V₀ := by
    have h := congrArg ρ hY
    simp only [map_sum, map_add, map_zero, Fin.sum_univ_four, hY₂, hY₃] at h
    change ρ (Y 0 - Y 1) = 4 * ρ (Y 0) / 3
    rw [map_sub]
    linear_combination -h / 3
  have hSq₁ : (e 1 : A) ^ 2 = (xx - z ^ a * (p : A)) * (yy - z ^ (2 * t) * (b : A)) := by
    rw [← hP, ← hB]
    have he : (e 1 : A) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) := hExterior 1
    rw [he]
    dsimp only [xx, yy]
    ring
  have hParameter : ρ (c 1) = ρ (X 3) - ρ (X 1) := by
    change ρ (H : A) = _
    rw [hH, map_sub]
  exact finite_true_triangle_false_over_residue_curve (B := B) D d hd hDim hz hDz m s t ht hst hTime
    c ext center centerForce u e U α hPB.symm hHQ.symm hShortSquare hSqExterior hForce hCF hPot
    A₀ V₀ ha hv (hZero _ hDX) (hZero _ hDY) xx yy (hExterior 0) hSq₁ hMoveH hAffine hOpp' hYY
    (by rw [hParameter]; exact hPair) (by rw [hParameter]; exact hThird) hIdentity

end SaariVerification
