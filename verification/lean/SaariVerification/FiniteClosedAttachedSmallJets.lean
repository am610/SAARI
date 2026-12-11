import SaariVerification.FiniteClosedAttachedSmallOrder

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 3900 in
set_option maxHeartbeats 11600000 in
/-- The first correction of each small inner component comes from the
attachment. Their difference receives no correction before degree `3*s`. -/
theorem closed_attached_small_minus_corrections
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (s d : ℤ) (hd : 0 < d) (hds : d < s) (hsd : s < 2 * d) (hds' : 3 * d < 2 * s)
    (a : K) (ha : a ≠ 0) (Y H : Fin 3 → K⸨X⸩) (W : Fin 4 → K⸨X⸩)
    (y : Fin 3 → K) (w : Fin 4 → K)
    (hY₀ : LaurentTermAt (Y 0) (2 * s) (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * s) (y 1))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2))
    (hW₀ : LaurentTermAt (W 0) (-3 * s) (w 0)) (hW₁ : LaurentTermAt (W 1) (-3 * s) (w 1))
    (hW₂ : LaurentTermAt (W 2) (-3 * s) (w 2)) (hW₃ : LaurentTermAt (W 3) (-3 * d) (w 3))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let N := 2 * s
    let b := 4 * s - 3 * d
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let γ := -(y 2 * w 3) / (a ^ 2 * (b : K) * ((b : K) - (N : K)))
    let dY₀ := Y 0 - HahnSeries.single N (y 0)
    let dY₁ := Y 1 - HahnSeries.single N (y 1)
    (∀ i, D (D (Y i)) = attachedTriangleRelativeForce Y W i + H i) →
    LaurentTermAt dY₀ b γ ∧ LaurentTermAt dY₁ b γ ∧
      LaurentTermAt (dY₁ - dY₀) (3 * s)
        ((-(y 1 * w 1) + y 0 * w 0 - 2 * (y 1 - y 0) * w 2) /
          (a ^ 2 * ((3 * s : ℤ) : K) * (((3 * s : ℤ) : K) - (N : K)))) := by
  intro t N b D γ dY₀ dY₁ hF
  have hA : LaurentTermAt (Y 0 * W 0) (-s) (y 0 * w 0) := by convert hY₀.mul hW₀ using 1; omega
  have hB : LaurentTermAt (Y 1 * W 1) (-s) (y 1 * w 1) := by convert hY₁.mul hW₁ using 1; omega
  have hC : LaurentTermAt ((Y 1 - Y 0) * W 2) (-s) ((y 1 - y 0) * w 2) := by
    convert (hY₁.sub hY₀).mul hW₂ using 1
    omega
  have hE : LaurentTermAt (Y 2 * W 3) (-3 * d) (y 2 * w 3) := by
    simpa only [zero_add] using hY₂.mul hW₃
  have h₀ : LaurentTermAt (D (D (Y 0))) (-3 * d) (-(y 2 * w 3)) := by
    rw [hF]
    change LaurentTermAt (-2 * Y 0 * W 0 - Y 1 * W 1 + (Y 1 - Y 0) * W 2 - Y 2 * W 3 + H 0) _ _
    rw [mul_assoc (-2 : K⸨X⸩)]
    have h := (((((hA.neg_two_mul).sub hB).add hC).earlier (by omega)).sub hE).add ((hH 0).earlier (by omega))
    simpa only [zero_sub, add_zero] using h
  have h₁ : LaurentTermAt (D (D (Y 1))) (-3 * d) (-(y 2 * w 3)) := by
    rw [hF]
    change LaurentTermAt (-Y 0 * W 0 - 2 * Y 1 * W 1 + (Y 0 - Y 1) * W 2 - Y 2 * W 3 + H 1) _ _
    have he : -Y 0 * W 0 - 2 * Y 1 * W 1 + (Y 0 - Y 1) * W 2 =
        -(Y 0 * W 0) + (-2 * (Y 1 * W 1)) - (Y 1 - Y 0) * W 2 := by ring
    rw [he]
    have h := (((((hA.neg).add hB.neg_two_mul).sub hC).earlier (by omega)).sub hE).add ((hH 1).earlier (by omega))
    simpa only [zero_sub, add_zero] using h
  have hDifference : LaurentTermAt (D (D (Y 1 - Y 0))) (-s)
      (-(y 1 * w 1) + y 0 * w 0 - 2 * (y 1 - y 0) * w 2) := by
    rw [map_sub D, map_sub D, hF 1, hF 0]
    have he : attachedTriangleRelativeForce Y W 1 + H 1 - (attachedTriangleRelativeForce Y W 0 + H 0) =
        -(Y 1 * W 1) + (Y 0 * W 0) - 2 * ((Y 1 - Y 0) * W 2) + (H 1 - H 0) := by
      simp only [attachedTriangleRelativeForce, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [he]
    have h : LaurentTermAt (-(Y 1 * W 1) + Y 0 * W 0 + -2 * ((Y 1 - Y 0) * W 2) + (H 1 - H 0))
        (-s) (-(y 1 * w 1) + y 0 * w 0 + -2 * ((y 1 - y 0) * w 2) + 0) :=
      (((hB.neg.add hA).add hC.neg_two_mul)).add ((hH 1).sub (hH 0) |>.earlier (by omega))
    convert h using 1 <;> ring
  have hLift (j : ℤ) (hj : j ≠ 0) (hjN : j ≠ N) (p : K⸨X⸩) (c v : K)
      (hP : LaurentTermAt p N c) (hA : LaurentTermAt (D (D p)) (j - 2 * N) v) :
      LaurentTermAt (p - HahnSeries.single N c) j (v / (a ^ 2 * (j : K) * ((j : K) - (N : K)))) := by
    have hZero := (hP.earlier (show 0 < N by dsimp only [N]; omega)).coeff
    have h := monomial_time_position_term_minus_resonance (k := k)
      N j (by dsimp only [N]; omega) hj hjN a ha p v hZero hA
    rwa [hP.coeff] at h
  have hb : b - 2 * N = -3 * d := by dsimp only [b, N]; omega
  have hc : 3 * s - 2 * N = -s := by dsimp only [N]; omega
  change LaurentTermAt dY₀ b γ ∧ LaurentTermAt dY₁ b γ ∧ _
  refine ⟨hLift b (by dsimp only [b]; omega) (by dsimp only [b, N]; omega) _ _ _ hY₀ (hb ▸ h₀),
    hLift b (by dsimp only [b]; omega) (by dsimp only [b, N]; omega) _ _ _ hY₁ (hb ▸ h₁), ?_⟩
  have h := hLift (3 * s) (by omega) (by dsimp only [N]; omega) _ _ _
    (hY₁.sub hY₀) (hc ▸ hDifference)
  have he : dY₁ - dY₀ = Y 1 - Y 0 - HahnSeries.single N (y 1 - y 0) := by
    dsimp only [dY₁, dY₀]
    ext j
    by_cases hj : j = N
    · simp only [hj, HahnSeries.coeff_sub, HahnSeries.coeff_single_same]
      ring
    · simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hj, sub_zero]
  rwa [he]

set_option maxRecDepth 3900 in
set_option maxHeartbeats 9000000 in
/-- The large inner components are constant below the first degree at
which a leading triangle force can change them. -/
theorem closed_attached_small_plus_corrections
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (s d : ℤ) (hd : 0 < d) (hds : d < s)
    (a : K) (ha : a ≠ 0) (X E : Fin 3 → K⸨X⸩) (W : Fin 4 → K⸨X⸩)
    (x : Fin 3 → K) (w : Fin 4 → K)
    (hX₀ : LaurentTermAt (X 0) 0 (x 0)) (hX₁ : LaurentTermAt (X 1) 0 (x 1))
    (hX₂ : LaurentTermAt (X 2) (2 * d) (x 2))
    (hW₀ : LaurentTermAt (W 0) (-3 * s) (w 0)) (hW₁ : LaurentTermAt (W 1) (-3 * s) (w 1))
    (hW₂ : LaurentTermAt (W 2) (-3 * s) (w 2)) (hW₃ : LaurentTermAt (W 3) (-3 * d) (w 3))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * s)) * HahnSeries.C a) (0 : Derivation k K K)
    (∀ i, D (D (X i)) = attachedTriangleRelativeForce X W i + E i) →
    LaurentTermAt (X 0 - HahnSeries.single 0 (x 0)) s ((X 0).coeff s) ∧
    LaurentTermAt (X 1 - HahnSeries.single 0 (x 1)) s ((X 1).coeff s) := by
  intro t D hF
  have hA : LaurentTermAt (X 0 * W 0) (-3 * s) (x 0 * w 0) := by
    simpa only [zero_add] using hX₀.mul hW₀
  have hB : LaurentTermAt (X 1 * W 1) (-3 * s) (x 1 * w 1) := by
    simpa only [zero_add] using hX₁.mul hW₁
  have hC : LaurentTermAt ((X 1 - X 0) * W 2) (-3 * s) ((x 1 - x 0) * w 2) := by
    simpa only [zero_add] using (hX₁.sub hX₀).mul hW₂
  have hAtt : LaurentTermAt (X 2 * W 3) (-d) (x 2 * w 3) := by
    convert hX₂.mul hW₃ using 1
    omega
  have hLift (p : K⸨X⸩) (c v : K) (hP : LaurentTermAt p 0 c)
      (hA : LaurentTermAt (D (D p)) (-3 * s) v) :
      LaurentTermAt (p - HahnSeries.single 0 c) s (p.coeff s) := by
    have h := monomial_time_position_term_minus_constant (k := k)
      (2 * s) s (by omega) (by omega) a ha p v ⟨hP.lower, rfl⟩
      (by simpa only [show s - 2 * (2 * s) = -3 * s by omega] using hA)
    rwa [hP.coeff] at h
  constructor
  · apply hLift _ _ _ hX₀
    rw [hF]
    change LaurentTermAt (-2 * X 0 * W 0 - X 1 * W 1 + (X 1 - X 0) * W 2 - X 2 * W 3 + E 0) _ _
    rw [mul_assoc (-2 : K⸨X⸩)]
    exact ((((hA.neg_two_mul.sub hB).add hC).sub (hAtt.earlier (by omega))).add ((hE 0).earlier (by omega)))
  · apply hLift _ _ _ hX₁
    rw [hF]
    change LaurentTermAt (-X 0 * W 0 - 2 * X 1 * W 1 + (X 0 - X 1) * W 2 - X 2 * W 3 + E 1) _ _
    have he : -X 0 * W 0 - 2 * X 1 * W 1 + (X 0 - X 1) * W 2 =
        -(X 0 * W 0) + (-2 * (X 1 * W 1)) - (X 1 - X 0) * W 2 := by ring
    rw [he]
    exact ((((hA.neg.add hB.neg_two_mul).sub hC).sub (hAtt.earlier (by omega))).add ((hE 1).earlier (by omega)))

end

end SaariVerification
