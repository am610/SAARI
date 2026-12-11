import SaariVerification.FiniteAttachedTriangleCriticalHorizontal
import SaariVerification.FiniteAttachedTriangleDelayed
import SaariVerification.FiniteAlternatingPathCritical

/-!
The common-order attached triangle is impossible on a horizontal
Newtonian chart, whether the time bound is critical or strict.
-/

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 12000000 in
/-- A finite horizontal attached triangle whose four vanishing lengths
have equal orders cannot have varying exterior lengths. -/
theorem finite_attached_triangle_common_order_false {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0)
    (u : Fin 4 → Aˣ) (e : Fin 2 → Aˣ) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹) :
    let r (i : Fin 4) := z ^ s * (u i : A)
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ → W 0 1 = (f (r 3))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    ∀ I U : k, I ≠ 0 → (∑ i, X i * Y i) = algebraMap k A I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U →
    let x := attachedTriangleDifferences X
    let y := attachedTriangleDifferences Y
    let ρ := IsLocalRing.residue A
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 → r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) →
    r 3 ^ 2 = y 2 * x 2 →
    (e 0 : A) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : A) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    ρ (X 0) = ρ (X 1) → ρ (Y 1) = ρ (Y 2) → ρ (Y 1) = ρ (Y 3) →
    ρ (x 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    (∃ i, d (ρ (e i : A)) ≠ 0) →
    (0 < m → d (ρ (y 2)) = 0 → d (ρ (x 0)) ≠ 0 → d (d (ρ (x 0))) = 0 →
      Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1) →
    False := by
  intro r h12 h13 h23 h01 hForceX hForceY I U hI hInertia hPotential x y ρ
    hSq₀ hSq₁ hSq₂ hSq₃ hE₀ hE₁ hX₀ hY₂ hY₃ hp hq hw hVar hDimOfGeometry
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let p := ρ (x 0)
  let q := ρ (x 1)
  let w := ρ (y 2)
  let β (i : Fin 4) := ρ (u i : A)
  have hβ (i : Fin 4) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hPotRegular : (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_sub, map_sum, map_units_inv, f.commutes]
    exact (eq_sub_of_add_eq hPotential).symm
  let ext (a : Fin 4 → A) := attachedTriangleExteriorForce a (fun i => (↑(e i)⁻¹ : A) ^ 3)
  have hExactX := attached_triangle_exact_relative_accelerations f Dtime X r e W hSym h12 h13 h23 h01
    h02 h03 hForceX
  have hExactY := attached_triangle_exact_relative_accelerations f Dtime Y r e W hSym h12 h13 h23 h01
    h02 h03 hForceY
  obtain ⟨a, ha, haSq⟩ := path_small_factor (x 0) (y 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) hSq₀.symm
  obtain ⟨b, hb, hbSq⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 1) hSq₁.symm
  obtain ⟨c, hc, hcSq⟩ := path_small_factor (y 2) (x 2)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hw) (u 3) hSq₃.symm
  have hdSq : (u 2 : A) ^ 2 = (x 1 - x 0) * ((b : A) - a) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz.ne_zero)
    change (z ^ s * (u 2 : A)) ^ 2 = _ at hSq₂
    rw [mul_pow, ← pow_mul, Nat.mul_comm s 2, hb, ha, ← mul_sub] at hSq₂
    linear_combination hSq₂
  obtain ⟨hTime, ⟨hRate, hRateQ, hRateW⟩, hPot, hAcc⟩ := finite_attached_triangle_common_order_residues
    f hf Dtime D d hd hz hDz m s hs hD u x y (ext X) (ext Y) a b c ha hb hc hPotRegular hExactX hExactY hw
  have hCenter : ∑ i, ρ (X i) = 0 := by rw [← map_sum, hX, map_zero]
  have hIρ : (∑ i, ρ (X i) * ρ (Y i)) = algebraMap k K I := by
    simp only [← map_mul, ← map_sum, hInertia]
    rfl
  obtain ⟨hIShape, hEdge₀, hEdge₁⟩ :=
    attached_triangle_inertia_and_exterior_squares (ρ ∘ X) (ρ ∘ Y) hCenter hX₀ hY₂ hY₃
  have hpρ : p = ρ (X 2) - ρ (X 1) := map_sub ρ _ _
  have hqρ : q = ρ (X 3) - ρ (X 1) := map_sub ρ _ _
  have hwρ : w = ρ (Y 0) - ρ (Y 1) := map_sub ρ _ _
  have hProd : w * (p + q) = -4 * algebraMap k K I := by
    rw [hpρ, hqρ, hwρ, ← hIρ]
    exact hIShape
  have hE₀' : ρ (e 0 : A) ^ 2 = -p * w := by
    rw [← map_pow, hE₀, map_mul, map_sub, map_sub, hpρ, hwρ]
    exact hEdge₀
  have hE₁' : ρ (e 1 : A) ^ 2 = -q * w := by
    rw [← map_pow, hE₁, map_mul, map_sub, map_sub, hqρ, hwρ]
    exact hEdge₁
  have he (i : Fin 2) : ρ (e i : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e i).isUnit
  have hMove : d (ρ (e 0 : A)) ≠ 0 ∨ d (ρ (e 1 : A)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hVar
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨_, hShiftNe, hConstW, hShift, hMoveP, _⟩ := attached_triangle_affine_residue_geometry d p q w
    hRate hRateQ hRateW I hI hProd _ _ (he 0) (he 1) hE₀' hE₁' hMove
  have hShift' : d (q + p) = 0 := by rw [add_comm]; exact hShift
  have hShiftNe' : q + p ≠ 0 := by rw [add_comm]; exact hShiftNe
  have hLead :
      (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ + (β 3)⁻¹ = 0 := by
    simpa only [Fin.sum_univ_four, add_assoc, β] using hPot
  have hA : β 0 ^ 2 = p * ρ (a : A) := by simpa only [map_mul, map_pow] using congrArg ρ haSq.symm
  have hB : β 1 ^ 2 = q * ρ (b : A) := by simpa only [map_mul, map_pow] using congrArg ρ hbSq.symm
  have hDiag : β 2 ^ 2 = (q - p) * (ρ (b : A) - ρ (a : A)) := by
    simpa only [map_mul, map_sub, map_pow] using congrArg ρ hdSq
  have hC : β 3 ^ 2 = w * ρ (c : A) := by simpa only [map_mul, map_pow] using congrArg ρ hcSq.symm
  by_cases hCritical : 2 * m = 5 * s
  · rw [if_pos hCritical] at hAcc
    have hDim := hDimOfGeometry (by omega) hConstW hMoveP hRate
    exact critical_attached_triangle_false_over_curve (B := B) d hDim p q w
      (ρ (a : A)) (ρ (b : A)) (ρ (c : A)) (β 0) (β 1) (β 2) (β 3) hMoveP hRate hShift' hw hConstW
      (hβ 0) (hβ 1) (hβ 2) (hβ 3) hA hB hDiag hC hLead hAcc.1 hAcc.2.1 hAcc.2.2
  · rw [if_neg hCritical] at hAcc
    exact attached_triangle_delayed_affine_false d p q w (ρ (a : A)) (ρ (b : A)) (ρ (c : A))
      (β 0) (β 1) (β 2) (β 3) hMoveP hRate hShift' hShiftNe' hConstW hAcc.1 hAcc.2.1 hAcc.2.2
      (hβ 0) (hβ 1) (hβ 2) (hβ 3) hA hB hDiag hC hLead

end SaariVerification
