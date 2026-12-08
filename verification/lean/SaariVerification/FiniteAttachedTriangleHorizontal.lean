import SaariVerification.FiniteAttachedTriangleCommonExclusion
import SaariVerification.FiniteAttachedTriangleIncidentRelabel
import SaariVerification.FiniteAttachedTriangleOppositeHorizontal
import SaariVerification.FiniteAttachedTriangleOppositeCritical
import SaariVerification.FiniteAttachedTriangleSmallResidues
import SaariVerification.FiniteAttachedTriangleSmallAffine
import SaariVerification.FiniteAttachedTriangleOrders

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 21800000 in
/-- Every length-order pattern of an attached triangle on the horizontal
Newtonian chart contradicts variation of its two exterior lengths. -/
theorem finite_attached_triangle_all_orders_false {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (n : Fin 4 → ℕ) (hPos : ∀ i, 0 < n i) (hMax : ∀ i, n i ≤ s) (hTop : ∃ i, n i = s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0)
    (u : Fin 4 → Aˣ) (e : Fin 2 → Aˣ) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹) :
    let r (i : Fin 4) := z ^ n i * (u i : A)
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
  have hβ (i : Fin 4) : β i ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hzM : z ∈ IsLocalRing.maximalIdeal A :=
    hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  let T := algebraMap k A U - ∑ i : Fin 2, (↑(e i)⁻¹ : A)
  have hT : (∑ i, (f (r i))⁻¹) = f T := by
    simp only [T, map_sub, map_sum, map_units_inv, f.commutes]
    exact eq_sub_of_add_eq hPotential
  have hTmem : (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range := ⟨T, hT.symm⟩
  let ext (a : Fin 4 → A) := attachedTriangleExteriorForce a (fun i => (↑(e i)⁻¹ : A) ^ 3)
  have hRelX := attached_triangle_exact_relative_accelerations f Dtime X r e W hSym h12 h13 h23 h01
    h02 h03 hForceX
  have hRelY := attached_triangle_exact_relative_accelerations f Dtime Y r e W hSym h12 h13 h23 h01
    h02 h03 hForceY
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
  have hESq₀ : ρ (e 0 : A) ^ 2 = -p * w := by
    rw [← map_pow, hE₀, map_mul, map_sub, map_sub, hpρ, hwρ]
    exact hEdge₀
  have hESq₁ : ρ (e 1 : A) ^ 2 = -q * w := by
    rw [← map_pow, hE₁, map_mul, map_sub, map_sub, hqρ, hwρ]
    exact hEdge₁
  have hE (i : Fin 2) : ρ (e i : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e i).isUnit
  have hVar' : d (ρ (e 0 : A)) ≠ 0 ∨ d (ρ (e 1 : A)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hVar
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hGeometry (hP : d (d p) = 0) (hQ : d (d q) = 0) (hW : d (d w) = 0) :
      d w = 0 ∧ d (p + q) = 0 ∧ (p + q) ≠ 0 ∧ d p ≠ 0 := by
    obtain ⟨_, hSumNe, hdW, hSum, hMove, _⟩ := attached_triangle_affine_residue_geometry d p q w hP hQ hW
      I hI hProd (ρ (e 0 : A)) (ρ (e 1 : A)) (hE 0) (hE 1) hESq₀ hESq₁ hVar'
    exact ⟨hdW, hSum, hSumNe, hMove⟩
  have hDProd : d (w * (p + q)) = 0 := by
    have hFour : d (4 : K) = 0 := d.map_natCast 4
    have hDI : d (algebraMap k K I) = 0 := d.map_algebraMap I
    simp only [hProd, d.leibniz, map_neg, hFour, neg_zero, hDI, smul_zero, add_zero]
  have hSumNe : p + q ≠ 0 := right_ne_zero_of_mul
    (hProd.trans_ne (mul_ne_zero (by norm_num) ((map_ne_zero (algebraMap k K)).mpr hI)))
  have hRatio := attached_triangle_ratio_varies_of_exterior d p q w (ρ (e 0 : A)) (ρ (e 1 : A))
    hq hSumNe hDProd (hE 0) (hE 1) hESq₀ hESq₁ hVar'
  have hGap : ρ (x 1 - x 0) ≠ 0 := by
    intro he
    have hEq : p = q := (sub_eq_zero.mp ((map_sub ρ _ _).symm.trans he)).symm
    exact hRatio (by rw [hEq, div_self hq, d.map_one_eq_zero])
  obtain ⟨a, ha, _⟩ := path_small_factor (x 0) (y 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) hSq₀.symm
  obtain ⟨b, hb, _⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 1) hSq₁.symm
  obtain ⟨c, hc, _⟩ := path_small_factor (x 1 - x 0) (y 1 - y 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hGap) (u 2) hSq₂.symm
  let v : Fin 3 → Aˣ := ![a, -b, c]
  have hCycle : (∑ i : Fin 3, z ^ (2 * n i.castSucc) * (v i : A)) = 0 := by
    rw [Fin.sum_univ_three]
    change z ^ (2 * n 0) * (a : A) + z ^ (2 * n 1) * (↑(-b) : A) +
      z ^ (2 * n 2) * (c : A) = 0
    rw [Units.val_neg, mul_neg, ← ha, ← hb, ← hc]
    ring
  rcases finite_attached_triangle_length_orders f.toRingHom hf hz.ne_zero hzR n s hs hMax hTop
    u v hCycle hTmem with hAll | ⟨hAttach, i, hi, t, ht, hSm⟩
  · by_cases hAttach : n 3 = s
    · have hN : n = fun _ => s := by
        funext j
        fin_cases j
        · exact hAll 0
        · exact hAll 1
        · exact hAll 2
        · exact hAttach
      simp only [r, hN] at h12 h13 h23 h01 hPotential hSq₀ hSq₁ hSq₂ hSq₃
      exact finite_attached_triangle_common_order_false (B := B) f hf Dtime D d hd hz hDz m s hs
        hD X Y hX u e W hSym h02 h03 h12 h13 h23 h01 hForceX hForceY I U hI hInertia hPotential
        hSq₀ hSq₁ hSq₂ hSq₃ hE₀ hE₁ hX₀ hY₂ hY₃ hp hq hw hVar hDimOfGeometry
    · have ht : n 3 < s := lt_of_le_of_ne (hMax 3) hAttach
      have hN : n = ![s, s, s, n 3] := by
        funext j
        fin_cases j
        · exact hAll 0
        · exact hAll 1
        · exact hAll 2
        · rfl
      dsimp only [r] at hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hTmem
      rw [hN] at hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hTmem
      obtain ⟨_, hP, hQ, hW, hPot, a', b', ha', hb', haSq, hbSq, hcSq⟩ :=
        finite_attached_triangle_small_attachment_residues f hf Dtime D d hd hz hDz m s (n 3)
          (hPos 3) ht hD u x y (ext X) (ext Y) hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hTmem hp hq hw hRatio
      obtain ⟨_, hSum, hNe, hMove⟩ := hGeometry hP hQ hW
      exact attached_triangle_three_affine_reciprocals_false d p q a' b' hMove hP hSum hNe ha' hb'
        (β ∘ Fin.castSucc) (fun j => hβ j.castSucc) haSq hbSq hcSq hPot
  · fin_cases i
    · have ht₀ : 0 < t := (hSm 1 (by decide)) ▸ hPos 1
      have hN : n = ![s, t, t, s] := by
        funext j
        fin_cases j
        · exact hi
        · exact hSm 1 (by decide)
        · exact hSm 2 (by decide)
        · exact hAttach
      dsimp only at hRelX hRelY
      simp only [r, hN] at hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hT
      exact finite_attached_triangle_incident_maximum_false f hf Dtime D d hd hz hDz m s t ht₀ ht
        hD u x y (ext X) (ext Y) T hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hT hp hq hw hGeometry
    · have ht₀ : 0 < t := (hSm 0 (by decide)) ▸ hPos 0
      have hN : n = ![t, s, t, s] := by
        funext j
        fin_cases j
        · exact hSm 0 (by decide)
        · exact hi
        · exact hSm 2 (by decide)
        · exact hAttach
      dsimp only at hRelX hRelY
      simp only [r, hN] at hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hT
      exact finite_attached_triangle_second_incident_maximum_false f hf Dtime D d hd hz hDz m s t ht₀ ht
        hD u x y (ext X) (ext Y) T hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hT hp hq hw hGeometry
    · have ht₀ : 0 < t := (hSm 0 (by decide)) ▸ hPos 0
      have hN : n = ![t, t, s, s] := by
        funext j
        fin_cases j
        · exact hSm 0 (by decide)
        · exact hSm 1 (by decide)
        · exact hi
        · exact hAttach
      dsimp only at hRelX hRelY
      simp only [r, hN] at hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hT
      obtain ⟨hTime, hP, hMove, hW, hSum, hSumNe, C, scale, weight, _, hScale,
          hDScale, hDWeight, hSq, hγSq, hηSq, hAcc, hForce⟩ :=
        finite_attached_triangle_opposite_critical_residues f hf Dtime D d hd hz hDz m s t ht₀ ht
          hD u x y (ext X) (ext Y) T hRelX hRelY hSq₀ hSq₁ hSq₂ hSq₃ hT hp hq hw hGeometry
      exact critical_opposite_attached_triangle_false_over_curve (B := B) d
        (hDimOfGeometry (by omega) hW hMove hP) p q C (β 2) (β 0) (β 1) scale w weight
        hP hMove hSum hSumNe hScale hDScale hw hW hDWeight (hβ 2) (hβ 0) (hβ 1)
        hSq hγSq hηSq hAcc hForce

end SaariVerification
