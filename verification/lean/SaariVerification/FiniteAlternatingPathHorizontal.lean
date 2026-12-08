import SaariVerification.FiniteAlternatingPathAdjacent
import SaariVerification.FiniteAlternatingPathEndCorrection
import SaariVerification.FiniteAlternatingPathInfinityResidues

/-!
The maximal-order alternatives exhaust a finite alternating path.
Reversing the labels exchanges its two adjacent maximal-pair cases.
-/

namespace SaariVerification

open scoped BigOperators
universe u

private theorem path_reverse_force {A : Type*} [CommRing A]
    (x w : Fin 3 → A) :
    alternatingPathRelativeForce (![x 2, -x 1, x 0]) (![w 2, w 1, w 0]) =
      ![alternatingPathRelativeForce x w 2, -alternatingPathRelativeForce x w 1,
        alternatingPathRelativeForce x w 0] := by
  funext j
  fin_cases j <;> simp [alternatingPathRelativeForce] <;> ring

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 6200000 in
private theorem finite_alternating_path_reverse_adjacent_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y extX extY : Fin 3 → A) (a b c : A)
    (ha : x 0 = z ^ (2 * t) * a) (hb : y 1 = z ^ (2 * s) * b) (hc : x 2 = z ^ (2 * s) * c)
    (haSq : y 0 * a = (u 0 : A) ^ 2) (hbSq : x 1 * b = (u 1 : A) ^ 2)
    (hcSq : y 2 * c = (u 2 : A) ^ 2) :
    let n : Fin 3 → ℕ := ![t, s, s]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = alternatingPathRelativeForce (f ∘ x)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = alternatingPathRelativeForce (f ∘ y)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    ρ (y 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    d (ρ (x 1)) = 0 → d (ρ (y 2)) ≠ 0 →
    ρ (y 2) - ρ (y 0) ≠ 0 → d (ρ (y 2) - ρ (y 0)) = 0 →
    False := by
  intro n r hPotential hForceX hForceY ρ hp hh hq hConst hMove hGap hShift
  let R (x : Fin 3 → A) : Fin 3 → A := ![x 2, -x 1, x 0]
  let u' : Fin 3 → Aˣ := ![u 2, u 1, u 0]
  let n' : Fin 3 → ℕ := ![s, s, t]
  let r' (i : Fin 3) := z ^ n' i * (u' i : A)
  let w (i : Fin 3) := (f (r i))⁻¹ ^ 3
  have hWeights : (fun i => (f (r' i))⁻¹ ^ 3) = ![w 2, w 1, w 0] := by
    funext i
    fin_cases i <;> rfl
  have hPotential' : (∑ i, (f (r' i))⁻¹) ∈ f.toRingHom.range := by
    have hSum : (∑ i, (f (r' i))⁻¹) = ∑ i, (f (r i))⁻¹ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change (f (r 2))⁻¹ + (f (r 1))⁻¹ + (f (r 0))⁻¹ = _
      ring
    rwa [hSum]
  have hReversed (x ext : Fin 3 → A)
      (hForce : ∀ i, Dtime (Dtime (f (x i))) = alternatingPathRelativeForce (f ∘ x) w i +
        f (ext i)) (i : Fin 3) :
        Dtime (Dtime (f (R x i))) =
          alternatingPathRelativeForce (f ∘ R x) (fun i => (f (r' i))⁻¹ ^ 3) i + f (R ext i) := by
    have hCoords : f ∘ R x = ![(f ∘ x) 2, -(f ∘ x) 1, (f ∘ x) 0] := by
      funext j
      fin_cases j
      · rfl
      · change f (-x 1) = -f (x 1)
        exact map_neg f (x 1)
      · rfl
    rw [hCoords, hWeights, path_reverse_force (f ∘ x) w]
    fin_cases i
    · exact hForce 2
    · change Dtime (Dtime (f (-x 1))) = -alternatingPathRelativeForce (f ∘ x) w 1 + f (-ext 1)
      rw [map_neg, map_neg, map_neg, hForce, map_neg, neg_add]
    · exact hForce 0
  apply finite_alternating_path_adjacent_maximum_false f hf Dtime D d hd hz hDz m s t ht hst hD u'
    (R x) (R y) (R extX) (R extY) c (-b) a hc
    (show -y 1 = z ^ (2 * s) * -b by rw [hb, mul_neg]) ha hcSq
    (show -x 1 * -b = (u' 1 : A) ^ 2 by change -x 1 * -b = (u 1 : A) ^ 2; rwa [neg_mul_neg])
    haSq hPotential' (hReversed x extX hForceX) (hReversed y extY hForceY) hq
    (show ρ (-x 1) ≠ 0 by rw [map_neg]; exact neg_ne_zero.mpr hh) hp
    (show d (ρ (-x 1)) = 0 by rw [map_neg, map_neg, hConst, neg_zero]) hMove
    (sub_ne_zero.mpr (sub_ne_zero.mp hGap).symm)
  change d (ρ (y 0) - ρ (y 2)) = 0
  rwa [← neg_sub, map_neg, neg_eq_zero]

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 12500000 in
/-- Any positive length orders on a moving finite horizontal alternating
path contradict the Newtonian equations on a residue curve over constants. -/
theorem finite_alternating_path_false_on_residue_curve {k A B F : Type u}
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
    (n : Fin 3 → ℕ) (hPos : ∀ i, 0 < n i) (hMax : ∀ i, n i ≤ s) (hAttained : ∃ i, n i = s)
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0)
    (u e : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹)
    (h13 : W 1 3 = (f (e 2 : A))⁻¹) :
    let r (i : Fin 3) := z ^ n i * (u i : A)
    W 0 1 = (f (r 0))⁻¹ → W 1 2 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    ∀ I U : k, I ≠ 0 → (∑ i, X i * Y i) = algebraMap k A I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U →
    let x := alternatingPathDifferences X
    let y := alternatingPathDifferences Y
    let ρ := IsLocalRing.residue A
    (∀ i, r i ^ 2 = x i * y i) →
    (e 0 : A) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : A) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    (e 2 : A) ^ 2 = (X 1 - X 3) * (Y 1 - Y 3) →
    ρ (X 0) = ρ (X 1) → ρ (X 2) = ρ (X 3) → ρ (Y 1) = ρ (Y 2) →
    ρ (y 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    (∃ i, d (ρ (e i : A)) ≠ 0) →
    (0 < m → d (ρ (x 1)) = 0 → d (ρ (y 0)) ≠ 0 → d (d (ρ (y 0))) = 0 →
      Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1) →
    False := by
  intro r h01 h12 h23 hForceX hForceY I U hI hInertia hPotential x y ρ hSq hE₀ hE₁ hE₂
    hX₁ hX₃ hY₂ hp hh hq hVar hDimOfGeometry
  have hRegularPot : (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_sub, map_sum, map_units_inv, f.commutes]
    exact (eq_sub_of_add_eq hPotential).symm
  let ext (X : Fin 4 → A) := alternatingPathDifferences
    (alternatingPathExteriorForce X (fun j => (↑(e j)⁻¹ : A) ^ 3))
  obtain ⟨_, hForceX'⟩ := alternating_path_exact_accelerations f Dtime X r e W hSym h01 h12 h23
    h02 h03 h13 hForceX
  obtain ⟨_, hForceY'⟩ := alternating_path_exact_accelerations f Dtime Y r e W hSym h01 h12 h23
    h02 h03 h13 hForceY
  have hx₀ : ρ (x 0) = 0 := by change ρ (X 0 - X 1) = 0; rw [map_sub, hX₁, sub_self]
  have hy₁ : ρ (y 1) = 0 := by change ρ (Y 2 - Y 1) = 0; rw [map_sub, hY₂, sub_self]
  have hx₂ : ρ (x 2) = 0 := by change ρ (X 3 - X 2) = 0; rw [map_sub, hX₃, sub_self]
  obtain ⟨hTime, hAff⟩ := finite_alternating_path_large_residues_affine f hf Dtime D d hd hz hDz m s hs hD
    n u hMax hAttained x y (ext X) (ext Y) hRegularPot hForceX' hForceY' hx₀ hy₁ hx₂ hp hh hq
  obtain ⟨_, hGap, hConst, hShift, hMove, hDq⟩ :=
    alternating_path_horizontal_residue_geometry d X Y e I hI hX hInertia hE₀ hE₁ hE₂
      hX₁ hX₃ hY₂ (hAff 0).2 (hAff 1).1 (hAff 2).2 hVar
  have hDim := hDimOfGeometry (by omega) hConst hMove (hAff 0).2
  obtain ⟨a, ha, haSq⟩ := path_small_factor (y 0) (x 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) (by rw [mul_comm]; exact (hSq 0).symm)
  obtain ⟨b, hb, hbSq⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hh) (u 1) (hSq 1).symm
  obtain ⟨c, hc, hcSq⟩ := path_small_factor (y 2) (x 2)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 2) (by rw [mul_comm]; exact (hSq 2).symm)
  have hOrders (n' : Fin 3 → ℕ) (h₀ : n 0 = n' 0) (h₁ : n 1 = n' 1) (h₂ : n 2 = n' 2) : n = n' := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  rcases alternating_path_maximal_orders f.toRingHom hf hz s hs n u hMax hAttained hRegularPot with
    ⟨h₀, h₁, h₂, _⟩ | ⟨h₀, h₁, h₂, _⟩ | ⟨h₀, h₁, h₂, _⟩ | ⟨h₀, h₁, h₂, _⟩
  · have hAll : n = fun _ => s := hOrders _ h₀ h₁ h₂
    subst n
    exact finite_alternating_path_equal_order_false_on_residue_curve (B := B) f hf Dtime D d hDim hd
      hz hDz m s hs hD X Y hX u e W hSym h02 h03 h13 h01 h12 h23 hForceX hForceY I U hI hInertia
      hPotential hSq hE₀ hE₁ hE₂ hX₁ hX₃ hY₂ hp hh hq hVar
  · generalize ht : n 2 = t at h₂ ha hb hc
    have htPos := hPos 2
    rw [ht] at htPos
    have hAll : n = ![s, s, t] := hOrders _ h₀ h₁ ht
    subst n
    exact finite_alternating_path_adjacent_maximum_false f hf Dtime D d hd hz hDz m s t htPos h₂ hD
      u x y (ext X) (ext Y) a b c ha hb hc haSq hbSq hcSq hRegularPot hForceX' hForceY'
      hp hh hq hConst hMove hGap hShift
  · generalize ht : n 0 = t at h₀ ha hb hc
    have htPos := hPos 0
    rw [ht] at htPos
    have hAll : n = ![t, s, s] := hOrders _ ht h₁ h₂
    subst n
    exact finite_alternating_path_reverse_adjacent_false f hf Dtime D d hd hz hDz m s t htPos h₀ hD
      u x y (ext X) (ext Y) a b c ha hb hc haSq hbSq hcSq hRegularPot hForceX' hForceY'
      hp hh hq hConst (hDq.trans_ne hMove) hGap hShift
  · generalize ht : n 1 = t at h₁ ha hb hc
    have htPos := hPos 1
    rw [ht] at htPos
    have hAll : n = ![s, t, s] := hOrders _ h₀ ht h₂
    subst n
    exact finite_alternating_path_end_maximum_false (B := B) f hf Dtime D d hDim hd hz hDz m s t htPos h₁ hD
      u x y (ext X) (ext Y) a b c ha hb hc haSq hbSq hcSq hRegularPot hForceX' hForceY'
      hMove (hAff 0).2 hConst hGap hShift

end SaariVerification
