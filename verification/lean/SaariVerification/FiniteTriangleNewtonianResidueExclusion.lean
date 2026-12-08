import SaariVerification.FiniteTriangleResidueConstantExclusion

namespace SaariVerification

open scoped BigOperators

universe u

private theorem triangle_centered_exterior_force_residue_value {k A : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (e : Fin 3 → Aˣ) (c : Fin 3 → A) (w : IsLocalRing.ResidueField A)
    (hw : ∀ j, IsLocalRing.residue A (c j) = w) (i : Fin 3) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    ρ (triangleCenteredExteriorForce (k := k) e c i) =
      ∑ j, ((if i = j then w else 0) - algebraMap k K (3 : k)⁻¹ * w) *
        (ρ (e j : A) ^ 3)⁻¹ := by
  intro K ρ
  let μ := algebraMap k K (3 : k)⁻¹
  let a (j : Fin 3) := (ρ (e j : A) ^ 3)⁻¹
  have hInv (j : Fin 3) : ρ ((↑(e j)⁻¹ : A) ^ 3) = a j := by
    rw [map_pow, map_units_inv, inv_pow]
  have hC (j : Fin 3) : ρ (c j) = w := hw j
  have hGround : ρ (algebraMap k A (3 : k)⁻¹) = μ := rfl
  have hLeft : ρ (triangleCenteredExteriorForce (k := k) e c i) =
      w * a i - μ * (∑ j, w * a j) := by
    simp only [triangleCenteredExteriorForce, map_sub, map_mul, map_sum, hGround, hC, hInv]
  have hDiagonal : (∑ j, (if i = j then w else 0) * a j) = w * a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hLeft]
  change _ = ∑ j, ((if i = j then w else 0) - μ * w) * a j
  simp only [sub_mul, Finset.sum_sub_distrib, hDiagonal]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]

set_option maxHeartbeats 3100000 in
/-- The scaled Newtonian and conservation equations exclude the isolated
horizontal triangle over a curve residue field for both admissible orders. -/
theorem finite_triangle_horizontal_false_over_residue_constants {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m n : ℕ) (hn : 0 < n) (hOrder : 3 * n ≤ 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u e : Fin 3 → Aˣ) (x y exteriorX : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hX : ∀ i, Dtime (Dtime (f (x i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (exteriorX i))
    (wPlus wMinus : Aˣ)
    (hY : ∀ i, Dtime (Dtime (f z ^ (2 * n) * f (y i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) +
        f (triangleCenteredExteriorForce (k := k) e (fun j => 4 * (wMinus : A) - z ^ (2 * n) * y j) i))
    (hVariation : 3 * n < 2 * m → ∃ j, d (IsLocalRing.residue A (e j : A)) ≠ 0)
    (I : k) (P L J E : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J)
    (hKinetic : (∑ i : Fin 4, D (Fin.cons (α := fun _ => A) (3 * (wPlus : A)) (fun j => x j - ↑wPlus) i) *
      D (Fin.cons (α := fun _ => A) (3 * (wMinus : A)) (fun j => z ^ (2 * n) * y j - ↑wMinus) i)) =
      z ^ (2 * m) * E)
    (a b : IsLocalRing.ResidueField A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hdA : d a = 0) (hdB : d b = 0)
    (hOuterX : IsLocalRing.residue A (4 * (wPlus : A)) = -a)
    (hOuterY : IsLocalRing.residue A (4 * (wMinus : A)) = -b)
    (hExterior : ∀ j, (e j : A) ^ 2 = (4 * (wPlus : A) - x j) * (4 * (wMinus : A) - z ^ (2 * n) * y j))
    (U : k)
    (hPotential : (∑ i, (f z ^ n * f (u i : A))⁻¹) + (∑ j, (f (e j : A))⁻¹) =
      algebraMap k F U) : False := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  let xA := Sum.elim x y
  let δ := 2 * m - 3 * n
  let c (j : Fin 3) := 4 * (wMinus : A) - z ^ (2 * n) * y j
  let extY := triangleCenteredExteriorForce (k := k) e c
  let g := Sum.elim (fun j => z ^ (δ + 2 * n) * exteriorX j) (fun j => z ^ δ * extY j)
  let μ := algebraMap k K (3 : k)⁻¹
  let weight : (Fin 3 ⊕ Fin 3) → Fin 3 → K :=
    Sum.elim (fun _ _ => 0) (fun i j => (if i = j then -b else 0) - μ * (-b))
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzR : ρ z = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz₂ : 2 * n ≠ 0 := by omega
  have hLift (j : ℕ) (p e : A) :
      f (p + z ^ j * e) = f z ^ j * ((f z ^ j)⁻¹ * f p + f e) := by
    rw [map_add, map_mul, map_pow, mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hzF), one_mul]
  have hDX (i : Fin 3) :
      D (D (x i)) = z ^ δ * (triangleLiftedForce u x i + z ^ (3 * n) * exteriorX i) := by
    have hL := hLift (3 * n) (triangleLiftedForce u x i) (exteriorX i)
    rw [← hX i] at hL
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (x i) _ 0 (3 * n) δ (by dsimp [δ]; omega) (by simpa only [pow_zero, one_mul] using hL)
    simpa only [pow_zero, one_mul] using he
  have hDY (i : Fin 3) :
      D (D (y i)) = z ^ δ * (triangleLiftedForce u y i + z ^ n * extY i) := by
    have hL := hLift n (triangleLiftedForce u y i) (extY i)
    change f (triangleLiftedForce u y i + z ^ n * extY i) =
      f z ^ n * ((f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i)) at hL
    have hEval : (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i) =
        Dtime (Dtime (f z ^ (2 * n) * f (y i))) := (hY i).symm
    rw [hEval] at hL
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (y i) _ (2 * n) n δ (by dsimp [δ]; omega) hL
    simpa only [pow_zero, one_mul] using he
  have hForce (i : Fin 3 ⊕ Fin 3) : D (D (xA i)) =
      z ^ δ * Sum.elim (triangleLiftedForce u (xA ∘ Sum.inl)) (triangleLiftedForce u (xA ∘ Sum.inr)) i +
        z ^ n * g i := by
    cases i with
    | inl j =>
      change D (D (x j)) = z ^ δ * triangleLiftedForce u x j + z ^ n * (z ^ (δ + 2 * n) * exteriorX j)
      rw [hDX, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 3
      omega
    | inr j =>
      change D (D (y j)) = z ^ δ * triangleLiftedForce u y j + z ^ n * (z ^ δ * extY j)
      rw [hDY, mul_add, mul_left_comm (z ^ δ) (z ^ n)]
  have hInner (hδ : δ = 0) : (∑ i, d (ρ (x i)) * d (ρ (y i))) = 0 := by
    have hCritical : 3 * n = 2 * m := by dsimp [δ] at hδ; omega
    obtain ⟨⟨aPlus, hPlus⟩, ⟨aMinus, hMinus⟩⟩ := horizontal_triangle_center_velocity_dvd
      D hDz n m (by omega) wPlus wMinus I P L J hInertia hAngular
    exact horizontal_triangle_kinetic_residue_zero D d hd hz.ne_zero hzR hDz n m (by omega) x y hx hy
      wPlus wMinus aPlus aMinus E hPlus hMinus hKinetic
  have hGeom (j : Fin 3) : ρ (e j : A) ^ 2 = b * (a + ρ (x j)) := by
    calc
      _ = (ρ (4 * (wPlus : A)) - ρ (x j)) *
          (ρ (4 * (wMinus : A)) - ρ z ^ (2 * n) * ρ (y j)) := by
        simpa only [map_mul, map_pow, map_sub] using congrArg ρ (hExterior j)
      _ = _ := by
        rw [hOuterX, hOuterY, hzR, zero_pow hz₂, zero_mul, sub_zero]
        ring
  have hC (j : Fin 3) : ρ (c j) = -b := by
    simp only [c, map_sub, map_mul, map_pow, hzR, zero_pow hz₂, zero_mul, sub_zero]
    exact hOuterY
  let weights := if δ = 0 then weight else fun _ _ => (0 : K)
  have hLeading (i : Fin 3 ⊕ Fin 3) : ρ (g i) =
      ∑ j, weights i j * (ρ (e j : A) ^ 3)⁻¹ := by
    have hExp : δ + 2 * n ≠ 0 := by omega
    cases i with
    | inl j =>
      simp only [g, Sum.elim_inl, map_mul, map_pow, hzR, zero_pow hExp, zero_mul]
      by_cases hδ : δ = 0 <;> simp [weights, hδ, weight]
    | inr j =>
      by_cases hδ : δ = 0
      · simp only [g, Sum.elim_inr, hδ, pow_zero, one_mul, weights, if_pos rfl, weight]
        exact triangle_centered_exterior_force_residue_value e c (-b) hC j
      · simp [g, hzR, hδ, weights]
  have hWeights (i : Fin 3 ⊕ Fin 3) (j : Fin 3) : d (weights i j) = 0 := by
    have hμ : d μ = 0 := d.map_algebraMap _
    by_cases hδ : δ = 0
    · rw [show weights = weight from if_pos hδ]
      cases i with
      | inl i => exact map_zero d
      | inr i =>
        change d ((if i = j then -b else 0) - μ * (-b)) = 0
        have hDiff : d (-b) = 0 := by rw [map_neg, hdB, neg_zero]
        simp only [map_sub, d.leibniz, hDiff, hμ, smul_zero, add_zero, sub_zero]
        split_ifs <;> simp only [hDiff, map_zero]
    · rw [show weights = _ from if_neg hδ]
      exact map_zero d
  have hPotentialA : (∑ i, (↑(u i)⁻¹ : A)) + z ^ n * (∑ j, (↑(e j)⁻¹ : A)) =
      z ^ n * algebraMap k A U := by
    apply hf
    have hScale (i : Fin 3) : (f (u i : A))⁻¹ =
        f z ^ n * (f z ^ n * f (u i : A))⁻¹ := by
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n hzF), mul_one]
    simp only [map_add, map_sum, map_mul, map_pow, map_units_inv, f.commutes]
    simp only [hScale, ← Finset.mul_sum, ← mul_add, hPotential]
  have hPositionVariation (hδ : δ ≠ 0) : ∃ j, d (ρ (x j)) ≠ 0 := by
    letI : CharZero K := Algebra.charZero_of_charZero k K
    obtain ⟨j, hj⟩ := hVariation (by dsimp [δ] at hδ; omega)
    refine ⟨j, fun hX₀ => ?_⟩
    have he := congrArg d (hGeom j)
    rw [pow_two, d.leibniz, d.leibniz, map_add, hdA, hdB, hX₀, zero_add,
      smul_zero, smul_zero, zero_add, smul_eq_mul] at he
    have he' : ((2 : K) * ρ (e j : A)) * d (ρ (e j : A)) = 0 := by linear_combination he
    have hE : ρ (e j : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e j).isUnit
    exact hj ((mul_eq_zero.mp he').resolve_left (mul_ne_zero (by norm_num) hE))
  exact horizontal_triangle_false_over_residue_constants (B := B) D d hd hDim hz hDz δ n hn xA u e
    hx hy hInner hPositionVariation hSq g hForce a b ha hb hdA hdB hGeom
    weights hWeights hLeading U hPotentialA

end SaariVerification
