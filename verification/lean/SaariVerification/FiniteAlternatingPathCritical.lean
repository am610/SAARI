import SaariVerification.FiniteAlternatingPathGeometry
import SaariVerification.FiniteAlternatingPathForces
import SaariVerification.FiniteAlternatingPathAffineExclusion
import SaariVerification.FiniteAlternatingPathZeroSumExclusion

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4400000 in
/-- Scaling by the largest signed-length order cubed puts every
relative path acceleration in the local ring. -/
theorem alternating_path_scaled_relative_accelerations {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0)
    (s : ℕ) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ) (hMax : ∀ i, n i ≤ s)
    (d exterior : Fin 3 → A)
    (hForce : ∀ i, Dtime (Dtime (f (d i))) =
      alternatingPathRelativeForce (f ∘ d) (fun i => (f (z ^ n i * (u i : A)))⁻¹ ^ 3) i +
        f (exterior i)) :
    ∀ i, f (alternatingPathRelativeForce d (alternatingPathScaledWeight z s n u) i +
        z ^ (3 * s) * exterior i) = f z ^ (3 * s) * Dtime (Dtime (f (d i))) := by
  let w := alternatingPathScaledWeight z s n u
  let v (i : Fin 3) := (f (z ^ n i * (u i : A)))⁻¹ ^ 3
  have hWeight (i : Fin 3) : f (w i) = f z ^ (3 * s) * v i :=
    map_alternating_path_scaled_weight f.toRingHom hz s n u i (hMax i)
  intro i
  change f (alternatingPathRelativeForce d w i + z ^ (3 * s) * exterior i) = _
  rw [hForce]
  fin_cases i
  · change f (-2 * d 0 * w 0 - d 1 * w 1 + z ^ (3 * s) * exterior 0) =
      f z ^ (3 * s) * (-2 * f (d 0) * v 0 - f (d 1) * v 1 + f (exterior 0))
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hWeight]
    ring
  · change f (-d 0 * w 0 - 2 * d 1 * w 1 + d 2 * w 2 + z ^ (3 * s) * exterior 1) =
      f z ^ (3 * s) * (-f (d 0) * v 0 - 2 * f (d 1) * v 1 + f (d 2) * v 2 + f (exterior 1))
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hWeight]
    ring
  · change f (d 1 * w 1 - 2 * d 2 * w 2 + z ^ (3 * s) * exterior 2) =
      f z ^ (3 * s) * (f (d 1) * v 1 - 2 * f (d 2) * v 2 + f (exterior 2))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hWeight]
    ring

/-- Dividing a vanishing circular component by its length order squared leaves a unit. -/
theorem path_small_factor {A : Type*} [CommRing A] [IsDomain A]
    {z : A} {s : ℕ} (large small : A) (hLarge : IsUnit large) (u : Aˣ)
    (hSq : large * small = (z ^ s * (u : A)) ^ 2) :
    ∃ v : Aˣ, small = z ^ (2 * s) * (v : A) ∧ large * (v : A) = (u : A) ^ 2 := by
  let v := hLarge.unit⁻¹ * u ^ 2
  have hProduct : large * (v : A) = (u : A) ^ 2 := by
    rw [← hLarge.unit_spec]
    change (↑(hLarge.unit * (hLarge.unit⁻¹ * u ^ 2)) : A) = (u : A) ^ 2
    rw [← mul_assoc, mul_inv_cancel, one_mul, Units.val_pow_eq_pow_val]
  refine ⟨v, mul_left_cancel₀ hLarge.ne_zero ?_, hProduct⟩
  calc
    large * small = (z ^ s * (u : A)) ^ 2 := hSq
    _ = z ^ (2 * s) * (u : A) ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm s 2]
    _ = large * (z ^ (2 * s) * (v : A)) := by rw [← hProduct]; ring

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 13500000 in
/-- If the three path lengths have equal order at a horizontal divisor,
the potential and Newtonian equations force exactly the critical time
order. The residue equations are the critical path system, and the
sum of the two divided end residues is affine and nonzero. -/
theorem finite_alternating_path_equal_order_critical {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0)
    (u e : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹)
    (h13 : W 1 3 = (f (e 2 : A))⁻¹) :
    let r (i : Fin 3) := z ^ s * (u i : A)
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
    let p := ρ (y 0)
    let h := ρ (x 1)
    let q := ρ (y 2)
    let β (i : Fin 3) := ρ (u i : A)
    2 * m = 5 * s ∧ d (d p) = 0 ∧ d p ≠ 0 ∧ d h = 0 ∧ d (q - p) = 0 ∧ q - p ≠ 0 ∧
    (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 ∧
    ∃ v : Fin 3 → Aˣ,
      x 0 = z ^ (2 * s) * (v 0 : A) ∧ y 1 = z ^ (2 * s) * (v 1 : A) ∧
      x 2 = z ^ (2 * s) * (v 2 : A) ∧
      let a := ρ (v 0 : A)
      let b := ρ (v 1 : A)
      let c := ρ (v 2 : A)
      β 0 ^ 2 = p * a ∧ β 1 ^ 2 = h * b ∧ β 2 ^ 2 = q * c ∧
      d (d a) = -h * (β 1)⁻¹ ^ 3 ∧
      d (d b) = -p * (β 0)⁻¹ ^ 3 + q * (β 2)⁻¹ ^ 3 ∧
      d (d c) = h * (β 1)⁻¹ ^ 3 ∧ d (d (a + c)) = 0 ∧ a + c ≠ 0 := by
  intro r h01 h12 h23 hForceX hForceY I U hI hInertia hPotential x y ρ hSq
    hE₀ hE₁ hE₂ hX₁ hX₃ hY₂ hp hh hq hVar p h q β
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  let n : Fin 3 → ℕ := fun _ => s
  have hRegularPot : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_sub, map_sum, map_units_inv, f.commutes]
    exact (eq_sub_of_add_eq hPotential).symm
  have hPot : (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 := by
    have he := residue_reciprocal_sum_at_max_order f.toRingHom hf hz.ne_zero hzR
      n u s hs (fun _ => le_rfl) hRegularPot
    simpa only [n, if_pos rfl, Fin.sum_univ_three, add_assoc] using he
  obtain ⟨_, hForceX'⟩ := alternating_path_exact_accelerations f Dtime X r e W hSym h01 h12 h23
    h02 h03 h13 hForceX
  obtain ⟨_, hForceY'⟩ := alternating_path_exact_accelerations f Dtime Y r e W hSym h01 h12 h23
    h02 h03 h13 hForceY
  let ext (X : Fin 4 → A) := alternatingPathDifferences
    (alternatingPathExteriorForce X (fun j => (↑(e j)⁻¹ : A) ^ 3))
  let v₀ (i : Fin 3) : A := (↑(u i)⁻¹ : A) ^ 3
  let force (a : Fin 3 → A) (ext : Fin 3 → A) (i : Fin 3) :=
    alternatingPathRelativeForce a v₀ i + z ^ (3 * s) * ext i
  have hScaled (a exterior : Fin 3 → A)
      (he : ∀ i, Dtime (Dtime (f (a i))) =
        alternatingPathRelativeForce (f ∘ a) (fun i => (f (r i))⁻¹ ^ 3) i + f (exterior i)) :
      ∀ i, f (force a exterior i) = f z ^ (3 * s) * Dtime (Dtime (f (a i))) := by
    have hWeight : alternatingPathScaledWeight z s n u = v₀ := by
      funext i
      simp [alternatingPathScaledWeight, n, v₀]
    simpa only [hWeight, force] using alternating_path_scaled_relative_accelerations
      f Dtime hzF s n u (fun _ => le_rfl) a exterior he
  have hXScale := hScaled x (ext X) hForceX'
  have hYScale := hScaled y (ext Y) hForceY'
  obtain ⟨a, ha, haSq⟩ := path_small_factor (y 0) (x 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) (by rw [mul_comm]; exact (hSq 0).symm)
  obtain ⟨b, hb, hbSq⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hh) (u 1) (hSq 1).symm
  obtain ⟨c, hc, hcSq⟩ := path_small_factor (y 2) (x 2)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 2) (by rw [mul_comm]; exact (hSq 2).symm)
  have hSmallZero (t : A) : ρ (z ^ (2 * s) * t) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 2 * s ≠ 0), zero_mul]
  have hx₀ : ρ (x 0) = 0 := by rw [ha, hSmallZero]
  have hx₂ : ρ (x 2) = 0 := by rw [hc, hSmallZero]
  have hy₁ : ρ (y 1) = 0 := by rw [hb, hSmallZero]
  have hExtZero (t : A) : ρ (z ^ (3 * s) * t) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  have hV (i : Fin 3) : ρ (v₀ i) = (β i)⁻¹ ^ 3 := by
    change ρ ((↑(u i)⁻¹ : A) ^ 3) = _
    rw [map_pow, map_units_inv]
  have hResA : ρ (force x (ext X) 0) = -h * (β 1)⁻¹ ^ 3 := by
    change ρ (-2 * x 0 * v₀ 0 - x 1 * v₀ 1 + z ^ (3 * s) * ext X 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, hx₀, hExtZero, zero_mul, mul_zero, add_zero, zero_sub, hV]
    rw [neg_mul]
  have hResB : ρ (force y (ext Y) 1) = -p * (β 0)⁻¹ ^ 3 + q * (β 2)⁻¹ ^ 3 := by
    change ρ (-y 0 * v₀ 0 - 2 * y 1 * v₀ 1 + y 2 * v₀ 2 + z ^ (3 * s) * ext Y 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, hy₁, hExtZero, zero_mul, mul_zero, add_zero, sub_zero, hV]
    rfl
  have hResC : ρ (force x (ext X) 2) = h * (β 1)⁻¹ ^ 3 := by
    change ρ (x 1 * v₀ 1 - 2 * x 2 * v₀ 2 + z ^ (3 * s) * ext X 2) = _
    simp only [map_add, map_sub, map_mul, hx₂, hExtZero, zero_mul, mul_zero, add_zero, sub_zero, hV]
    rfl
  have hSmallA : f (force x (ext X) 0) =
      f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f (a : A))) := by
    have he := hXScale 0
    rw [ha, map_mul, map_pow] at he
    exact he
  have hSmallB : f (force y (ext Y) 1) =
      f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f (b : A))) := by
    have he := hYScale 1
    rw [hb, map_mul, map_pow] at he
    exact he
  have hSmallC : f (force x (ext X) 2) =
      f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f (c : A))) := by
    have he := hXScale 2
    rw [hc, map_mul, map_pow] at he
    exact he
  have hLower := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz
    m hD (a : A) (force x (ext X) 0) (2 * s) (3 * s) hSmallA
    (hResA.trans_ne (mul_ne_zero (neg_ne_zero.mpr hh) (pow_ne_zero _ (inv_ne_zero (hβ 1)))))
  have hLargeAffine (a ext : Fin 3 → A) (he : ∀ i,
      f (force a ext i) = f z ^ (3 * s) * Dtime (Dtime (f (a i)))) (i : Fin 3) :
      d (d (ρ (a i))) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      (a i) (force a ext i) 0 (3 * s) (by omega) (by simpa only [pow_zero, one_mul] using he i)
  have hP := hLargeAffine y (ext Y) hYScale 0
  have hH := hLargeAffine x (ext X) hXScale 1
  have hQ := hLargeAffine y (ext Y) hYScale 2
  obtain ⟨_, hDiff, hConstH, hConstGap, hMove, _⟩ :=
    alternating_path_horizontal_residue_geometry d X Y e I hI hX hInertia hE₀ hE₁ hE₂
      hX₁ hX₃ hY₂ hP hH hQ hVar
  have hASq : β 0 ^ 2 = p * ρ (a : A) := by
    simpa only [map_mul, map_pow] using (congrArg ρ haSq).symm
  have hBSq : β 1 ^ 2 = h * ρ (b : A) := by
    simpa only [map_mul, map_pow] using (congrArg ρ hbSq).symm
  have hCSq : β 2 ^ 2 = q * ρ (c : A) := by
    simpa only [map_mul, map_pow] using (congrArg ρ hcSq).symm
  have hCritical : 2 * m = 5 * s := by
    apply le_antisymm _ (by omega)
    apply le_of_not_gt
    intro he
    have hAffine (a coeff : A) (ha :
        f coeff = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f a))) :
        d (d (ρ a)) = 0 :=
      horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
        a coeff (2 * s) (3 * s) (by omega) ha
    exact alternating_path_affine_small_components_false d p h q (ρ (a : A)) (ρ (b : A)) (ρ (c : A))
      hMove hP hConstH hDiff hConstGap (hAffine _ _ hSmallA) (hAffine _ _ hSmallB)
      (hAffine _ _ hSmallC) (β 0) (β 1) (β 2) (hβ 0) (hβ 1) (hβ 2) hASq hBSq hCSq hPot
  have hCritResidue (a coeff : A) (ha :
      f coeff = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f a))) :
      d (d (ρ a)) = ρ coeff := by
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD a coeff
      (2 * s) (3 * s) 0 (by omega) ha
    rw [hd, hd, he, pow_zero, one_mul]
  have hForceA := (hCritResidue _ _ hSmallA).trans hResA
  have hForceB := (hCritResidue _ _ hSmallB).trans hResB
  have hForceC := (hCritResidue _ _ hSmallC).trans hResC
  have hAffineSum : d (d (ρ (a : A) + ρ (c : A))) = 0 := by
    rw [map_add, map_add, hForceA, hForceC, neg_mul, neg_add_cancel]
  have hNonzeroSum : ρ (a : A) + ρ (c : A) ≠ 0 :=
    critical_alternating_path_zero_sum_false d p h q (ρ (a : A)) (ρ (b : A)) (ρ (c : A))
      (β 0) (β 1) (β 2) hp hh hMove hP hConstH hDiff hConstGap (hβ 0) (hβ 1) (hβ 2)
      hASq hBSq hCSq hPot hForceA hForceB
  exact ⟨hCritical, hP, hMove, hConstH, hConstGap, hDiff, hPot,
    ![a, b, c], ha, hb, hc, hASq, hBSq, hCSq, hForceA, hForceB, hForceC, hAffineSum, hNonzeroSum⟩

end SaariVerification
