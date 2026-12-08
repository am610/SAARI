import SaariVerification.AdjacentTangentialDynamics

/-!
The first nonzero small-component accelerations force a differential
identity between the two length products at a horizontal uniformizer.
-/
namespace SaariVerification

/-- Leibniz expansion for the third derivative of a product. -/
theorem derivation_three_apply_mul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (a b : A) :
    D (D (D (a * b))) =
      D (D (D a)) * b + 3 * D (D a) * D b + 3 * D a * D (D b) + a * D (D (D b)) := by
  simp only [D.leibniz, map_add, smul_eq_mul]
  ring

/-- The leading adjacent-edge forces give a third derivative coefficient
    whose denominator divides the fifth power of the leading length. -/
theorem adjacent_third_force_coefficient {k F : Type*} [CommRing k] [Field F]
    [Algebra k F] (D : Derivation k F F) (h l b : F) (hb : b ≠ 0) :
    let p := l / b ^ 3
    let q := -h / b ^ 3
    (3 * D h * p + h * D p - (3 * D l * q + l * D q)) * b ^ 5 =
      4 * D (h * l) * b ^ 2 - 3 * (h * l) * D (b ^ 2) := by
  dsimp
  simp only [neg_div, map_neg, D.leibniz_div, D.leibniz, D.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hb]
  ring

/-- If the first divided acceleration order (j) is below the
    common length order, the residue equations force both large
    components and the common divided squared length to be constant
    under the residue derivation. -/
theorem adjacent_tangential_lower_order_residue_constants {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (j n : ℕ) (hj : j ≠ 0) (hjn : j < n) (h l a b p q : A)
    (hLarge : z ^ (j + 1) ∣ D (D h)) (lLarge : z ^ (j + 1) ∣ D (D l))
    (aSmall : D (D a) = z ^ j * p) (bSmall : D (D b) = z ^ j * q)
    (hPotential : z ^ n ∣ h * a - l * b) (β : IsLocalRing.ResidueField A) (hβ : β ≠ 0) :
    let ρ := IsLocalRing.residue A
    ρ h ≠ 0 → ρ l ≠ 0 →
    ρ p = ρ l / β ^ 3 → ρ q = -ρ h / β ^ 3 →
    ρ h * ρ a = β ^ 2 →
    d (ρ h) = 0 ∧ d (ρ l) = 0 ∧ d (ρ h * ρ a) = 0 := by
  intro ρ hh hl hp hq hLength
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hρD (a : A) : d (ρ a) = ρ (D a) := hd a
  have hz₀ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hPow (i : ℕ) (a : A) : D (z ^ i * a) = z ^ i * D a := by
    rw [D.leibniz, D.leibniz_pow]
    simp only [hDz, smul_zero, smul_eq_mul, mul_zero, add_zero]
  have hAffine (a b : A) (i : ℕ) (hi : i ≠ 0) (he : D (D a) = z ^ i * b) :
      d (d (ρ a)) = 0 := by
    rw [hρD, hρD, he, map_mul, map_pow, hz₀, zero_pow hi, zero_mul]
  obtain ⟨lh, hSecond⟩ := hLarge
  obtain ⟨ll, lSecond⟩ := lLarge
  let C (h p : A) := 3 * D h * p + h * D p
  let R (a b : A) := D b * a + 3 * b * D a
  have hThird (h a lh p : A) (hLarge : D (D h) = z ^ (j + 1) * lh)
      (hSmall : D (D a) = z ^ j * p) :
      D (D (D (h * a))) = z ^ j * C h p + z ^ (j + 1) * R a lh := by
    rw [derivation_three_apply_mul, hLarge, hSmall, hPow, hPow]
    dsimp only [C, R]
    ring
  obtain ⟨u, hu⟩ := hPotential
  have hThirdEq := congrArg (fun a => D (D (D a))) hu
  simp only [map_sub, hPow] at hThirdEq
  rw [hThird h a lh p hSecond aSmall, hThird l b ll q lSecond bSmall, pow_succ] at hThirdEq
  have hzPow : z ^ n = z ^ j * z ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn.le]
  rw [hzPow] at hThirdEq
  have hLead : C h p - C l q + z * (R a lh - R b ll) = z ^ (n - j) * D (D (D u)) := by
    apply mul_left_cancel₀ (pow_ne_zero j hz)
    linear_combination hThirdEq
  have hRes := congrArg ρ hLead
  simp only [C, map_add, map_mul, map_sub, map_pow, map_ofNat, hz₀,
    zero_pow (by omega : n - j ≠ 0), zero_mul, add_zero, ← hρD, hp, hq] at hRes
  have hOrder := adjacent_third_force_coefficient d (ρ h) (ρ l) β hβ
  dsimp only at hOrder
  rw [hRes, zero_mul] at hOrder
  have hIdentity : 4 * d (ρ h * ρ l) * (ρ h * ρ a) =
      3 * (ρ h * ρ l) * d (ρ h * ρ a) := by
    rw [hLength]
    exact sub_eq_zero.mp hOrder.symm
  exact adjacent_tangential_lower_order_constants d (ρ h) (ρ l) (ρ h) (ρ a)
    hh hl (by rw [hLength]; exact pow_ne_zero _ hβ)
    (hAffine h lh (j + 1) (Nat.succ_ne_zero j) hSecond)
    (hAffine l ll (j + 1) (Nat.succ_ne_zero j) lSecond)
    (hAffine h lh (j + 1) (Nat.succ_ne_zero j) hSecond)
    (hAffine a p j hj aSmall) hIdentity

/-- Horizontal time differentiation commutes with multiplication by a
    uniformizer power. -/
theorem horizontal_scaled_second_derivative {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hzF : f z ≠ 0) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a : A) (i : ℕ) :
    f z ^ (2 * m) * Dtime (Dtime (f z ^ i * f a)) = f z ^ i * f (D (D a)) := by
  let Δ : Derivation k F F := f z ^ (m : ℤ) • Dtime
  have hΔ (a : A) : Δ (f a) = f (D a) := by
    change f z ^ (m : ℤ) * Dtime (f a) = f (D a)
    simpa only [zpow_natCast] using (hD a).symm
  have hScale (a : A) : f z ^ (2 * m) * Dtime (Dtime (f a)) = f (D (D a)) := by
    have h := second_derivative_uniformizer_scaling Dtime hzF (m : ℤ) (f a)
    have hInt : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by
      push_cast
      rfl
    change f z ^ (2 * (m : ℤ)) * Dtime (Dtime (f a)) =
      Δ (Δ (f a)) - ((m : ℤ) : F) * (Δ (f z) / f z) * Δ (f a) at h
    simpa only [hInt, zpow_natCast, hΔ, hDz, map_zero, zero_div, mul_zero, zero_mul, sub_zero] using h
  have hDPow (i : ℕ) (a : A) : D (z ^ i * a) = z ^ i * D a := by
    rw [D.leibniz, D.leibniz_pow]
    simp only [hDz, smul_zero, smul_eq_mul, mul_zero, add_zero]
  simpa only [hDPow, map_mul, map_pow] using hScale (z ^ i * a)

/-- Comparing two scalings of a horizontal acceleration determines its
    regular coefficient. -/
theorem horizontal_scaled_acceleration_coefficient {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hzF : f z ≠ 0) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a p : A) (i s t : ℕ) (hExp : 2 * m = i + s + t)
    (hp : f p = f z ^ s * Dtime (Dtime (f z ^ i * f a))) : D (D a) = z ^ t * p := by
  apply hf
  apply mul_left_cancel₀ (pow_ne_zero i hzF)
  calc
    _ = f z ^ (2 * m) * Dtime (Dtime (f z ^ i * f a)) :=
      (horizontal_scaled_second_derivative f Dtime D hzF hDz m hD a i).symm
    _ = _ := by
      rw [map_mul f (z ^ t) p, map_pow f z t, hp, hExp, pow_add (f z) (i + s) t, pow_add (f z) i s]
      ring

/-- If the acceleration is scaled by an additional uniformizer power,
    that power divides the lifted force coefficient. -/
theorem horizontal_scaled_force_coefficient_divisibility {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hzF : f z ≠ 0) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a p : A) (i s t : ℕ) (hExp : i + s = 2 * m + t)
    (hp : f p = f z ^ s * Dtime (Dtime (f z ^ i * f a))) : p = z ^ t * D (D a) := by
  apply hf
  apply mul_left_cancel₀ (pow_ne_zero (2 * m) hzF)
  calc
    _ = f z ^ s * (f z ^ (2 * m) * Dtime (Dtime (f z ^ i * f a))) := by rw [hp]; ring
    _ = f z ^ s * (f z ^ i * f (D (D a))) := by
      rw [horizontal_scaled_second_derivative f Dtime D hzF hDz m hD a i]
    _ = f z ^ (i + s) * f (D (D a)) := by rw [pow_add]; ring
    _ = _ := by rw [hExp, pow_add, map_mul, map_pow, mul_assoc]

/-- The horizontal small-component force consists of the other edge's
    leading term and an error divisible through the common length order. -/
theorem horizontal_adjacent_force_expansion {k A F : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hzF : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hOrder : 5 * n < 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u v : Aˣ) (small large exterior : A)
    (hForce : Dtime (Dtime (f z ^ (2 * n) * f small)) =
      -2 * (f z ^ (2 * n) * f small) / (f z ^ n * f (u : A)) ^ 3 -
      f large / (f z ^ n * f (v : A)) ^ 3 + f exterior) :
    let j := 2 * m - 5 * n
    ∃ e : A, D (D small) = z ^ j * (-(large * (↑v⁻¹ : A) ^ 3)) + z ^ (n + 1) * e := by
  let j := 2 * m - 5 * n
  let p := adjacentScaledForceCoefficient z n u v small large exterior
  have hp : f p = f z ^ (3 * n) * Dtime (Dtime (f z ^ (2 * n) * f small)) := by
    rw [hForce]
    exact (adjacent_scaled_force_coefficient f hzF hzM n hn u v small large exterior).1
  have hSecond : D (D small) = z ^ j * p :=
    horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD small p
      (2 * n) (3 * n) j (by dsimp only [j]; omega) hp
  let r := -2 * small * (↑u⁻¹ : A) ^ 3 + z ^ n * exterior
  have hDvd : z ^ (n + 1) ∣ z ^ (j + 2 * n) * r :=
    (pow_dvd_pow z (by omega)).trans (dvd_mul_right _ _)
  obtain ⟨e, he⟩ := hDvd
  refine ⟨e, ?_⟩
  change D (D small) = z ^ j * (-(large * (↑v⁻¹ : A) ^ 3)) + z ^ (n + 1) * e
  have hzThree : z ^ (3 * n) = z ^ (2 * n) * z ^ n := by
    rw [← pow_add, show 3 * n = 2 * n + n by omega]
  rw [← he, hSecond, pow_add z j (2 * n)]
  dsimp only [p, r, adjacentScaledForceCoefficient]
  rw [hzThree]
  ring

/-- At a horizontal uniformizer the adjacent-edge force equations
    give the lower-order residue identities whenever (2m-5n<n). -/
theorem adjacent_tangential_lower_order_of_horizontal_forces {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    [Field F] [Algebra k F] (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hOrder : 5 * n < 2 * m) (hLower : 2 * m - 5 * n < n)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (u v : Aˣ) (a b h l exterior₁ exterior₂ : A)
    (hForce₁ : Dtime (Dtime (f z ^ (2 * n) * f a)) =
      -2 * (f z ^ (2 * n) * f a) / (f z ^ n * f (u : A)) ^ 3 -
      f l / (f z ^ n * f (v : A)) ^ 3 + f exterior₁)
    (hForce₂ : Dtime (Dtime (f z ^ (2 * n) * f b)) =
      -2 * (f z ^ (2 * n) * f b) / (f z ^ n * f (v : A)) ^ 3 -
      f h / (f z ^ n * f (u : A)) ^ 3 + f exterior₂)
    (hLarge : ∀ a ∈ ({h, l} : Set A), (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range)
    (hPotential : z ^ n ∣ h * a - l * b) :
    let ρ := IsLocalRing.residue A
    ρ h ≠ 0 → ρ l ≠ 0 → ρ (v : A) = -ρ (u : A) →
    ρ h * ρ a = (ρ (u : A)) ^ 2 →
    d (ρ h) = 0 ∧ d (ρ l) = 0 ∧ d (ρ h * ρ a) = 0 := by
  intro ρ hh hl hOpp hLength
  let j := 2 * m - 5 * n
  have hj : j ≠ 0 := by dsimp only [j]; omega
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz
  have hCoeff (a p : A) (i t : ℕ) (hExp : 2 * m = i + 3 * n + t)
      (hp : f p = f z ^ (3 * n) * Dtime (Dtime (f z ^ i * f a))) :
      D (D a) = z ^ t * p :=
    horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD a p i (3 * n) t hExp hp
  obtain ⟨p, hp, hpRes⟩ := exists_adjacent_scaled_force f hzF hzM n hn u v a l exterior₁
  obtain ⟨q, hq, hqRes⟩ := exists_adjacent_scaled_force f hzF hzM n hn v u b h exterior₂
  have aSmall : D (D a) = z ^ j * p := hCoeff a p (2 * n) j
    (by dsimp only [j]; omega) (by rw [hForce₁]; exact hp)
  have bSmall : D (D b) = z ^ j * q := hCoeff b q (2 * n) j
    (by dsimp only [j]; omega) (by rw [hForce₂]; exact hq)
  have hLarge' (a : A) (ha : a ∈ ({h, l} : Set A)) : z ^ (j + 1) ∣ D (D a) := by
    obtain ⟨s, hs⟩ := hLarge a ha
    have hs' : f s = f z ^ (3 * n) * Dtime (Dtime (f z ^ (0 : ℕ) * f a)) := by
      simpa only [pow_zero, one_mul, ← pow_mul, Nat.mul_comm n 3] using hs
    have h := hCoeff a s 0 (j + 2 * n) (by dsimp only [j]; omega) hs'
    refine ⟨z ^ (2 * n - 1) * s, ?_⟩
    rw [h, ← mul_assoc, ← pow_add, show j + 1 + (2 * n - 1) = j + 2 * n by omega]
  have hu : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  change ρ p = -ρ l / (ρ (v : A)) ^ 3 at hpRes
  change ρ q = -ρ h / (ρ (u : A)) ^ 3 at hqRes
  have hCube : (ρ (v : A)) ^ 3 = -(ρ (u : A)) ^ 3 := by rw [hOpp]; ring
  rw [hCube, div_neg, neg_div, neg_neg] at hpRes
  exact adjacent_tangential_lower_order_residue_constants D d hd hz hzM hDz j n hj hLower
    h l a b p q (hLarge' h (by simp)) (hLarge' l (by simp)) aSmall bSmall hPotential
    (ρ (u : A)) hu hh hl hpRes hqRes hLength

/-- If the limiting triple is fixed and the exterior body varies
    affinely, inertia forces its separation from the triple center
    to have zero circular product. -/
theorem adjacent_fixed_triple_null_separation {k F : Type*} [Field k] [Field F]
    [CharZero F] [Algebra k F] (D : Derivation k F F) (h l x y I : F)
    (hh : D h = 0) (hl : D l = 0) (hI : D I = 0)
    (hx : D (D x) = 0) (hy : D (D y) = 0)
    (hMove : D x ≠ 0 ∨ D y ≠ 0)
    (hInertia : 3 * x * y - h * y - l * x - h * l = 4 * I) :
    ((y = l / 3 ∧ D x ≠ 0) ∨ (x = h / 3 ∧ D y ≠ 0)) ∧ -(h * l) = 3 * I := by
  have hThree : D (3 : F) = 0 := D.map_natCast 3
  have hFour : D (4 : F) = 0 := D.map_natCast 4
  have hFirst : (3 * y - l) * D x + (3 * x - h) * D y = 0 := by
    have h := congrArg D hInertia
    simp only [map_sub, D.leibniz, smul_eq_mul, hh, hl, hI, hThree, hFour,
      mul_zero, zero_add, add_zero] at h
    linear_combination h
  have hProduct : D x * D y = 0 := by
    have h := congrArg D hFirst
    simp only [map_add, map_sub, map_zero, D.leibniz, smul_eq_mul, hThree, hh, hl,
      hx, hy, mul_zero, add_zero, sub_zero] at h
    linear_combination h / 6
  rcases hMove with hMoveX | hMoveY
  · have hDy := (mul_eq_zero.mp hProduct).resolve_left hMoveX
    have hy' : y = l / 3 := by
      rw [hDy, mul_zero, add_zero] at hFirst
      have he := (mul_eq_zero.mp hFirst).resolve_right hMoveX
      apply (eq_div_iff (by norm_num : (3 : F) ≠ 0)).mpr
      linear_combination he
    refine ⟨Or.inl ⟨hy', hMoveX⟩, ?_⟩
    rw [hy'] at hInertia
    linear_combination (3 / 4 : F) * hInertia
  · have hDx := (mul_eq_zero.mp hProduct).resolve_right hMoveY
    have hx' : x = h / 3 := by
      rw [hDx, mul_zero, zero_add] at hFirst
      have he := (mul_eq_zero.mp hFirst).resolve_right hMoveY
      apply (eq_div_iff (by norm_num : (3 : F) ≠ 0)).mpr
      linear_combination he
    refine ⟨Or.inr ⟨hx', hMoveY⟩, ?_⟩
    rw [hx'] at hInertia
    linear_combination (3 / 4 : F) * hInertia

end SaariVerification
