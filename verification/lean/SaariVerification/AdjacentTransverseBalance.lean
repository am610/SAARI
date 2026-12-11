import SaariVerification.AdjacentTangentialDynamics

/-!
At a transverse adjacent collision the two small-component accelerations
have the same leading differential coefficient. The cross forces give
opposite nonzero residues after multiplication by the large components.
-/
namespace SaariVerification

private theorem coefficient_eq_zero_of_power_shift {A : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] {z a b : A}
    (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0) {i j : ℕ} (hij : i < j)
    (h : z ^ i * a = z ^ j * b) : IsLocalRing.residue A a = 0 := by
  have hDiff : i + (j - i) = j := by omega
  have he : z ^ i * a = z ^ i * (z ^ (j - i) * b) := by
    rw [← mul_assoc, ← pow_add, hDiff]
    exact h
  have ha := mul_left_cancel₀ (pow_ne_zero i hz) he
  have hExp : j - i ≠ 0 := by omega
  rw [ha, map_mul, map_pow, hzR, zero_pow hExp, zero_mul]

private theorem transverse_adjacent_acceleration_exponent {A : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [CharZero (IsLocalRing.ResidueField A)]
    {z : A} (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (m n : ℕ) (hn : n ≠ 0)
    (δ : IsLocalRing.ResidueField A) (hd : δ ≠ 0) (a p u : A)
    (ha : IsLocalRing.residue A a ≠ 0) (hp : IsLocalRing.residue A p ≠ 0)
    (hu : IsLocalRing.residue A u = ((2 * n : IsLocalRing.ResidueField A) - 1 - m) *
      (2 * n) * δ ^ 2 * IsLocalRing.residue A a)
    (h : z ^ (2 * m) * p = z ^ (5 * n - 2) * u) : 2 * m = 5 * n - 2 := by
  rcases lt_trichotomy (2 * m) (5 * n - 2) with hLt | hEq | hGt
  · exact (hp (coefficient_eq_zero_of_power_shift hz hzR hLt h)).elim
  · exact hEq
  · have hu₀ := coefficient_eq_zero_of_power_shift hz hzR hGt h.symm
    have hn' : (n : IsLocalRing.ResidueField A) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hne : (2 * n : IsLocalRing.ResidueField A) - 1 - m ≠ 0 := by
      have hLt' : 2 * n < m + 1 := by omega
      have hLt'' : (2 * (n : ℤ)) < (m : ℤ) + 1 := by exact_mod_cast hLt'
      intro he
      have hEq' : (2 * (n : ℤ)) = (m : ℤ) + 1 := by
        exact_mod_cast (sub_eq_zero.mp (show (2 * n : IsLocalRing.ResidueField A) - (m + 1) = 0 by
          linear_combination he))
      exact (ne_of_lt hLt'') hEq'
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hne (mul_ne_zero (by norm_num) hn'))
      (pow_ne_zero _ hd)) ha (hu.symm.trans hu₀)).elim

/-- The leading transverse balance for two adjacent zero lengths of
    opposite circular types and opposite signed residues is inconsistent. -/
theorem transverse_adjacent_scaled_balance_false {A : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [CharZero (IsLocalRing.ResidueField A)]
    {z : A} (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (m n : ℕ) (hn : n ≠ 0)
    (h l a b p q u v : A) (β δ : IsLocalRing.ResidueField A)
    (hβ : β ≠ 0) (hd : δ ≠ 0) :
    let ρ := IsLocalRing.residue A
    let κ : IsLocalRing.ResidueField A := (2 * n - 1 - m) * (2 * n) * δ ^ 2
    ρ h ≠ 0 → ρ l ≠ 0 → β ^ 2 = ρ h * ρ a → β ^ 2 = ρ l * ρ b →
    ρ p = ρ l / β ^ 3 → ρ q = -(ρ h / β ^ 3) →
    ρ u = κ * ρ a → ρ v = κ * ρ b →
    z ^ (2 * m) * p = z ^ (5 * n - 2) * u →
    z ^ (2 * m) * q = z ^ (5 * n - 2) * v → False := by
  intro ρ κ hh hl ha hb hp hq hu hv hBalance₁ hBalance₂
  have ha₀ : ρ a ≠ 0 := by
    intro he
    exact (pow_ne_zero _ hβ) (by rw [ha, he, mul_zero])
  have hp₀ : ρ p ≠ 0 := by
    rw [hp]
    exact div_ne_zero hl (pow_ne_zero _ hβ)
  have hExp := transverse_adjacent_acceleration_exponent hz hzR m n hn δ hd a p u ha₀ hp₀ hu hBalance₁
  rw [← hExp] at hBalance₁ hBalance₂
  have hP := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hz) hBalance₁)
  have hQ := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hz) hBalance₂)
  rw [hu, hp] at hP
  rw [hv, hq] at hQ
  have he₁ : ρ h * (ρ l / β ^ 3) = κ * β ^ 2 := by rw [ha]; linear_combination ρ h * hP
  have he₂ : -(ρ h * (ρ l / β ^ 3)) = κ * β ^ 2 := by
    rw [hb]
    linear_combination ρ l * hQ
  have hDouble : 2 * (ρ h * (ρ l / β ^ 3)) = 0 := by linear_combination he₁ - he₂
  exact (mul_ne_zero (by norm_num : (2 : IsLocalRing.ResidueField A) ≠ 0)
    (mul_ne_zero hh (div_ne_zero hl (pow_ne_zero 3 hβ)))) hDouble

set_option maxHeartbeats 1900000 in
/-- The acceleration of a component of order `2 * n` in a transverse
    frame has a scaled lift. Its leading coefficient is unchanged by a
    regular rotation error. -/
theorem transverse_small_acceleration_coefficient {k A K : Type*}
    [Field k] [Field K] [CommRing A] [IsLocalRing A] [Algebra k A] [Algebra k K]
    (f : A →ₐ[k] K) (D : Derivation k K K) (d : Derivation k A A)
    (hD : ∀ a, f (d a) = D (f a)) {z : A}
    (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (m n : ℕ) (hn : n ≠ 0)
    (a ε : A) (V F : K) :
    let Z := f z
    let Y := Z ^ (2 * n) * f a
    D Y = Z ^ m * V + f ε * Y →
    D V = Z ^ m * F + f ε * V →
    ∃ c : A, Z ^ (2 * n - 2) * f c = Z ^ (2 * m) * F ∧
      IsLocalRing.residue A c = ((2 * n : IsLocalRing.ResidueField A) - 1 - m) *
        (2 * n) * (IsLocalRing.residue A (d z)) ^ 2 * IsLocalRing.residue A a := by
  intro Z Y hKin hAcc
  let j := 2 * n
  let c₁ : A := (j : A) * d z * a + z * (d a - ε * a)
  let c₂ : A := ((↑(j - 1) : A) - m) * d z * c₁ + z * (d c₁ - ε * c₁)
  have hPower (t : ℕ) : Z * D (Z ^ t) = (t : K) * f (d z) * Z ^ t := by
    cases t with
    | zero => simp only [pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero, mul_zero, zero_mul]
    | succ t =>
        have hZ : D Z = f (d z) := (hD z).symm
        rw [D.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, hZ, Nat.succ_sub_one, pow_succ]
        ring
  have hStep (t : ℕ) (u : K) :
      Z * D (Z ^ t * u) = Z ^ t * ((t : K) * f (d z) * u + Z * D u) := by
    simp only [D.leibniz, smul_eq_mul, mul_add]
    calc
      _ = (Z * D (Z ^ t)) * u + (Z * Z ^ t) * D u := by ring
      _ = _ := by rw [hPower]; ring
  have hPowZ (t : ℕ) (ht : 1 ≤ t) : Z ^ t = Z * Z ^ (t - 1) := by
    calc
      Z ^ t = Z ^ (1 + (t - 1)) := by rw [show 1 + (t - 1) = t by omega]
      _ = _ := by rw [pow_add, pow_one]
  have hFirst : Z * (D Y - f ε * Y) = Z ^ j * f c₁ := by
    change Z * (D (Z ^ j * f a) - f ε * (Z ^ j * f a)) = _
    rw [mul_sub, hStep]
    simp only [c₁, map_add, map_mul, map_sub, map_natCast, hD]
    ring
  have hVel : Z ^ m * V = Z ^ (j - 1) * f c₁ := by
    apply mul_left_cancel₀ hz
    rw [hKin, add_sub_cancel_right] at hFirst
    rw [hFirst, ← mul_assoc, ← hPowZ j (by dsimp only [j]; omega)]
  have hForce : Z * D (Z ^ m * V) - ((m : K) * f (d z) + Z * f ε) * (Z ^ m * V) =
      Z * (Z ^ (2 * m) * F) := by
    rw [hStep, hAcc, show 2 * m = m + m by omega, pow_add]
    ring
  have hLeading : Z * D (Z ^ m * V) - ((m : K) * f (d z) + Z * f ε) * (Z ^ m * V) =
      Z ^ (j - 1) * f c₂ := by
    rw [hVel, hStep]
    simp only [c₂, map_add, map_mul, map_sub, map_natCast, hD]
    ring
  have hExact : Z ^ (j - 2) * f c₂ = Z ^ (2 * m) * F := by
    apply mul_left_cancel₀ hz
    have hShift : Z * Z ^ (j - 2) = Z ^ (j - 1) := by
      simpa only [show j - 1 - 1 = j - 2 by omega] using
        (hPowZ (j - 1) (by dsimp only [j]; omega)).symm
    rw [← mul_assoc, hShift]
    exact hLeading.symm.trans hForce
  refine ⟨c₂, hExact, ?_⟩
  let ρ := IsLocalRing.residue A
  change ρ c₂ = _
  simp only [c₂, c₁, map_add, map_mul, map_sub, map_natCast, show ρ z = 0 from hzR, zero_mul, add_zero]
  rw [Nat.cast_sub (by dsimp only [j]; omega : 1 ≤ j)]
  push_cast [j]
  ring

set_option maxHeartbeats 1700000 in
/-- The transverse circular equations for two adjacent zeros are
    inconsistent even with regular rotation errors. -/
theorem transverse_adjacent_circular_force_false {k A K : Type*}
    [Field k] [CharZero k] [Field K] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Algebra k K] (f : A →ₐ[k] K) (hf : Function.Injective f)
    (D : Derivation k K K) (d : Derivation k A A) (hD : ∀ a, f (d a) = D (f a))
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hd : IsUnit (d z))
    (m n : ℕ) (hn : n ≠ 0) (u v : Aˣ) (h l a b exterior₁ exterior₂ ε₁ ε₂ : A) (V₁ V₂ : K) :
    let ρ := IsLocalRing.residue A
    let Z := f z
    let Y₁ := Z ^ (2 * n) * f a
    let Y₂ := Z ^ (2 * n) * f b
    let F₁ := -2 * Y₁ / (Z ^ n * f (u : A)) ^ 3 - f l / (Z ^ n * f (v : A)) ^ 3 + f exterior₁
    let F₂ := -2 * Y₂ / (Z ^ n * f (v : A)) ^ 3 - f h / (Z ^ n * f (u : A)) ^ 3 + f exterior₂
    ρ h ≠ 0 → ρ l ≠ 0 → ρ (v : A) = -ρ (u : A) →
    h * a = (u : A) ^ 2 → l * b = (v : A) ^ 2 →
    D Y₁ = Z ^ m * V₁ + f ε₁ * Y₁ → D V₁ = Z ^ m * F₁ + f ε₁ * V₁ →
    D Y₂ = Z ^ m * V₂ + f ε₂ * Y₂ → D V₂ = Z ^ m * F₂ + f ε₂ * V₂ → False := by
  intro ρ Z Y₁ Y₂ F₁ F₂ hh hl hOpp ha hb hKin₁ hAcc₁ hKin₂ hAcc₂
  let G := IsLocalRing.ResidueField A
  letI : CharZero G := Algebra.charZero_of_charZero k G
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  let β := ρ (u : A)
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hdR : ρ (d z) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hd
  have ha' : β ^ 2 = ρ h * ρ a := by simpa only [map_mul, map_pow] using (congrArg ρ ha).symm
  have hb' : β ^ 2 = ρ l * ρ b := by
    simpa only [map_mul, map_pow, hOpp, neg_sq] using (congrArg ρ hb).symm
  obtain ⟨p, hpF, hp⟩ := exists_adjacent_scaled_force f hzF hzM n hn u v a l exterior₁
  obtain ⟨q, hqF, hq⟩ := exists_adjacent_scaled_force f hzF hzM n hn v u b h exterior₂
  obtain ⟨c₁, hc₁F, hc₁⟩ := transverse_small_acceleration_coefficient f D d hD
    hzF hzR m n hn a ε₁ V₁ F₁ hKin₁ hAcc₁
  obtain ⟨c₂, hc₂F, hc₂⟩ := transverse_small_acceleration_coefficient f D d hD
    hzF hzR m n hn b ε₂ V₂ F₂ hKin₂ hAcc₂
  have hPower : 5 * n - 2 = 3 * n + (2 * n - 2) := by omega
  have hClear (g c : A) (F : K) (hF : f g = Z ^ (3 * n) * F)
      (hC : Z ^ (2 * n - 2) * f c = Z ^ (2 * m) * F) :
      z ^ (2 * m) * g = z ^ (5 * n - 2) * c := by
    apply hf
    simp only [map_mul, map_pow]
    change Z ^ (2 * m) * f g = Z ^ (5 * n - 2) * f c
    rw [hF, hPower, pow_add, mul_assoc, hC]
    ring
  have hp' : ρ p = ρ l / β ^ 3 := by
    change ρ p = ρ l / (ρ (u : A)) ^ 3
    change ρ p = -ρ l / (ρ (v : A)) ^ 3 at hp
    rw [hp, hOpp, show (-ρ (u : A)) ^ 3 = -((ρ (u : A)) ^ 3) by ring, div_neg, neg_div, neg_neg]
  exact transverse_adjacent_scaled_balance_false hz hzR m n hn h l a b p q c₁ c₂ β (ρ (d z))
    hβ hdR hh hl ha' hb' hp' (by simpa only [neg_div] using hq) hc₁ hc₂
    (hClear p c₁ F₁ hpF hc₁F) (hClear q c₂ F₂ hqF hc₂F)

end SaariVerification
