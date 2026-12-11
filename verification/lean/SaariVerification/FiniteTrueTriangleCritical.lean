import SaariVerification.HorizontalAffineResidue
import SaariVerification.FiniteTrueTriangleOrders
import SaariVerification.AdjacentTangentialHigherOrder

namespace SaariVerification

set_option maxHeartbeats 5100000 in
/-- The two leading relative accelerations in a triangle with a true
edge bound the horizontal time order. Equality would give the critical
adjacent equations for the two divided products. -/
theorem finite_true_triangle_horizontal_order_strict {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v H B : Aˣ) (P Q pP pQ pH pB : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A)) :
    let a := 2 * (s - t)
    let ρ := IsLocalRing.residue A
    f pP = f z ^ (3 * s) * Dtime (Dtime (f z ^ a * f P)) →
    f pQ = f z ^ (3 * s - 2 * t) * Dtime (Dtime (f z ^ (2 * s) * f Q)) →
    f pH = f z ^ (3 * s) * Dtime (Dtime (f (H : A))) →
    f pB = f z ^ (3 * s - 2 * t) * Dtime (Dtime (f z ^ (2 * t) * f (B : A))) →
    ρ pP = ρ (H : A) / ρ (u : A) ^ 3 → ρ pQ = -ρ (B : A) / ρ (u : A) ^ 3 →
    3 * s + a < 2 * m := by
  intro a ρ hP hQ hH hB hLeadP hLeadQ
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzρ : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hzM : z ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.residue_eq_zero_iff _).mp hzρ
  let β := ρ (u : A)
  let h := ρ (H : A)
  let b := ρ (B : A)
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hh : h ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr H.isUnit
  have hb : b ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr B.isUnit
  have hOrder : 3 * s + a ≤ 2 * m := by
    by_contra! hLt
    let n := a + 3 * s - 2 * m
    have hn : n ≠ 0 := by dsimp [n]; omega
    have hp := horizontal_scaled_force_coefficient_divisibility f hf Dtime D hzF hDz m hD
      P pP a (3 * s) n (by dsimp [n]; omega) hP
    have hP₀ : ρ pP = 0 := by rw [hp, map_mul, map_pow, hzρ, zero_pow hn, zero_mul]
    exact (div_ne_zero hh (pow_ne_zero 3 hβ)) (hLeadP.symm.trans hP₀)
  apply lt_of_le_of_ne hOrder
  intro he
  have ha : 0 < a := by dsimp [a]; omega
  have hAffH : d (d h) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      (H : A) pH 0 (3 * s) (by omega) (by simpa only [pow_zero, one_mul] using hH)
  have hAffB : d (d b) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      (B : A) pB (2 * t) (3 * s - 2 * t) (by omega) hB
  have hSecond (p q : A) (i j : ℕ) (hij : i + j = 2 * m)
      (hAcc : f q = f z ^ j * Dtime (Dtime (f z ^ i * f p))) : d (d (ρ p)) = ρ q := by
    have hA := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      p q i j 0 (by omega) hAcc
    have hdρ (a : A) := hd a
    rw [hdρ, hdρ, hA, pow_zero, one_mul]
  have hPdiv : β ^ 2 / b = ρ P := by
    apply (div_eq_iff hb).mpr
    simpa only [map_mul, map_pow, β, b] using (congrArg ρ hProductP).symm
  have hQdiv : β ^ 2 / h = ρ Q := by
    apply (div_eq_iff hh).mpr
    have hQ' : ρ Q * h = (ρ (v : A)) ^ 2 := by
      simpa only [map_mul, map_pow, h] using congrArg ρ hProductQ
    rw [hOpp, neg_sq] at hQ'
    exact hQ'.symm
  have hDP : d (d (β ^ 2 / b)) = h / β ^ 3 := by
    rw [hPdiv, hSecond P pP a (3 * s) (by omega) hP]
    exact hLeadP
  have hDQ : d (d (β ^ 2 / h)) = -b / β ^ 3 := by
    rw [hQdiv, hSecond Q pQ (2 * s) (3 * s - 2 * t) (by dsimp [a] at he; omega) hQ]
    exact hLeadQ
  exact adjacent_tangential_critical_exclusion d b h β hb hh hβ hAffB hAffH hDP hDQ

set_option maxHeartbeats 6900000 in
/-- If the large circular component varies, the first divided force
order is at least the gap between the two signed-length orders. -/
theorem finite_true_triangle_horizontal_order_at_least_gap {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v w H B : Aˣ) (P Q pP pQ pH pB : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (w : A)))⁻¹ ∈ f.toRingHom.range)
    (hVar : d (IsLocalRing.residue A (H : A)) ≠ 0) :
    let a := 2 * (s - t)
    let ρ := IsLocalRing.residue A
    f pP = f z ^ (3 * s) * Dtime (Dtime (f z ^ a * f P)) →
    f pQ = f z ^ (3 * s - 2 * t) * Dtime (Dtime (f z ^ (2 * s) * f Q)) →
    f pH = f z ^ (3 * s) * Dtime (Dtime (f (H : A))) →
    f pB = f z ^ (3 * s - 2 * t) * Dtime (Dtime (f z ^ (2 * t) * f (B : A))) →
    ρ pP = ρ (H : A) / ρ (u : A) ^ 3 → ρ pQ = -ρ (B : A) / ρ (u : A) ^ 3 →
    3 * s + 3 * (s - t) ≤ 2 * m := by
  intro a ρ hP hQ hH hB hLeadP hLeadQ
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hOrder := finite_true_triangle_horizontal_order_strict f hf Dtime D d hd hz hDz m s t hst hD
    u v H B P Q pP pQ pH pB hProductP hProductQ hOpp hP hQ hH hB hLeadP hLeadQ
  change 3 * s + a < 2 * m at hOrder
  by_contra! hSmall
  let δ := 2 * m - 3 * s
  let j := δ - a
  have hj : j ≠ 0 := by dsimp [j, δ] at *; omega
  have hGap : j < s - t := by dsimp [j, δ, a] at *; omega
  have hLargeOrder : j + 1 ≤ δ := by
    have ha : 0 < a := by dsimp [a]; omega
    dsimp [j] at *
    omega
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := by
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hPP := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    P pP a (3 * s) j (by dsimp [j, δ]; omega) hP
  have hQQ := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    Q pQ (2 * s) (3 * s - 2 * t) j (by dsimp [j, δ, a]; omega) hQ
  have hHH := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    (H : A) pH 0 (3 * s) δ (by dsimp [δ]; omega)
    (by simpa only [pow_zero, one_mul] using hH)
  have hBB := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    (B : A) pB (2 * t) (3 * s - 2 * t) δ (by dsimp [δ]; omega) hB
  have hDvd (p q : A) (hp : D (D p) = z ^ δ * q) : z ^ (j + 1) ∣ D (D p) := by
    refine ⟨z ^ (δ - (j + 1)) * q, ?_⟩
    rw [hp, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hLargeOrder]
  obtain ⟨coefficient, hDifference, _⟩ := triangle_divided_square_difference f.toRingHom hf hz s t ht hst
    u v w hOpp hPotential
  have hPotentialDvd : z ^ (s - t) ∣ (B : A) * P - (H : A) * Q := by
    refine ⟨coefficient, ?_⟩
    rw [mul_comm (B : A) P, mul_comm (H : A) Q, hProductP, hProductQ]
    exact hDifference
  have hProduct : ρ (B : A) * ρ P = (ρ (u : A)) ^ 2 := by
    rw [mul_comm]
    simpa only [map_mul, map_pow] using congrArg ρ hProductP
  have hu : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hB₀ : ρ (B : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr B.isUnit
  have hH₀ : ρ (H : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr H.isUnit
  have hConst := adjacent_tangential_lower_order_residue_constants D d hd hz.ne_zero hzM hDz
    j (s - t) hj hGap (B : A) (H : A) P Q pP pQ
    (hDvd _ _ hBB) (hDvd _ _ hHH) hPP hQQ hPotentialDvd (ρ (u : A)) hu
    hB₀ hH₀ hLeadP hLeadQ hProduct
  exact hVar hConst.2.1


/-- Relative acceleration on an oriented triangle edge. The two
relative positions are measured from their common initial body. -/
def triangleRelativeNewtonForce {F : Type*} [Field F] (p q r₁ r₂ r₃ exterior : F) : F :=
  -2 * p / r₁ ^ 3 - q / r₂ ^ 3 + (q - p) / r₃ ^ 3 + exterior

/-- The interior force with the two maximal inverse cubes scaled
together. The last three arguments are the divided inverse lengths. -/
def triangleInteriorRelativeForce {A : Type*} [CommRing A]
    (z : A) (g : ℕ) (p q uInv vInv wInv : A) : A :=
  -2 * p * uInv ^ 3 - q * vInv ^ 3 + z ^ (3 * g) * (q - p) * wInv ^ 3

private def triangleScaledRelativeForce {A : Type*} [CommRing A]
    (z : A) (s t w : ℕ) (u v r : Aˣ) (p q exterior : A) : A :=
  triangleInteriorRelativeForce z (s - t) p q (↑u⁻¹ : A) (↑v⁻¹ : A) (↑r⁻¹ : A) +
    z ^ (3 * s - w) * exterior

set_option maxHeartbeats 2400000 in
private theorem triangle_scaled_relative_force_map {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) {z : A} (hz : f z ≠ 0) (s t w : ℕ) (ht : t ≤ s) (hw : w ≤ 3 * s)
    (u v r : Aˣ) (p q exterior : A) :
    f (triangleScaledRelativeForce z s t w u v r p q exterior) = f z ^ (3 * s - w) *
      triangleRelativeNewtonForce (f z ^ w * f p) (f z ^ w * f q)
        (f z ^ s * f (u : A)) (f z ^ s * f (v : A)) (f z ^ t * f (r : A)) (f exterior) := by
  let Z := f z
  let C := Z ^ (3 * s - w)
  have hTerm (j : ℕ) (hj : j ≤ s) (v₀ : Aˣ) (p₀ : F) :
      C * (Z ^ w * p₀ / (Z ^ j * f (v₀ : A)) ^ 3) =
        Z ^ (3 * (s - j)) * p₀ * (f (v₀ : A))⁻¹ ^ 3 := by
    have hW : C * Z ^ w = Z ^ (3 * s) := by
      dsimp only [C]
      rw [← pow_add, Nat.sub_add_cancel hw]
    have hZ : Z ^ (3 * s) = Z ^ (3 * (s - j)) * (Z ^ j) ^ 3 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [mul_div_assoc, ← mul_assoc C, hW, hZ, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
    have hCancel : (Z ^ j) ^ 3 * ((Z ^ j) ^ 3)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 3 (pow_ne_zero j hz))
    calc
      _ = (Z ^ (3 * (s - j)) * p₀) * ((Z ^ j) ^ 3 * ((Z ^ j) ^ 3)⁻¹) * (f (v₀ : A) ^ 3)⁻¹ := by ring
      _ = _ := by rw [hCancel, mul_one]
  symm
  calc
    _ = -2 * (C * (Z ^ w * f p / (Z ^ s * f (u : A)) ^ 3)) -
        C * (Z ^ w * f q / (Z ^ s * f (v : A)) ^ 3) +
        C * (Z ^ w * (f q - f p) / (Z ^ t * f (r : A)) ^ 3) + C * f exterior := by
      change C * triangleRelativeNewtonForce (Z ^ w * f p) (Z ^ w * f q)
        (Z ^ s * f (u : A)) (Z ^ s * f (v : A)) (Z ^ t * f (r : A)) (f exterior) = _
      unfold triangleRelativeNewtonForce
      ring
    _ = _ := by
      rw [hTerm s le_rfl u, hTerm s le_rfl v, hTerm t ht r]
      simp only [triangleScaledRelativeForce, triangleInteriorRelativeForce, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        map_units_inv, Nat.sub_self, mul_zero, pow_zero, one_mul, C, Z]
      ring

set_option maxHeartbeats 6700000 in
private theorem finite_true_triangle_relative_force_coefficients {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    {z : A} (hz : Irreducible z) (s t : ℕ) (hst : t < s)
    (u v r H B : Aˣ) (P Q exteriorP exteriorH exteriorB exteriorQ : A)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A)) :
    let a := 2 * (s - t)
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    let px := f z ^ a * f P
    let qx := f (H : A)
    let py := f z ^ (2 * t) * f (B : A)
    let qy := f z ^ (2 * s) * f Q
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f exteriorP) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f exteriorH) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f exteriorB) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f exteriorQ) →
    let ρ := IsLocalRing.residue A
    ∃ pP pQ pH pB : A,
      f pP = f z ^ (3 * s) * Dtime (Dtime px) ∧
      f pQ = f z ^ (3 * s - 2 * t) * Dtime (Dtime qy) ∧
      f pH = f z ^ (3 * s) * Dtime (Dtime qx) ∧
      f pB = f z ^ (3 * s - 2 * t) * Dtime (Dtime py) ∧
      ρ pP = ρ (H : A) / ρ (u : A) ^ 3 ∧ ρ pQ = -ρ (B : A) / ρ (u : A) ^ 3 := by
  intro a r₁ r₂ r₃ px qx py qy hForceP hForceH hForceB hForceQ
  let pP := triangleScaledRelativeForce z s t 0 u v r (z ^ a * P) (H : A) exteriorP
  let pH := triangleScaledRelativeForce z s t 0 v u r (H : A) (z ^ a * P) exteriorH
  let pB := triangleScaledRelativeForce z s t (2 * t) u v r (B : A) (z ^ a * Q) exteriorB
  let pQ := triangleScaledRelativeForce z s t (2 * t) v u r (z ^ a * Q) (B : A) exteriorQ
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hy : f z ^ (2 * t) * f (z ^ a * Q) = qy := by
    change f z ^ (2 * t) * f (z ^ a * Q) = f z ^ (2 * s) * f Q
    rw [map_mul, map_pow, ← mul_assoc, ← pow_add, show 2 * t + a = 2 * s by dsimp [a]; omega]
  have hx : f (z ^ a * P) = px := by simp only [px, map_mul, map_pow]
  have hP : f pP = f z ^ (3 * s) * Dtime (Dtime px) := by
    rw [hForceP]
    simpa only [Nat.sub_zero, pow_zero, one_mul, hx] using
      triangle_scaled_relative_force_map f hzF s t 0 hst.le (by omega) u v r (z ^ a * P) (H : A) exteriorP
  have hH : f pH = f z ^ (3 * s) * Dtime (Dtime qx) := by
    rw [hForceH]
    simpa only [Nat.sub_zero, pow_zero, one_mul, hx] using
      triangle_scaled_relative_force_map f hzF s t 0 hst.le (by omega) v u r (H : A) (z ^ a * P) exteriorH
  have hB : f pB = f z ^ (3 * s - 2 * t) * Dtime (Dtime py) := by
    rw [hForceB]
    simpa only [hy] using
      triangle_scaled_relative_force_map f hzF s t (2 * t) hst.le (by omega) u v r (B : A) (z ^ a * Q) exteriorB
  have hQ : f pQ = f z ^ (3 * s - 2 * t) * Dtime (Dtime qy) := by
    rw [hForceQ]
    simpa only [hy] using
      triangle_scaled_relative_force_map f hzF s t (2 * t) hst.le (by omega) v u r (z ^ a * Q) (B : A) exteriorQ
  let ρ := IsLocalRing.residue A
  have hzρ : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hPow (j : ℕ) (hj : j ≠ 0) : ρ z ^ j = 0 := by rw [hzρ, zero_pow hj]
  have ha : a ≠ 0 := by dsimp [a]; omega
  have hLeadP : ρ pP = ρ (H : A) / ρ (u : A) ^ 3 := by
    simp only [pP, triangleScaledRelativeForce, triangleInteriorRelativeForce, map_add, map_sub, map_mul, map_pow, map_units_inv,
      Nat.sub_zero, hPow a ha, hPow (3 * (s - t)) (by omega), hPow (3 * s) (by omega),
      zero_mul, mul_zero, add_zero, zero_sub]
    have hOpp' : ρ (v : A) = -ρ (u : A) := hOpp
    rw [hOpp', inv_neg, div_eq_mul_inv, ← inv_pow]
    ring
  have hLeadQ : ρ pQ = -ρ (B : A) / ρ (u : A) ^ 3 := by
    simp only [pQ, triangleScaledRelativeForce, triangleInteriorRelativeForce, map_add, map_sub, map_mul, map_neg, map_pow, map_units_inv,
      hPow a ha, hPow (3 * (s - t)) (by omega), hPow (3 * s - 2 * t) (by omega),
      zero_mul, mul_zero, add_zero, zero_sub, neg_zero, div_eq_mul_inv, inv_pow, neg_mul]
  exact ⟨pP, pQ, pH, pB, hP, hQ, hH, hB, hLeadP, hLeadQ⟩

set_option maxHeartbeats 7600000 in
/-- The exact relative Newton equations for a triangle with one true
edge force a positive delay in the divided accelerations, beyond the
critical adjacent order. -/
theorem finite_true_triangle_newtonian_horizontal_order_strict {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v r H B : Aˣ) (P Q exteriorP exteriorH exteriorB exteriorQ : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A)) :
    let a := 2 * (s - t)
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    let px := f z ^ a * f P
    let qx := f (H : A)
    let py := f z ^ (2 * t) * f (B : A)
    let qy := f z ^ (2 * s) * f Q
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f exteriorP) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f exteriorH) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f exteriorB) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f exteriorQ) →
    3 * s + a < 2 * m := by
  intro a r₁ r₂ r₃ px qx py qy hForceP hForceH hForceB hForceQ
  obtain ⟨pP, pQ, pH, pB, hP, hQ, hH, hB, hLeadP, hLeadQ⟩ :=
    finite_true_triangle_relative_force_coefficients f hf Dtime hz s t hst u v r H B
      P Q exteriorP exteriorH exteriorB exteriorQ hOpp hForceP hForceH hForceB hForceQ
  exact finite_true_triangle_horizontal_order_strict f hf Dtime D d hd hz hDz m s t hst hD
    u v H B P Q pP pQ pH pB hProductP hProductQ hOpp hP hQ hH hB hLeadP hLeadQ

set_option maxHeartbeats 7600000 in
/-- The first divided force order in the true-edge triangle is at least
the signed-length order gap when the large circular residue varies. -/
theorem finite_true_triangle_newtonian_horizontal_order_at_least_gap {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v r H B : Aˣ) (P Q exteriorP exteriorH exteriorB exteriorQ : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (ht : 0 < t)
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (r : A)))⁻¹ ∈ f.toRingHom.range)
    (hVar : d (IsLocalRing.residue A (H : A)) ≠ 0) :
    let a := 2 * (s - t)
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    let px := f z ^ a * f P
    let qx := f (H : A)
    let py := f z ^ (2 * t) * f (B : A)
    let qy := f z ^ (2 * s) * f Q
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f exteriorP) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f exteriorH) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f exteriorB) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f exteriorQ) →
    3 * s + 3 * (s - t) ≤ 2 * m := by
  intro a r₁ r₂ r₃ px qx py qy hForceP hForceH hForceB hForceQ
  obtain ⟨pP, pQ, pH, pB, hP, hQ, hH, hB, hLeadP, hLeadQ⟩ :=
    finite_true_triangle_relative_force_coefficients f hf Dtime hz s t hst u v r H B
      P Q exteriorP exteriorH exteriorB exteriorQ hOpp hForceP hForceH hForceB hForceQ
  exact finite_true_triangle_horizontal_order_at_least_gap f hf Dtime D d hd hz hDz m s t ht hst hD
    u v r H B P Q pP pQ pH pB hProductP hProductQ hOpp hPotential hVar hP hQ hH hB hLeadP hLeadQ

set_option maxHeartbeats 4400000 in
/-- The third residue derivative of the divided square difference
equals the leading adjacent force term at the length-order gap. Above
that gap the force coefficient vanishes after reduction. -/
theorem finite_true_triangle_divided_square_third_residue {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s t j : ℕ) (ht : 0 < t) (hst : t < s)
    (hj : s - t ≤ j) (u v w H B : Aˣ) (P Q p q : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (w : A)))⁻¹ ∈ f.toRingHom.range)
    (hLargeB : z ^ (s - t + 1) ∣ D (D (B : A))) (hLargeH : z ^ (s - t + 1) ∣ D (D (H : A)))
    (hSmallP : D (D P) = z ^ j * p) (hSmallQ : D (D Q) = z ^ j * q) :
    let ρ := IsLocalRing.residue A
    let β := ρ (u : A)
    let T := ρ (B : A) * ρ (H : A)
    let c := 2 * β ^ 3 / ρ (w : A)
    ρ p = ρ (H : A) / β ^ 3 → ρ q = -ρ (B : A) / β ^ 3 →
    d (d (d c)) * β ^ 5 = ρ (z ^ (j - (s - t))) * (4 * d T * β ^ 2 - 3 * T * d (β ^ 2)) := by
  intro ρ β T c hP hQ
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hzM : z ∈ IsLocalRing.maximalIdeal A := by
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨C, he, hc⟩ := triangle_divided_square_difference f.toRingHom hf hz s t ht hst u v w hOpp hPotential
  have hProduct : (B : A) * P - (H : A) * Q = z ^ (s - t) * (C : A) := by
    rw [mul_comm (B : A) P, mul_comm (H : A) Q, hProductP, hProductQ]
    exact he
  have hThird := adjacent_higher_order_third_residue D d hd hz.ne_zero hzM hDz (s - t) j hj
    (B : A) (H : A) P Q p q (C : A) hLargeB hLargeH
    ⟨0, by rw [hSmallP, mul_zero, add_zero]⟩ ⟨0, by rw [hSmallQ, mul_zero, add_zero]⟩ hProduct
  change d (d (d (ρ (C : A)))) = ρ (z ^ (j - (s - t))) *
    (3 * d (ρ (B : A)) * ρ p + ρ (B : A) * d (ρ p) -
      (3 * d (ρ (H : A)) * ρ q + ρ (H : A) * d (ρ q))) at hThird
  have hc' : ρ (C : A) = c := hc
  rw [hc', hP, hQ] at hThird
  rw [hThird, mul_assoc]
  exact congrArg (ρ (z ^ (j - (s - t))) * ·)
    (adjacent_third_force_coefficient d (ρ (B : A)) (ρ (H : A)) β hβ)

set_option maxHeartbeats 8100000 in
/-- At and above the length-order gap the exact Newton equations
give affine divided residues and the third derivative of the
leading difference of divided squares. -/
theorem finite_true_triangle_newtonian_higher_order_residue {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v r H B : Aˣ) (P Q exteriorP exteriorH exteriorB exteriorQ : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (ht : 0 < t)
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (r : A)))⁻¹ ∈ f.toRingHom.range)
    (hVar : d (IsLocalRing.residue A (H : A)) ≠ 0) :
    let a := 2 * (s - t)
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    let px := f z ^ a * f P
    let qx := f (H : A)
    let py := f z ^ (2 * t) * f (B : A)
    let qy := f z ^ (2 * s) * f Q
    let ρ := IsLocalRing.residue A
    let β := ρ (u : A)
    let T := ρ (B : A) * ρ (H : A)
    let c := 2 * β ^ 3 / ρ (r : A)
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f exteriorP) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f exteriorH) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f exteriorB) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f exteriorQ) →
    d (d (ρ (H : A))) = 0 ∧ d (d (ρ (B : A))) = 0 ∧
    d (d (ρ P)) = 0 ∧ d (d (ρ Q)) = 0 ∧
    d (d (d c)) * β ^ 5 =
      ρ (z ^ (2 * m - (3 * s + 3 * (s - t)))) * (4 * d T * β ^ 2 - 3 * T * d (β ^ 2)) := by
  intro a r₁ r₂ r₃ px qx py qy ρ β T c hForceP hForceH hForceB hForceQ
  obtain ⟨pP, pQ, pH, pB, hP, hQ, hH, hB, hLeadP, hLeadQ⟩ :=
    finite_true_triangle_relative_force_coefficients f hf Dtime hz s t hst u v r H B
      P Q exteriorP exteriorH exteriorB exteriorQ hOpp hForceP hForceH hForceB hForceQ
  have hOrder := finite_true_triangle_horizontal_order_at_least_gap f hf Dtime D d hd hz hDz m s t ht hst hD
    u v r H B P Q pP pQ pH pB hProductP hProductQ hOpp hPotential hVar hP hQ hH hB hLeadP hLeadQ
  let δ := 2 * m - 3 * s
  let j := 2 * m - (3 * s + a)
  have hj : s - t ≤ j := by dsimp only [j, a]; omega
  have hjPos : j ≠ 0 := by omega
  have hδ : s - t + 1 ≤ δ := by dsimp only [δ]; omega
  have hδPos : δ ≠ 0 := by omega
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzρ : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hPP := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    P pP a (3 * s) j (by dsimp only [j, a]; omega) hP
  have hQQ := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    Q pQ (2 * s) (3 * s - 2 * t) j (by dsimp only [j, a]; omega) hQ
  have hHH := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    (H : A) pH 0 (3 * s) δ (by dsimp only [δ]; omega)
    (by simpa only [pow_zero, one_mul] using hH)
  have hBB := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    (B : A) pB (2 * t) (3 * s - 2 * t) δ (by dsimp only [δ]; omega) hB
  have hDvd (x q : A) (h : D (D x) = z ^ δ * q) : z ^ (s - t + 1) ∣ D (D x) := by
    rw [h]
    exact (pow_dvd_pow z hδ).trans (dvd_mul_right _ _)
  have hAff (x q : A) (i : ℕ) (hi : i ≠ 0) (h : D (D x) = z ^ i * q) : d (d (ρ x)) = 0 := by
    rw [hd, hd, h, map_mul, map_pow, hzρ, zero_pow hi, zero_mul]
  refine ⟨hAff _ _ δ hδPos hHH, hAff _ _ δ hδPos hBB, hAff _ _ j hjPos hPP, hAff _ _ j hjPos hQQ, ?_⟩
  have hThird := finite_true_triangle_divided_square_third_residue f hf D d hd hz hDz s t j ht hst hj
    u v r H B P Q pP pQ hProductP hProductQ hOpp hPotential (hDvd _ _ hBB) (hDvd _ _ hHH)
    hPP hQQ hLeadP hLeadQ
  have hExponent : j - (s - t) = 2 * m - (3 * s + 3 * (s - t)) := by dsimp only [j, a]; omega
  simpa only [hExponent] using hThird

set_option maxHeartbeats 3800000 in
/-- In the relative acceleration of the true pair, the longest-order
nontrue length gives a unit leading scaled force. Physical time
therefore cannot preserve the local valuation ring. -/
theorem finite_true_triangle_physical_time_not_regular {k A F : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    {z : A} (hz : Irreducible z) (s t : ℕ) (hst : t < s)
    (u v r H : Aˣ) (P exterior : A)
    (hForce : Dtime (Dtime (f (z ^ (2 * (s - t)) * P))) =
      triangleRelativeNewtonForce (f (z ^ (2 * (s - t)) * P)) (f (H : A))
        (f z ^ s * f (u : A)) (f z ^ s * f (v : A)) (f z ^ t * f (r : A)) (f exterior))
    (hRegular : ∀ x, Dtime (f x) ∈ f.toRingHom.range) : False := by
  let a := 2 * (s - t)
  let p := z ^ a * P
  let ρ := IsLocalRing.residue A
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzρ : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hPow (n : ℕ) (hn : n ≠ 0) : ρ z ^ n = 0 := by rw [hzρ, zero_pow hn]
  have ha : a ≠ 0 := by dsimp [a]; omega
  obtain ⟨b, hFirst⟩ := hRegular p
  obtain ⟨c, hSecond⟩ := hRegular b
  change f b = Dtime (f p) at hFirst
  change f c = Dtime (f b) at hSecond
  have hMap : f (triangleScaledRelativeForce z s t 0 u v r p (H : A) exterior) =
      f z ^ (3 * s) * Dtime (Dtime (f p)) := by
    rw [hForce]
    simpa only [Nat.sub_zero, pow_zero, one_mul] using
      triangle_scaled_relative_force_map f hzF s t 0 hst.le (by omega) u v r p (H : A) exterior
  have hEq : triangleScaledRelativeForce z s t 0 u v r p (H : A) exterior = z ^ (3 * s) * c := by
    apply hf
    rw [hMap, map_mul f _ c, map_pow f z (3 * s), hSecond, hFirst]
  have hLead := congrArg ρ hEq
  simp only [triangleScaledRelativeForce, triangleInteriorRelativeForce, p, map_add, map_sub, map_mul, map_pow, map_units_inv,
    Nat.sub_zero, hPow a ha, hPow (3 * (s - t)) (by omega), hPow (3 * s) (by omega),
    zero_mul, mul_zero, add_zero, zero_sub] at hLead
  have hH : ρ (H : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr H.isUnit
  have hv : ρ (v : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr v.isUnit
  exact (neg_ne_zero.mpr (mul_ne_zero hH (pow_ne_zero _ (inv_ne_zero hv)))) hLead

set_option maxHeartbeats 5500000 in
/-- The divided relative equations are exact in the divisor ring. The
interior force starts at a positive power of the horizontal parameter,
and the exterior powers are recorded separately. -/
theorem finite_true_triangle_divided_accelerations {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) {z : A} (hz : f z ≠ 0) (hDz : D z = 0)
    (m s t : ℕ) (hst : t < s) (hGap : 3 * s + 2 * (s - t) < 2 * m)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v r : Aˣ) (P H B Q exteriorP exteriorH exteriorB exteriorQ : A) :
    let a := 2 * (s - t)
    let j := 2 * m - (3 * s + a)
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    let px := f z ^ a * f P
    let qx := f H
    let py := f z ^ (2 * t) * f B
    let qy := f z ^ (2 * s) * f Q
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f exteriorP) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f exteriorH) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f exteriorB) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f exteriorQ) →
    D (D P) = z ^ j * triangleInteriorRelativeForce z (s - t) (z ^ a * P) H
        (↑u⁻¹ : A) (↑v⁻¹ : A) (↑r⁻¹ : A) + z ^ (2 * m - a) * exteriorP ∧
    D (D H) = z ^ (j + a) * triangleInteriorRelativeForce z (s - t) H (z ^ a * P)
        (↑v⁻¹ : A) (↑u⁻¹ : A) (↑r⁻¹ : A) + z ^ (2 * m) * exteriorH ∧
    D (D B) = z ^ (j + a) * triangleInteriorRelativeForce z (s - t) B (z ^ a * Q)
        (↑u⁻¹ : A) (↑v⁻¹ : A) (↑r⁻¹ : A) + z ^ (2 * m - 2 * t) * exteriorB ∧
    D (D Q) = z ^ j * triangleInteriorRelativeForce z (s - t) (z ^ a * Q) B
        (↑v⁻¹ : A) (↑u⁻¹ : A) (↑r⁻¹ : A) + z ^ (2 * m - 2 * s) * exteriorQ := by
  intro a j r₁ r₂ r₃ px qx py qy hP hH hB hQ
  have htSum : 2 * t + a = 2 * s := by dsimp only [a]; omega
  have hjSum : j + (3 * s + a) = 2 * m := by dsimp only [j, a]; omega
  have hX : f (z ^ a * P) = px := by simp only [px, map_mul, map_pow]
  have hY : f z ^ (2 * t) * f (z ^ a * Q) = qy := by
    change f z ^ (2 * t) * f (z ^ a * Q) = f z ^ (2 * s) * f Q
    rw [map_mul, map_pow, ← mul_assoc, ← pow_add, htSum]
  have hLift (x p q exterior : A) (w i l : ℕ) (hw : w ≤ 3 * s)
      (hOrder : 2 * m = i + (3 * s - w) + l)
      (u₁ u₂ : Aˣ)
      (hForce : Dtime (Dtime (f z ^ i * f x)) = triangleRelativeNewtonForce
        (f z ^ w * f p) (f z ^ w * f q) (f z ^ s * f (u₁ : A))
        (f z ^ s * f (u₂ : A)) (f z ^ t * f (r : A)) (f exterior)) :
      D (D x) = z ^ l * triangleInteriorRelativeForce z (s - t) p q
        (↑u₁⁻¹ : A) (↑u₂⁻¹ : A) (↑r⁻¹ : A) + z ^ (2 * m - i) * exterior := by
    have hMap := triangle_scaled_relative_force_map f hz s t w hst.le hw u₁ u₂ r p q exterior
    rw [← hForce] at hMap
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hz hDz m hD
      x (triangleScaledRelativeForce z s t w u₁ u₂ r p q exterior) i (3 * s - w) l hOrder hMap
    rw [he, triangleScaledRelativeForce, mul_add, ← mul_assoc, ← pow_add,
      show l + (3 * s - w) = 2 * m - i by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hLift P (z ^ a * P) H exteriorP 0 a j (by omega) (by omega) u v
    simpa only [pow_zero, one_mul, hX, qx, px] using hP
  · have he := hLift H H (z ^ a * P) exteriorH 0 0 (j + a) (by omega) (by omega) v u
      (by simpa only [pow_zero, one_mul, hX, qx] using hH)
    simpa only [Nat.sub_zero] using he
  · apply hLift B B (z ^ a * Q) exteriorB (2 * t) (2 * t) (j + a) (by omega) (by omega) u v
    simpa only [hY, py] using hB
  · apply hLift Q (z ^ a * Q) B exteriorQ (2 * t) (2 * s) j (by omega) (by omega) v u
    simpa only [hY, py, qy] using hQ

/-- All four exterior force exponents lie above the largest coefficient
needed for the first correction to the potential. -/
theorem finite_true_triangle_exterior_orders {m s t : ℕ}
    (hst : t ≤ s) (hGap : 3 * s + 2 * (s - t) < 2 * m) :
    let a := 2 * (s - t)
    let e := min a (2 * t)
    s + e < 2 * m - a ∧ s + e < 2 * m ∧
      s + e < 2 * m - 2 * t ∧ s + e < 2 * m - 2 * s := by
  intro a e
  have ha : e ≤ a := Nat.min_le_left _ _
  have ht : e ≤ 2 * t := Nat.min_le_right _ _
  dsimp only [a] at ha ⊢
  omega

end SaariVerification
