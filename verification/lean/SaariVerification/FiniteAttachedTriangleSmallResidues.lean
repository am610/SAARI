import SaariVerification.FiniteAttachedTriangleScaledForces
import SaariVerification.FiniteAttachedTriangleForce
import SaariVerification.FiniteAlternatingPathCritical
import SaariVerification.DerivationModuloPowers

namespace SaariVerification

open scoped BigOperators

/-- With constant nonzero inertia product, a varying exterior signed
length forces the ratio of the two large triangle coordinates to vary. -/
theorem attached_triangle_ratio_varies_of_exterior {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (d : Derivation k F F)
    (p q w e₀ e₁ : F) (hq : q ≠ 0) (hSum : p + q ≠ 0)
    (hInertia : d (w * (p + q)) = 0)
    (he₀ : e₀ ≠ 0) (he₁ : e₁ ≠ 0) (hSq₀ : e₀ ^ 2 = -p * w) (hSq₁ : e₁ ^ 2 = -q * w)
    (hVar : d e₀ ≠ 0 ∨ d e₁ ≠ 0) : d (p / q) ≠ 0 := by
  intro hConst
  have hShape : w * (p + q) = (p / q + 1) * (w * q) := by
    field_simp [hq]
    ring
  have hRatio : p / q + 1 ≠ 0 := by
    intro he
    have hSame : (p / q + 1) * q = p + q := by
      rw [add_mul, div_mul_cancel₀ _ hq, one_mul]
    rw [he, zero_mul] at hSame
    exact hSum hSame.symm
  rw [hShape, d.leibniz, map_add, hConst, d.map_one_eq_zero, add_zero, smul_zero,
    add_zero, smul_eq_mul] at hInertia
  have hWq : d (w * q) = 0 := (mul_eq_zero.mp hInertia).resolve_left hRatio
  have hWP : d (w * p) = 0 := by
    have he : w * p = (p / q) * (w * q) := by field_simp [hq]; ring
    rw [he, d.leibniz, hWq, hConst, smul_zero, smul_zero, add_zero]
  have hE (e a : F) (he : e ≠ 0) (hSq : e ^ 2 = -a * w) (hDa : d (w * a) = 0) : d e = 0 := by
    have hZero : d (e ^ 2) = 0 := by
      rw [hSq, neg_mul, mul_comm a w, map_neg, hDa, neg_zero]
    simp only [d.leibniz_pow, Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at hZero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (by norm_num : (2 : F) ≠ 0))).resolve_left he
  exact hVar.elim (fun he => he (hE e₀ p he₀ hSq₀ hWP)) (fun he => he (hE e₁ q he₁ hSq₁ hWq))

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 15700000 in
/-- When the attachment has smaller order, the large internal force
on its incident vertex still acts on the small attached coordinate.
This forces the stronger time bound and makes every divided triangle
coordinate affine. -/
theorem finite_attached_triangle_small_attachment_residues {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) :
    let n : Fin 4 → ℕ := ![s, s, s, t]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 →
    r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) → r 3 ^ 2 = y 2 * x 2 →
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    let ρ := IsLocalRing.residue A
    let p := ρ (x 0)
    let q := ρ (x 1)
    let w := ρ (y 2)
    let β (i : Fin 4) := ρ (u i : A)
    p ≠ 0 → q ≠ 0 → w ≠ 0 → d (p / q) ≠ 0 →
    3 * s + 2 * t ≤ 2 * m ∧ d (d p) = 0 ∧ d (d q) = 0 ∧ d (d w) = 0 ∧
    (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 ∧
    ∃ a b : IsLocalRing.ResidueField A, d (d a) = 0 ∧ d (d b) = 0 ∧
      β 0 ^ 2 = p * a ∧ β 1 ^ 2 = q * b ∧ β 2 ^ 2 = (q - p) * (b - a) := by
  intro n r hForceX hForceY hS₀ hS₁ hS₂ hS₃ hPotential ρ p q w β hp hq hw hVar
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hs : 0 < s := by omega
  let ℓ := s - t
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; omega
  have hMax (i : Fin 4) : n i ≤ s := by fin_cases i <;> first | exact le_rfl | exact hst.le
  have hZero (j : ℕ) (hj : j ≠ 0) (a : A) : ρ (z ^ j * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hj, zero_mul]
  have hu (i : Fin 4) : β i ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  obtain ⟨a, ha, haSq⟩ := path_small_factor (x 0) (y 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) hS₀.symm
  obtain ⟨b, hb, hbSq⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 1) hS₁.symm
  obtain ⟨c, hc, _⟩ := path_small_factor (y 2) (x 2)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hw) (u 3) hS₃.symm
  change y 0 = z ^ (2 * s) * (a : A) at ha
  change y 1 = z ^ (2 * s) * (b : A) at hb
  change x 2 = z ^ (2 * t) * (c : A) at hc
  have hSq₀ : β 0 ^ 2 = p * ρ (a : A) := by
    change ρ (u 0 : A) ^ 2 = ρ (x 0) * ρ (a : A)
    rw [← map_pow, ← haSq, map_mul]
  have hSq₁ : β 1 ^ 2 = q * ρ (b : A) := by
    change ρ (u 1 : A) ^ 2 = ρ (x 1) * ρ (b : A)
    rw [← map_pow, ← hbSq, map_mul]
  have hSq₂A : (u 2 : A) ^ 2 = (x 1 - x 0) * ((b : A) - (a : A)) := by
    change (z ^ s * (u 2 : A)) ^ 2 = (x 1 - x 0) * (y 1 - y 0) at hS₂
    rw [mul_pow, ← pow_mul, Nat.mul_comm s 2, hb, ha, ← mul_sub] at hS₂
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz.ne_zero)
    linear_combination hS₂
  have hSq₂ : β 2 ^ 2 = (q - p) * (ρ (b : A) - ρ (a : A)) := by
    change ρ (u 2 : A) ^ 2 = (ρ (x 1) - ρ (x 0)) * (ρ (b : A) - ρ (a : A))
    rw [← map_pow, hSq₂A, map_mul, map_sub, map_sub]
  have hPot : (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 := by
    have h := residue_reciprocal_sum_at_max_order f.toRingHom hf hz.ne_zero hzR n u s hs hMax hPotential
    change (∑ i : Fin 4, if n i = s then (β i)⁻¹ else 0) = 0 at h
    rw [Fin.sum_univ_four] at h
    change (if s = s then (β 0)⁻¹ else 0) + (if s = s then (β 1)⁻¹ else 0) +
      (if s = s then (β 2)⁻¹ else 0) + (if t = s then (β 3)⁻¹ else 0) = 0 at h
    simpa only [if_pos rfl, if_neg hst.ne, add_zero] using h
  have hForceNe := attached_triangle_internal_plus_force_ne_zero d p q (ρ (a : A)) (ρ (b : A))
    (β 0) (β 1) (β 2) hq (hu 0) (hu 1) (hu 2) hSq₀ hSq₁ hSq₂ hPot hVar
  let v := attachedTriangleScaledWeight z s n u
  let F₀ (g ext : Fin 3 → A) (i : Fin 3) :=
    attachedTriangleRelativeForce g v i + z ^ (3 * s) * ext i
  have hX := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u x extX hForceX
  have hY := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u y extY hForceY
  have hvρ (i : Fin 3) : ρ (v i.castSucc) = (β i.castSucc)⁻¹ ^ 3 := by
    have hEq (j : Fin 3) : n j.castSucc = s := by fin_cases j <;> rfl
    simpa only [if_pos (hEq i)] using residue_attached_triangle_scaled_weight hzR s n u i.castSucc (hMax _)
  have hx₂ : ρ (x 2) = 0 := by rw [hc, hZero _ (by omega)]
  have hLead : ρ (F₀ x extX 2) = -(p * (β 0)⁻¹ ^ 3 + q * (β 1)⁻¹ ^ 3) := by
    change ρ (-x 0 * v 0 - x 1 * v 1 - 2 * x 2 * v 3 + z ^ (3 * s) * extX 2) = _
    rw [map_add, hZero _ (by omega), add_zero]
    have hv₀ : ρ (v 0) = (β 0)⁻¹ ^ 3 := hvρ 0
    have hv₁ : ρ (v 1) = (β 1)⁻¹ ^ 3 := hvρ 1
    simp only [p, q, map_sub, map_mul, map_neg, hv₀, hv₁, hx₂, mul_zero, zero_mul, sub_zero]
    ring
  have hCX : f (F₀ x extX 2) = f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * t) * f (c : A))) := by
    have h := hX 2
    rwa [hc, map_mul, map_pow] at h
  have hTime : 3 * s + 2 * t ≤ 2 * m := by
    have he := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz m hD
      (c : A) (F₀ x extX 2) (2 * t) (3 * s) hCX (hLead.trans_ne (neg_ne_zero.mpr hForceNe))
    omega
  have hAffine (x coeff : A) (hF : f coeff = f z ^ (3 * s) * Dtime (Dtime (f x))) :
      d (d (ρ x)) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      x coeff 0 (3 * s) (by omega) (by simpa only [pow_zero, one_mul] using hF)
  let δ := 2 * m - 3 * s
  let μ := δ + 3 * ℓ - 2 * s
  have hδ : 2 * m = 3 * s + δ := by dsimp only [δ]; omega
  have hδp : 0 < δ := by omega
  have hμp : 0 < μ := by dsimp only [μ, ℓ]; omega
  have hZμ : z ^ δ * z ^ (3 * ℓ) = z ^ (2 * s) * z ^ μ := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [μ, ℓ]
    omega
  have hZext : z ^ δ * z ^ (3 * s) = z ^ (2 * s) * z ^ (δ + s) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  let g (i : Fin 2) := ![(a : A), (b : A)] i
  let C (i : Fin 2) := ![-2 * (a : A) * v 0 - (b : A) * v 1 + ((b : A) - (a : A)) * v 2,
    -(a : A) * v 0 - 2 * (b : A) * v 1 + ((a : A) - (b : A)) * v 2] i
  let V := y 2 * (↑(u 3)⁻¹ : A) ^ 3
  have hYsmall (i : Fin 2) : y i.castSucc = z ^ (2 * s) * g i := by
    fin_cases i
    · exact ha
    · exact hb
  have hForceSmall (i : Fin 2) : F₀ y extY i.castSucc =
      z ^ (2 * s) * C i - z ^ (3 * ℓ) * V + z ^ (3 * s) * extY i.castSucc := by
    have hv₃ : v 3 = z ^ (3 * ℓ) * (↑(u 3)⁻¹ : A) ^ 3 := rfl
    fin_cases i
    · change -2 * y 0 * v 0 - y 1 * v 1 + (y 1 - y 0) * v 2 - y 2 * v 3 +
        z ^ (3 * s) * extY 0 = z ^ (2 * s) *
          (-2 * (a : A) * v 0 - (b : A) * v 1 + ((b : A) - (a : A)) * v 2) -
          z ^ (3 * ℓ) * V + z ^ (3 * s) * extY 0
      rw [ha, hb, hv₃]
      dsimp only [V]
      ring
    · change -y 0 * v 0 - 2 * y 1 * v 1 + (y 0 - y 1) * v 2 - y 2 * v 3 +
        z ^ (3 * s) * extY 1 = z ^ (2 * s) *
          (-(a : A) * v 0 - 2 * (b : A) * v 1 + ((a : A) - (b : A)) * v 2) -
          z ^ (3 * ℓ) * V + z ^ (3 * s) * extY 1
      rw [ha, hb, hv₃]
      dsimp only [V]
      ring
  have hSmall (i : Fin 2) : d (d (ρ (g i))) = 0 := by
    have hAcc := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (y i.castSucc) (F₀ y extY i.castSucc) 0 (3 * s) δ (by omega)
      (by simpa only [pow_zero, one_mul] using hY i.castSucc)
    rw [hYsmall i, derivation_mul_horizontal_pow D hDz, derivation_mul_horizontal_pow D hDz,
      hForceSmall i] at hAcc
    have he : D (D (g i)) = z ^ δ * C i - z ^ μ * V + z ^ (δ + s) * extY i.castSucc := by
      apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz.ne_zero)
      rw [hAcc]
      calc
        _ = z ^ δ * z ^ (2 * s) * C i - (z ^ δ * z ^ (3 * ℓ)) * V +
            (z ^ δ * z ^ (3 * s)) * extY i.castSucc := by ring
        _ = _ := by rw [hZμ, hZext]; ring
    rw [hd, hd, he, map_add, map_sub, hZero δ hδp.ne', hZero μ hμp.ne',
      hZero (δ + s) (by omega), sub_self, add_zero]
  exact ⟨hTime, hAffine _ _ (hX 0), hAffine _ _ (hX 1), hAffine _ _ (hY 2), hPot,
    ρ (a : A), ρ (b : A), hSmall 0, hSmall 1, hSq₀, hSq₁, hSq₂⟩

end SaariVerification
