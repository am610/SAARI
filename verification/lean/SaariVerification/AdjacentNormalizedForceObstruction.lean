import SaariVerification.AdjacentHigherSquareClasses
import SaariVerification.AdjacentWeightedReciprocals
import SaariVerification.Conic
import SaariVerification.DifferentialRationalParameter

/-!
The normalized higher-order force equation is impossible when two
exterior lengths have the single-factor square classes.
-/
namespace SaariVerification

open Polynomial

private theorem weighted_other_reciprocal {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (p m γ β v r : F)
    (hp : p ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) (hm : D m = 0) (hγ : D γ = 0)
    (hβ : β = γ * v) (hV : v ^ 2 = m * p)
    (hrClass : ∃ c, D c = 0 ∧ (r ^ 2 = c ∨ r ^ 2 = c * p)) :
    ∃ a b, D a = 0 ∧ D b = 0 ∧ β ^ 3 / r = a * p + b * p * v := by
  obtain ⟨c, hc, h | h⟩ := hrClass
  · obtain ⟨b, hb, hB⟩ := (adjacent_weighted_other_reciprocal_terms D p m c γ β v r
      hp hv hr hm hc hγ hβ hV).1 h
    exact ⟨0, b, D.map_zero, hb, by rw [zero_mul, zero_add, hB]⟩
  · obtain ⟨a, ha, hA⟩ := (adjacent_weighted_other_reciprocal_terms D p m c γ β v r
      hp hv hr hm hc hγ hβ hV).2 h
    exact ⟨a, 0, ha, D.map_zero, by rw [zero_mul, zero_mul, add_zero, hA]⟩

set_option maxHeartbeats 3900000 in
/-- The nonzero single-factor terms in the normalized potential cannot
    satisfy the higher-order force equation. The two remaining exterior
    lengths may each have constant or product-class square. -/
theorem adjacent_normalized_force_false {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (x : F) (hDx : D x = 1) :
    let K := derivationConstantSubfield D
    ∀ (M N C₀ U ε : K) (T : K[X]) (β s t r q : F),
    M ≠ 0 → N ≠ 0 → C₀ ≠ 0 → β ≠ 0 → r ≠ 0 → q ≠ 0 →
    β ^ 2 = (C₀ : F) * (x * (x - 1)) → s ^ 2 = (M : F) * x → t ^ 2 = (N : F) * (x - 1) →
    (∃ c : K, r ^ 2 = (c : F) ∨ r ^ 2 = (c : F) * (x * (x - 1))) →
    (∃ c : K, q ^ 2 = (c : F) ∨ q ^ 2 = (c : F) * (x * (x - 1))) →
    (let P := -2 * β ^ 3 * ((U : F) - (s⁻¹ + t⁻¹ + r⁻¹ + q⁻¹))
     let L := aeval x T
     D (D (D P)) * β ^ 5 = (ε : F) * (4 * D L * β ^ 2 - 3 * L * D (β ^ 2))) → False := by
  intro K M N C₀ U ε T β s t r q hM hN hC hβ₀ hr hq hβ hs ht hR hQ hForce
  let p := x * (x - 1)
  let v := s * t
  let m : F := (M : F) * (N : F)
  have hMF : (M : F) ≠ 0 := fun h => hM (Subtype.ext h)
  have hNF : (N : F) ≠ 0 := fun h => hN (Subtype.ext h)
  have hCF : (C₀ : F) ≠ 0 := fun h => hC (Subtype.ext h)
  have hx : x ≠ 0 := by intro h; rw [h, map_zero] at hDx; exact zero_ne_one hDx
  have hx' : x - 1 ≠ 0 := by
    intro h
    have e := sub_eq_zero.mp h
    rw [e, D.map_one_eq_zero] at hDx
    exact zero_ne_one hDx
  have hp : p ≠ 0 := mul_ne_zero hx hx'
  have hm : m ≠ 0 := mul_ne_zero hMF hNF
  have hDm : D m = 0 := (M * N).property
  have hV : v ^ 2 = m * p := by
    dsimp only [v, m, p]
    rw [mul_pow, hs, ht]
    ring
  have hv : v ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hV
    exact mul_ne_zero hm hp hV.symm
  obtain ⟨γ, hDγ, hγ, hβForm, hSingleS, hSingleT⟩ :=
    adjacent_weighted_single_reciprocal_terms D x M N C₀ β s t hx hx' hMF hNF hCF
      M.property N.property C₀.property hβ hs ht
  have hβV : β = γ * v := hβForm
  obtain ⟨ar, br, har, hbr, hVr⟩ := weighted_other_reciprocal D p m γ β v r hp hv hr hDm hDγ hβV hV
    (by obtain ⟨c, hc⟩ := hR; exact ⟨c, c.property, hc⟩)
  obtain ⟨aq, bq, haq, hbq, hVq⟩ := weighted_other_reciprocal D p m γ β v q hp hv hq hDm hDγ hβV hV
    (by obtain ⟨c, hc⟩ := hQ; exact ⟨c, c.property, hc⟩)
  obtain ⟨g, hEval, hClosed⟩ := exists_rational_parameter_derivation_closed D x hDx
  let f := g.toRingHom
  letI : CharZero (RatFunc K) := by
    constructor
    intro a b h
    exact CharZero.cast_injective (R := F) (by simpa only [map_natCast f] using congrArg f h)
  let j := algebraMap K[X] (RatFunc K)
  let Z := j X
  let c (a : K) := j (C a)
  let W := Z * (Z - 1)
  have hF (a : K) : f (c a) = (a : F) := by
    change g (j (C a)) = (a : F)
    rw [hEval, aeval_C]
    rfl
  have hZ : f Z = x := by change g (j X) = x; rw [hEval, aeval_X]
  have hW : f W = p := by dsimp only [W, p]; rw [map_mul f, map_sub f, map_one f, hZ]
  have hCW (a : K) : f (c a * W) = (a : F) * p := by rw [map_mul f, hF, hW]
  let γ₀ : K := ⟨γ, hDγ⟩
  let A : K := 2 * γ₀ ^ 3 * M * N
  let C₁ : K := 2 * (⟨ar, har⟩ + ⟨aq, haq⟩)
  let C₂ : K := 2 * (⟨br, hbr⟩ + ⟨bq, hbq⟩ - U * γ₀ ^ 3 * (M * N))
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _
    (fun h => hγ (congrArg Subtype.val h)))) hM) hN
  have hCube : β ^ 3 = γ ^ 3 * m * p * v := by
    rw [hβV, mul_pow, pow_succ v 2, hV]
    ring
  let P := -2 * β ^ 3 * ((U : F) - (s⁻¹ + t⁻¹ + r⁻¹ + q⁻¹))
  have hP : P = f (c C₁ * W) + f (c C₂ * W) * v +
      f (c A) * ((x - 1) * x * s) + f (c A) * (x * (x - 1) * t) := by
    simp only [hCW, hF]
    calc
      P = -2 * (β ^ 3 * (U : F) - (β ^ 3 / s + β ^ 3 / t + β ^ 3 / r + β ^ 3 / q)) := by
        dsimp only [P]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [hSingleT, hSingleS, hVr, hVq, hCube]
        change _ = (2 * (ar + aq)) * p + (2 * (br + bq - (U : F) * γ ^ 3 * m)) * p * v +
          (2 * γ ^ 3 * (M : F) * (N : F)) * ((x - 1) * x * s) +
          (2 * γ ^ 3 * (M : F) * (N : F)) * (x * (x - 1) * t)
        ring
  let B := c C₀ * W
  have hB : f B = β ^ 2 := by dsimp only [B]; rw [hCW, hβ]
  have hT : f (j T) = aeval x T := hEval T
  obtain ⟨B', hB'⟩ := hClosed B
  obtain ⟨T', hT'⟩ := hClosed (j T)
  have hBder : f B' = D (β ^ 2) := by
    change f B' = D (f B) at hB'
    rwa [hB] at hB'
  have hTder : f T' = D (aeval x T) := by
    change f T' = D (f (j T)) at hT'
    rwa [hT] at hT'
  let R := c ε * (4 * T' * B - 3 * j T * B')
  have hRhs : f R = (ε : F) * (4 * D (aeval x T) * β ^ 2 - 3 * aeval x T * D (β ^ 2)) := by
    simp only [R, map_mul f, map_sub f, map_ofNat f, hF, hTder, hB, hT, hBder]
  let denom := c γ₀ ^ 5 * ((c M * c N) * W) ^ 3
  have hDenom : f denom = γ ^ 5 * (m * p) ^ 3 := by
    simp only [denom, map_mul f, map_pow f, hF, hW]
    rfl
  have hDenom₀ : f denom ≠ 0 := by
    rw [hDenom]
    exact mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ (mul_ne_zero hm hp))
  have hFifth : β ^ 5 * v = f denom := by
    rw [hDenom, hβV, mul_pow, mul_assoc, show v ^ 5 * v = (v ^ 2) ^ 3 by ring, hV]
  have hFinal : D (D (D P)) = f (R / denom) * v := by
    apply mul_right_cancel₀ (pow_ne_zero 5 hβ₀)
    calc
      D (D (D P)) * β ^ 5 = f R := hForce.trans hRhs.symm
      _ = (f (R / denom) * v) * β ^ 5 := by
        rw [mul_assoc, mul_comm v, hFifth, map_div₀ f, div_mul_cancel₀ _ hDenom₀]
  have hMapM : j (C M * X) = c M * Z := map_mul j _ _
  have hMapN : j (C N * (X - C 1)) = c N * (Z - 1) := by
    simp only [map_mul j, map_sub j, c, Z, C_1, map_one j]
  obtain ⟨hNS, hNT, hNV⟩ := scaled_adjacent_rational_nonsquares M N hM hN
  have hCoeff (a : K) : D (f (c a)) = 0 := by rw [hF]; exact a.property
  have hCnonzero (a : K) (ha : a ≠ 0) : c a ≠ 0 := by
    intro he
    apply ha
    have h := hF a
    rw [he, map_zero f] at h
    exact Subtype.ext h.symm
  exact adjacent_higher_scaled_square_root_terms_incompatible D f Z (c M) (c N) hClosed
    (hZ.symm ▸ hDx) (hCnonzero M hM) (hCnonzero N hN) (hCoeff M) (hCoeff N)
    (hMapM ▸ hNS) (hMapN ▸ hNT) (hMapM ▸ hMapN ▸ hNV) s t
    (by rw [map_mul f, hF, hZ]; exact hs)
    (by rw [map_mul f, map_sub f, hF, hZ, map_one f]; exact ht)
    (c A) (c A) (c C₁ * W) (c C₂ * W) 0 (R / denom) (hCnonzero A hA) (hCoeff A)
    (hCoeff A) (by rw [map_zero f, zero_add, hZ, ← hP]; exact hFinal)

end SaariVerification
