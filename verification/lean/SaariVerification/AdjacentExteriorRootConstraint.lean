import SaariVerification.SharedRadicandPole
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
At a finite parameter place where the two large components are units,
the exterior reciprocal sum cannot be regular at a root of an exterior
affine factor.
-/
namespace SaariVerification

open scoped BigOperators

/-- Two nonzero affine expressions in one local parameter that vanish
    at the same place are associated in the local ring. -/
theorem associated_of_affine_common_residue_zero {k A : Type*} [Field k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (t x y : A) (a b c d : k)
    (hx : x = algebraMap k A a * t + algebraMap k A b)
    (hy : y = algebraMap k A c * t + algebraMap k A d)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    (hxρ : IsLocalRing.residue A x = 0) (hyρ : IsLocalRing.residue A y = 0) :
    Associated x y := by
  let f := algebraMap k A
  let ρ := IsLocalRing.residue A
  have hSlope (u : A) (s v : k) (hu : u = f s * t + f v)
      (hu₀ : u ≠ 0) (hρ : ρ u = 0) : s ≠ 0 := by
    intro hs
    have he : u = f v := by simpa only [hs, map_zero, zero_mul, zero_add] using hu
    have hv : v ≠ 0 := by
      intro h
      exact hu₀ (by simpa only [h, map_zero] using he)
    have hUnit : IsUnit (f v) := (isUnit_iff_ne_zero.mpr hv).map f
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hUnit
      (by simpa only [he] using hρ)
  have ha : a ≠ 0 := hSlope x a b hx hx₀ hxρ
  have hc : c ≠ 0 := hSlope y c d hy hy₀ hyρ
  have hx' : x = f a * t + f b := hx
  have hy' : y = f c * t + f d := hy
  have hCross : f c * x - f a * y = f (c * b - a * d) := by
    rw [hx', hy', map_sub f, map_mul f, map_mul f]
    ring
  have hConst : c * b - a * d = 0 := by
    apply (map_eq_zero_iff (ρ.comp f) (ρ.comp f).injective).mp
    change ρ (f (c * b - a * d)) = 0
    have hx'' : ρ x = 0 := hxρ
    have hy'' : ρ y = 0 := hyρ
    rw [← hCross, map_sub ρ, map_mul ρ, map_mul ρ, hx'', hy'', mul_zero, mul_zero, sub_zero]
  have hCross' : f c * x = f a * y :=
    sub_eq_zero.mp (hCross.trans (by rw [hConst, map_zero]))
  have hu : IsUnit (f (c / a)) := (isUnit_iff_ne_zero.mpr (div_ne_zero hc ha)).map f
  refine ⟨hu.unit, ?_⟩
  apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr ha)
  change f a * (x * (hu.unit : A)) = f a * y
  rw [hu.unit_spec]
  calc
    _ = x * (f a * f (c / a)) := by ring
    _ = x * f c := by rw [← map_mul f, mul_comm a, div_mul_cancel₀ _ ha]
    _ = _ := (mul_comm _ _).trans hCross'

private theorem sum_reciprocals_not_regular_of_strict_square_dominance {A F E : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    [Field F] [Fintype E] [DecidableEq E]
    (f : A →+* F) (hf : Function.Injective f) (r : E → A)
    (hr : ∀ e, r e ≠ 0) (e₀ : E) (hMax : r e₀ ∈ IsLocalRing.maximalIdeal A)
    (hDiv : ∀ e, e ≠ e₀ → r e ^ 2 ∣ r e₀ ^ 2 ∧ ¬ r e₀ ^ 2 ∣ r e ^ 2) :
    (∑ e, (f (r e))⁻¹) ∉ f.range := by
  classical
  intro hRegular
  obtain ⟨c, hc⟩ := hRegular
  have hRat (e : E) (he : e ≠ e₀) :
      ∃ a, r e₀ = r e * a ∧ a ∈ IsLocalRing.maximalIdeal A := by
    obtain ⟨h, hn⟩ := hDiv e he
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h
    refine ⟨a, ha, ?_⟩
    intro hUnit
    apply hn
    apply pow_dvd_pow_of_dvd _ 2
    let u := hUnit.unit
    have hu : (u : A) = a := hUnit.unit_spec
    refine ⟨↑u⁻¹, ?_⟩
    rw [ha, ← hu, mul_assoc, Units.mul_inv, mul_one]
  let q (e : E) : A := if he : e = e₀ then 1 else (hRat e he).choose
  have hq₀ : q e₀ = 1 := dif_pos rfl
  have hqMax (e : E) (he : e ≠ e₀) : q e ∈ IsLocalRing.maximalIdeal A := by
    dsimp only [q]
    rw [dif_neg he]
    exact (hRat e he).choose_spec.2
  have hq (e : E) : r e₀ = r e * q e := by
    by_cases h : e = e₀
    · simp [h, hq₀]
    · dsimp only [q]
      rw [dif_neg h]
      exact (hRat e h).choose_spec.1
  have hMap (e : E) : f (q e) = f (r e₀) * (f (r e))⁻¹ := by
    rw [hq e, map_mul, mul_comm (f (r e)) (f (q e)), mul_assoc,
      mul_inv_cancel₀ ((map_ne_zero_iff f hf).mpr (hr e)), mul_one]
  have hc' : f c = ∑ e, (f (r e))⁻¹ := hc
  have hSum : c * r e₀ = ∑ e, q e := by
    apply hf
    simp only [map_mul, map_sum, hMap, hc', ← Finset.mul_sum, mul_comm]
  let ρ := IsLocalRing.residue A
  have hLeft : ρ (c * r e₀) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.maximalIdeal A).mul_mem_left c hMax)
  have hRight : ρ (∑ e, q e) = 1 := by
    rw [map_sum, Finset.sum_eq_single_of_mem e₀ (Finset.mem_univ _), hq₀, map_one]
    intro e _ he
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hqMax e he)
  rw [hSum, hRight] at hLeft
  exact one_ne_zero hLeft

private theorem adjacent_two_reciprocals_regular {A F : Type*} [CommRing A] [Field F]
    (f : A →+* F) (r : Fin 4 → A) (a b c d : Fin 4)
    (hSum : (∑ e, (f (r e))⁻¹) =
      ((f (r a))⁻¹ + (f (r b))⁻¹) + ((f (r c))⁻¹ + (f (r d))⁻¹))
    (hc : IsUnit (r c)) (hd : IsUnit (r d))
    (hRegular : (∑ e, (f (r e))⁻¹) ∈ f.range) :
    (f (r a))⁻¹ + (f (r b))⁻¹ ∈ f.range := by
  have hInv (e : Fin 4) (hu : IsUnit (r e)) : (f (r e))⁻¹ ∈ f.range :=
    ⟨↑(hu.unit⁻¹), by rw [map_units_inv f hu.unit, hu.unit_spec]⟩
  have hh := f.range.sub_mem hRegular (f.range.add_mem (hInv c hc) (hInv d hd))
  rwa [hSum, add_sub_cancel_right] at hh

private theorem adjacent_x_residue_ne_zero {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (h l x y : A) (r : Fin 4 → A) (hr : ∀ e, r e ≠ 0)
    (hSq₀ : r 0 ^ 2 = -(h * l)) (hSq₁ : r 1 ^ 2 = x * y)
    (hSq₂ : r 2 ^ 2 = (x - h) * y) (hSq₃ : r 3 ^ 2 = x * (y - l))
    (hh : IsUnit h) (hl : IsUnit l)
    (hAssoc : IsLocalRing.residue A x = 0 → IsLocalRing.residue A y = 0 → Associated x y)
    (hRegular : (∑ e, (f (r e))⁻¹) ∈ f.range) : IsLocalRing.residue A x ≠ 0 := by
  let ρ := IsLocalRing.residue A
  intro hx
  have hxρ : ρ x = 0 := hx
  have hhρ : ρ h ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hh
  have hlρ : ρ l ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hl
  have hUnit₀ : IsUnit (r 0) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro hZero
    have hZero' : ρ (r 0) = 0 := hZero
    have he := congrArg ρ hSq₀
    simp only [map_pow, map_neg, map_mul, hZero', zero_pow (by decide : 2 ≠ 0)] at he
    exact (neg_ne_zero.mpr (mul_ne_zero hhρ hlρ)) he.symm
  have hUnitXH : IsUnit (x - h) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (x - h) ≠ 0
    simpa only [map_sub, hxρ, zero_sub] using neg_ne_zero.mpr hhρ
  by_cases hyρ : ρ y = 0
  · have hUnitYL : IsUnit (y - l) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      change ρ (y - l) ≠ 0
      simpa only [map_sub, hyρ, zero_sub] using neg_ne_zero.mpr hlρ
    have hXY : Associated x y := hAssoc hxρ hyρ
    have hMain : Associated (r 1 ^ 2) (x ^ 2) := by
      rw [hSq₁, pow_two]
      exact (Associated.refl x).mul_mul hXY.symm
    have hSecond : Associated (r 2 ^ 2) x := by
      rw [hSq₂, mul_comm]
      exact (associated_mul_unit_left y _ hUnitXH).trans hXY.symm
    have hThird : Associated (r 3 ^ 2) x := by
      rw [hSq₃]
      exact associated_mul_unit_left x _ hUnitYL
    have hxNotUnit : ¬ IsUnit x :=
      fun h => ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h) hxρ
    have hx₀ : x ≠ 0 := by
      intro hZero
      rw [hZero, zero_mul] at hSq₁
      exact (pow_ne_zero _ (hr 1)) hSq₁
    have hStrict : ¬ x ^ 2 ∣ x := by
      intro he
      have he' : x ^ 2 ∣ x ^ 1 := by simpa only [pow_one] using he
      have hb : 2 ≤ 1 := (pow_dvd_pow_iff hx₀ hxNotUnit).mp he'
      omega
    have hMax : r 1 ∈ IsLocalRing.maximalIdeal A := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      have he := congrArg ρ hSq₁
      simp only [map_pow, map_mul, hxρ, zero_mul] at he
      exact (pow_eq_zero_iff (n := 2) (by decide)).mp he
    have hRank (e : Fin 4) (he : e ≠ 1) :
        r e ^ 2 ∣ r 1 ^ 2 ∧ ¬ r 1 ^ 2 ∣ r e ^ 2 := by
      have hAux {s : A} (hs : Associated s x) :
          s ∣ r 1 ^ 2 ∧ ¬ r 1 ^ 2 ∣ s := by
        rw [hs.dvd_iff_dvd_left, hMain.dvd_iff_dvd_right,
          hMain.dvd_iff_dvd_left, hs.dvd_iff_dvd_right]
        exact ⟨by simpa only [pow_two] using dvd_mul_right x x, hStrict⟩
      fin_cases e
      · have hu := hUnit₀.pow 2
        refine ⟨hu.dvd, fun h => hxNotUnit ?_⟩
        exact isUnit_of_dvd_unit (dvd_trans (by simpa only [pow_two] using dvd_mul_right x x)
          (hMain.dvd'.trans h)) hu
      · exact (he rfl).elim
      · exact hAux hSecond
      · exact hAux hThird
    exact sum_reciprocals_not_regular_of_strict_square_dominance f hf r hr 1 hMax hRank hRegular
  · have hUnit₂ : IsUnit (r 2) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      intro hZero
      have hZero' : ρ (r 2) = 0 := hZero
      have he := congrArg ρ hSq₂
      simp only [map_pow, map_mul, hZero', zero_pow (by decide : 2 ≠ 0)] at he
      exact (mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hUnitXH) hyρ) he.symm
    have hPair := adjacent_two_reciprocals_regular f r 1 3 0 2
      (by simp only [Fin.sum_univ_four]; ring) hUnit₀ hUnit₂ hRegular
    have hMax := (IsLocalRing.residue_eq_zero_iff x).mp hxρ
    have he := shared_radicand_residue_eq_of_regular_reciprocals f hf hz
      (r 1) (r 3) x y (y - l) (hr 1) (hr 3) hMax hSq₁ hSq₃ hPair
    rw [map_sub] at he
    exact hlρ (by linear_combination he)

private theorem adjacent_x_sub_h_residue_ne_zero {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (h l x y I : A) (r : Fin 4 → A) (hr : ∀ e, r e ≠ 0)
    (hSq₀ : r 0 ^ 2 = -(h * l)) (hSq₁ : r 1 ^ 2 = x * y)
    (hSq₂ : r 2 ^ 2 = (x - h) * y) (hSq₃ : r 3 ^ 2 = x * (y - l))
    (hh : IsUnit h) (hl : IsUnit l) (hInertia : 3 * x * y - h * y - l * x - h * l = 4 * I)
    (hI : IsLocalRing.residue A (4 * I) ≠ 0)
    (hRegular : (∑ e, (f (r e))⁻¹) ∈ f.range) : IsLocalRing.residue A (x - h) ≠ 0 := by
  let ρ := IsLocalRing.residue A
  intro hZero
  have hXH : ρ (x - h) = 0 := hZero
  have hX : ρ x = ρ h := sub_eq_zero.mp (by simpa only [map_sub] using hXH)
  have hNZh : ρ h ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hh
  have hNZl : ρ l ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hl
  have hNZx : ρ x ≠ 0 := hX.symm ▸ hNZh
  have hYL : ρ (y - l) ≠ 0 := by
    intro hz'
    have he := congrArg ρ hInertia
    have hY : ρ y = ρ l := sub_eq_zero.mp (by simpa only [map_sub] using hz')
    simp only [map_mul, map_sub, map_ofNat, hX, hY] at he
    apply hI
    rw [map_mul, map_ofNat]
    linear_combination -he
  have hR₀ : ρ (r 0) ^ 2 = -(ρ h * ρ l) := by
    simpa only [map_pow, map_neg, map_mul] using congrArg ρ hSq₀
  have hR₁ : ρ (r 1) ^ 2 = ρ x * ρ y := by
    simpa only [map_pow, map_mul] using congrArg ρ hSq₁
  have hR₂ : ρ (r 2) ^ 2 = 0 := by
    simpa only [map_pow, map_mul, hXH, zero_mul] using congrArg ρ hSq₂
  have hR₃ : ρ (r 3) ^ 2 = ρ x * ρ (y - l) := by
    simpa only [map_pow, map_mul] using congrArg ρ hSq₃
  have hUnit (e : Fin 4) (he : ρ (r e) ^ 2 ≠ 0) : IsUnit (r e) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro hz'
    apply he
    rw [hz', zero_pow (by decide : 2 ≠ 0)]
  have hUnit₀ := hUnit 0 (hR₀.symm ▸ neg_ne_zero.mpr (mul_ne_zero hNZh hNZl))
  have hUnit₃ := hUnit 3 (hR₃.symm ▸ mul_ne_zero hNZx hYL)
  by_cases hy : ρ y = 0
  · have hPair := adjacent_two_reciprocals_regular f r 1 2 0 3
      (by simp only [Fin.sum_univ_four]; ring) hUnit₀ hUnit₃ hRegular
    have he := shared_radicand_residue_eq_of_regular_reciprocals f hf hz
      (r 1) (r 2) y x (x - h) (hr 1) (hr 2) ((IsLocalRing.residue_eq_zero_iff _).mp hy)
      (hSq₁.trans (mul_comm _ _)) (hSq₂.trans (mul_comm _ _)) hPair
    rw [hXH] at he
    exact hNZx he
  · have hUnit₁ := hUnit 1 (hR₁.symm ▸ mul_ne_zero hNZx hy)
    have hOthers (e : Fin 4) (he : e ≠ 2) : IsUnit (r e) := by
      fin_cases e
      · exact hUnit₀
      · exact hUnit₁
      · exact (he rfl).elim
      · exact hUnit₃
    have hUnit₂ := isUnit_of_regular_reciprocal_sum_of_others_units f hf r 2 (hr 2) hOthers hRegular
    exact pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hUnit₂) hR₂

/-- With nonzero limiting inertia and both large components units, a
    finite place at a root of any exterior affine factor has a signed
    reciprocal pole. If both exterior coordinates vanish, it suffices
    that their orders agree, as they do for nonzero affine functions
    at a common finite root. -/
theorem adjacent_exterior_residue_nonzero_of_regular_reciprocals {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (h l x y I : A) (r : Fin 4 → A) (hr : ∀ e, r e ≠ 0)
    (hSq₀ : r 0 ^ 2 = -(h * l)) (hSq₁ : r 1 ^ 2 = x * y)
    (hSq₂ : r 2 ^ 2 = (x - h) * y) (hSq₃ : r 3 ^ 2 = x * (y - l))
    (hh : IsUnit h) (hl : IsUnit l) (hInertia : 3 * x * y - h * y - l * x - h * l = 4 * I)
    (hI : IsLocalRing.residue A (4 * I) ≠ 0)
    (hAssoc : IsLocalRing.residue A x = 0 → IsLocalRing.residue A y = 0 → Associated x y)
    (hRegular : (∑ e, (f (r e))⁻¹) ∈ f.range) :
    let ρ := IsLocalRing.residue A
    ρ x ≠ 0 ∧ ρ y ≠ 0 ∧ ρ (x - h) ≠ 0 ∧ ρ (y - l) ≠ 0 := by
  let s : Fin 4 → A := ![r 0, r 1, r 3, r 2]
  have hs : ∀ e, s e ≠ 0 := by
    intro e
    fin_cases e <;> simp [s, hr]
  have hs₀ : s 0 ^ 2 = -(l * h) := hSq₀.trans (by ring)
  have hs₁ : s 1 ^ 2 = y * x := hSq₁.trans (mul_comm _ _)
  have hs₂ : s 2 ^ 2 = (y - l) * x := hSq₃.trans (mul_comm _ _)
  have hs₃ : s 3 ^ 2 = y * (x - h) := hSq₂.trans (mul_comm _ _)
  have hSRegular : (∑ e, (f (s e))⁻¹) ∈ f.range := by
    convert hRegular using 1
    simp [s, Fin.sum_univ_four]
    ring
  have hSym : 3 * y * x - l * x - h * y - l * h = 4 * I := by linear_combination hInertia
  exact ⟨adjacent_x_residue_ne_zero f hf hz h l x y r hr hSq₀ hSq₁ hSq₂ hSq₃
      hh hl hAssoc hRegular,
    adjacent_x_residue_ne_zero f hf hz l h y x s hs hs₀ hs₁ hs₂ hs₃
      hl hh (fun hy hx => (hAssoc hx hy).symm) hSRegular,
    adjacent_x_sub_h_residue_ne_zero f hf hz h l x y I r hr hSq₀ hSq₁ hSq₂ hSq₃
      hh hl hInertia hI hRegular,
    adjacent_x_sub_h_residue_ne_zero f hf hz l h y x I s hs hs₀ hs₁ hs₂ hs₃
      hl hh hSym hI hSRegular⟩

end SaariVerification
