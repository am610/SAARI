import SaariVerification.InfinityAdjacentTransverseBalance
import SaariVerification.DVRUniformizerOrder
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

open scoped PowerSeries LaurentSeries

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 8500000 in
/-- The transverse angular force contradiction in a discrete valuation
field. The Taylor embedding transports all support bounds and leading
coefficients, including signed orders below zero. -/
theorem infinite_transverse_circular_force_false
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ)
    (ω x y v : F) (p s : ℤ) (hp : p < 0) (hs : 0 < s) :
    let f := algebraMap A F
    let P (a : F) := D a + ω * a
    let M (a : F) := D a + (-ω) * a
    (∀ a, f z ^ m * D (f a) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    HasUniformizerOrder f z x p → HasUniformizerOrder f z y p → HasUniformizerOrder f z v p →
    HasUniformizerOrder f z (P (P x)) (p - s) →
    f z ^ (-p) * P (P y) ∈ f.range → f z ^ (-p) * M (M v) ∈ f.range → False := by
  intro f P M hReg hTrans hx hy hv hStrong hWeakPlus hWeakMinus
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let t : K⸨X⸩ := HahnSeries.single 1 1
  obtain ⟨R, g, hRz, hResidue, hMap, hD⟩ := exists_transverse_taylor_laurent_chart D hz m hReg u hTrans
  have hgz : g (f z) = t := by rw [hMap, hRz, PowerSeries.coe_X]
  let j := -(m + 1)
  let c : K⸨X⸩ := t ^ j * (R (u : A) : K⸨X⸩)
  let E := scaledLaurentEuler c (0 : Derivation k K K)
  let P' (a : K⸨X⸩) := E a + g ω * a
  let M' (a : K⸨X⸩) := E a + (-g ω) * a
  have hP (a : F) : g (P a) = P' (g a) := by
    change g (D a + ω * a) = E (g a) + g ω * g a
    rw [map_add, map_mul, hD]
    rfl
  have hM (a : F) : g (M a) = M' (g a) := by
    change g (D a + (-ω) * a) = E (g a) + (-g ω) * g a
    rw [map_add, map_mul, map_neg, hD]
    rfl
  have hExpansion (q : ℤ) (a : A) :
      (∀ i < q, (g (f z ^ q * f a)).coeff i = 0) ∧ (g (f z ^ q * f a)).coeff q = IsLocalRing.residue A a := by
    rw [map_mul, map_zpow₀, hgz, hMap]
    exact ⟨(laurent_zpow_mul_powerSeries_coeff q (R a)).1,
      (laurent_zpow_mul_powerSeries_coeff q (R a)).2.trans (hResidue a)⟩
  have hOrder (a : F) (q : ℤ) (h : HasUniformizerOrder f z a q) :
      (∀ i < q, (g a).coeff i = 0) ∧ (g a).coeff q ≠ 0 := by
    obtain ⟨v, rfl⟩ := h
    obtain ⟨hB, hL⟩ := hExpansion q (v : A)
    exact ⟨hB, hL ▸ (v.map (IsLocalRing.residue A).toMonoidHom).ne_zero⟩
  have hBound (a : F) (q : ℤ) (h : f z ^ (-q) * a ∈ f.range) :
      ∀ i < q, (g a).coeff i = 0 := by
    obtain ⟨r, hr⟩ := h
    have hz₀ : f z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
    have he : a = f z ^ q * f r := by
      rw [hr, ← mul_assoc, ← zpow_add₀ hz₀, add_neg_cancel, zpow_zero, one_mul]
    rw [he]
    exact (hExpansion q r).1
  obtain ⟨hc, hc'⟩ := laurent_zpow_mul_powerSeries_coeff j (R (u : A))
  have hc₀ : c.coeff j ≠ 0 := by
    change (t ^ j * (R (u : A) : K⸨X⸩)).coeff j ≠ 0
    rw [hc', hResidue]
    exact (u.map (IsLocalRing.residue A).toMonoidHom).ne_zero
  obtain ⟨hxb, hx₀⟩ := hOrder x p hx
  obtain ⟨hyb, hy₀⟩ := hOrder y p hy
  obtain ⟨hvb, hv₀⟩ := hOrder v p hv
  obtain ⟨hF, hF₀⟩ := hOrder (P (P x)) (p - s) hStrong
  have hY := hBound (P (P y)) p hWeakPlus
  have hV := hBound (M (M v)) p hWeakMinus
  simp only [hP, hM] at hF hF₀ hY hV
  exact infinity_transverse_strong_weak_false (k := k) c (g ω) (g x) (g y) (g v) j p s hp hs
    hc hc₀ hxb hx₀ hyb hy₀ hvb hv₀ hF hF₀ hY hV

end SaariVerification
