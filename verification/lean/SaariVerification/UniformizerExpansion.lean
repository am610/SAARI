import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

namespace SaariVerification

open scoped PowerSeries

noncomputable section

/-- A section of the residue field gives the ordinary formal expansion of
a discrete valuation ring in a chosen uniformizer. -/
theorem exists_uniformizer_expansion {k A : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    (s : IsLocalRing.ResidueField A →ₐ[k] A)
    (hs : ∀ c, IsLocalRing.residue A (s c) = c)
    {z : A} (hz : Irreducible z) :
    ∃ f : A →ₐ[k] (IsLocalRing.ResidueField A)⟦X⟧, Function.Injective f ∧
      f z = PowerSeries.X ∧
      (∀ a, PowerSeries.constantCoeff _ (f a) = IsLocalRing.residue A a) ∧
      ∀ c, f (s c) = PowerSeries.C _ c := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  have hSection (c : K) : ρ (s c) = c := hs c
  have hZ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton z))
  have hDiv (a : A) : z ∣ a - s (ρ a) := by
    have hI : a - s (ρ a) ∈ IsLocalRing.maximalIdeal A := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      change ρ (a - s (ρ a)) = 0
      simp only [map_sub, hSection, sub_self]
    rwa [hz.maximalIdeal_eq, Ideal.mem_span_singleton] at hI
  let T (a : A) := Classical.choose (hDiv a)
  have hT (a : A) : z * T a = a - s (ρ a) := (Classical.choose_spec (hDiv a)).symm
  have hTZero : T 0 = 0 := by
    apply mul_left_cancel₀ hz.ne_zero
    rw [hT, map_zero, map_zero, sub_zero, mul_zero]
  have hTConst (c : K) : T (s c) = 0 := by
    apply mul_left_cancel₀ hz.ne_zero
    rw [hT, hs, sub_self, mul_zero]
  have hTAdd (a b : A) : T (a + b) = T a + T b := by
    apply mul_left_cancel₀ hz.ne_zero
    rw [hT, mul_add, hT, hT, map_add, map_add]
    ring
  have hTScale (c : K) (a : A) : T (s c * a) = s c * T a := by
    apply mul_left_cancel₀ hz.ne_zero
    rw [hT, map_mul, hs, map_mul, mul_left_comm z, hT, mul_sub]
  have hTMul (a b : A) : T (a * b) = s (ρ a) * T b + T a * b := by
    apply mul_left_cancel₀ hz.ne_zero
    rw [hT, mul_add, mul_left_comm z, hT, ← mul_assoc, hT, map_mul, map_mul]
    ring
  let φ (a : A) : K⟦X⟧ := PowerSeries.mk fun n => ρ ((T^[n]) a)
  have hCoeff (a : A) (n : ℕ) : PowerSeries.coeff K n (φ a) = ρ ((T^[n]) a) :=
    PowerSeries.coeff_mk n _
  have hZero : φ 0 = 0 := by
    apply PowerSeries.ext
    intro n
    rw [hCoeff, Function.iterate_fixed hTZero, map_zero, map_zero]
  have hConst (c : K) : φ (s c) = PowerSeries.C K c := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp only [hCoeff, Function.iterate_zero_apply, hSection, PowerSeries.coeff_C, if_true]
    | succ n =>
      simp only [hCoeff, Function.iterate_succ_apply, hTConst, Function.iterate_fixed hTZero,
        map_zero, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero _)]
  have hAdd (a b : A) : φ (a + b) = φ a + φ b := by
    apply PowerSeries.ext
    intro n
    induction n generalizing a b with
    | zero => simp only [map_add, hCoeff, Function.iterate_zero_apply]
    | succ n ih =>
      simp only [hCoeff, Function.iterate_succ_apply, hTAdd]
      simpa only [map_add, hCoeff] using ih (T a) (T b)
  have hScale (c : K) (a : A) : φ (s c * a) = PowerSeries.C K c * φ a := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_C_mul]
    induction n generalizing a with
    | zero => simp only [hCoeff, Function.iterate_zero_apply, map_mul, hSection]
    | succ n ih =>
      simp only [hCoeff, Function.iterate_succ_apply, hTScale]
      simpa only [hCoeff] using ih (T a)
  have hExpand (a : A) : φ a = PowerSeries.C K (ρ a) + PowerSeries.X * φ (T a) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      simp only [hCoeff, Function.iterate_zero_apply, map_add, PowerSeries.coeff_C, if_true,
        PowerSeries.coeff_zero_X_mul, add_zero]
    | succ n =>
      simp only [hCoeff, Function.iterate_succ_apply, map_add, PowerSeries.coeff_C,
        if_neg (Nat.succ_ne_zero _), PowerSeries.coeff_succ_X_mul, zero_add]
  have hMul (a b : A) : φ (a * b) = φ a * φ b := by
    apply PowerSeries.ext
    intro n
    induction n generalizing a b with
    | zero =>
      have hConstant (a : A) : PowerSeries.constantCoeff K (φ a) = ρ a := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCoeff, Function.iterate_zero_apply]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hConstant]
    | succ n ih =>
      have hL : φ (a * b) = PowerSeries.C K (ρ a * ρ b) +
          PowerSeries.X * (PowerSeries.C K (ρ a) * φ (T b) + φ (T a * b)) := by
        rw [hExpand (a * b), map_mul ρ, hTMul, hAdd, hScale]
      have hR : φ a * φ b = PowerSeries.C K (ρ a * ρ b) +
          PowerSeries.X * (PowerSeries.C K (ρ a) * φ (T b) + φ (T a) * φ b) := by
        rw [hExpand a, add_mul, hExpand b, mul_add, map_mul]
        ring
      rw [hL, hR, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        map_add, map_add, ih]
  have hOne : φ 1 = 1 := by rw [← map_one s, hConst, map_one]
  let f : A →ₐ[k] K⟦X⟧ :=
    { toFun := φ
      map_zero' := hZero
      map_one' := hOne
      map_add' := hAdd
      map_mul' := hMul
      commutes' := fun c => by
        rw [← s.commutes, hConst]
        exact PowerSeries.algebraMap_apply.symm }
  have hX : f z = PowerSeries.X := by
    have hTail : T z = 1 := by
      apply mul_left_cancel₀ hz.ne_zero
      rw [hT, hZ, map_zero, sub_zero, mul_one]
    change φ z = _
    rw [hExpand z, hZ, map_zero, zero_add, hTail, hOne, mul_one]
  have hResidue (a : A) : PowerSeries.constantCoeff K (f a) = ρ a := by
    change PowerSeries.constantCoeff K (φ a) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCoeff, Function.iterate_zero_apply]
  have hNonzero (a : A) (ha : a ≠ 0) : f a ≠ 0 := by
    obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hz
    rw [h, map_mul, map_pow, hX]
    exact mul_ne_zero ((u.map f.toMonoidHom).ne_zero) (pow_ne_zero _ PowerSeries.X_ne_zero)
  refine ⟨f, ?_, hX, hResidue, hConst⟩
  intro a b h
  by_contra hne
  apply hNonzero (a - b) (sub_ne_zero.mpr hne)
  rw [map_sub, h, sub_self]

end
end SaariVerification
