import SaariVerification.DerivationModuloPowers
import SaariVerification.PowerSeriesCoefficientDerivation
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
Truncate formal series into a nilpotent local coordinate, with an
explicit coefficient section and a variable physical time factor.
-/
namespace SaariVerification

open scoped PowerSeries
open PowerSeries

set_option maxHeartbeats 2300000 in
/-- A nilpotent parameter of exact order `N` gives all finite jet
coordinates. A horizontal derivation differentiates just the coefficients
in these coordinates, with the local rate multiplying the result. -/
theorem horizontal_power_series_evaluation {k K Q : Type*}
    [CommRing k] [Field K] [Algebra k K] [CommRing Q] [Algebra k Q]
    (π : Q →ₐ[k] K) (s : K →ₐ[k] Q) (hs : ∀ a, π (s a) = a)
    (Z : Q) (N : ℕ) (hPowers : ∀ j : ℕ, Z ^ j = 0 ↔ N ≤ j)
    (hKer : RingHom.ker π.toRingHom = Ideal.span {Z})
    (D : Derivation k Q Q) (hDZ : D Z = 0) (δ : Derivation k K K) (v : Q)
    (hDs : ∀ a, D (s a) = v * s (δ a)) :
    ∃ φ : K⟦X⟧ →ₐ[k] Q, Function.Surjective φ ∧ φ X = Z ∧
      (∀ a, φ (C K a) = s a) ∧
      (∀ f, π (φ f) = constantCoeff K f) ∧
      (∀ f, φ f = 0 ↔ (X : K⟦X⟧) ^ N ∣ f) ∧
      ∀ f, D (φ f) = v * φ (powerSeriesCoefficientDerivation δ f) := by
  letI : Algebra K Q := s.toRingHom.toAlgebra
  letI : IsScalarTower k K Q := IsScalarTower.of_algebraMap_eq (fun a => (s.commutes a).symm)
  let e := Polynomial.aeval (R := K) Z
  have hZN : Z ^ N = 0 := (hPowers N).mpr le_rfl
  have hEval (p : Polynomial K) : e (trunc N (p : K⟦X⟧)) = e p := by
    have hd : Polynomial.X ^ N ∣ p - trunc N (p : K⟦X⟧) :=
      Polynomial.X_pow_dvd_iff.mpr (fun j hj => by
        rw [Polynomial.coeff_sub, coeff_trunc, if_pos hj, Polynomial.coeff_coe, sub_self])
    obtain ⟨t, ht⟩ := hd
    have h := congrArg e ht
    simp only [map_sub, map_mul, map_pow, e, Polynomial.aeval_X, hZN, zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  let Φ : K⟦X⟧ →ₐ[K] Q :=
    { toFun := fun f => e (trunc N f)
      map_zero' := by rw [trunc_zero, map_zero]
      map_one' := by
        rw [← Polynomial.coe_one, hEval, map_one]
      map_add' := fun f g => by rw [trunc_add, map_add]
      map_mul' := fun f g => by
        rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, hEval, map_mul]
      commutes' := fun a => by
        change e (trunc N (C K a)) = _
        rw [← Polynomial.coe_C, hEval, Polynomial.aeval_C] }
  have hX : Φ X = Z := by
    change e (trunc N X) = Z
    rw [← Polynomial.coe_X, hEval, Polynomial.aeval_X]
  have hC (a : K) : Φ (C K a) = s a := Φ.commutes a
  have hπZ : π Z = 0 := RingHom.mem_ker.mp (hKer.symm ▸ Ideal.subset_span (Set.mem_singleton Z))
  have hπ (f : K⟦X⟧) : π (Φ f) = constantCoeff K f := by
    have hd : (X : K⟦X⟧) ∣ f - C K (constantCoeff K f) :=
      X_dvd_iff.mpr (by rw [map_sub, constantCoeff_C, sub_self])
    obtain ⟨g, hg⟩ := hd
    have hh := congrArg (fun a => π (Φ a)) hg
    change π (Φ (f - C K (constantCoeff K f))) = π (Φ (X * g)) at hh
    simp only [map_sub, map_mul, hC, hs, hX, hπZ, zero_mul] at hh
    exact sub_eq_zero.mp hh
  have hSplit (b : Q) : ∃ c : Q, b = s (π b) + Z * c := by
    have hm : b - s (π b) ∈ RingHom.ker π.toRingHom := by
      rw [RingHom.mem_ker]
      change π (b - s (π b)) = 0
      rw [map_sub, hs, sub_self]
    rw [hKer, Ideal.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    refine ⟨c, ?_⟩
    rw [← hc, add_sub_cancel]
  have hExpand (j : ℕ) (a : Q) : ∃ f : K⟦X⟧, ∃ b : Q, a = Φ f + Z ^ j * b := by
    induction j with
    | zero => exact ⟨0, a, by rw [map_zero, pow_zero, one_mul, zero_add]⟩
    | succ j ih =>
      obtain ⟨f, b, he⟩ := ih
      obtain ⟨c, hc⟩ := hSplit b
      refine ⟨f + C K (π b) * X ^ j, c, ?_⟩
      calc
        a = Φ f + Z ^ j * (s (π b) + Z * c) := by rw [← hc]; exact he
        _ = _ := by rw [map_add, map_mul, map_pow, hX, hC, pow_succ]; ring
  have hSurj : Function.Surjective Φ := by
    intro a
    obtain ⟨f, b, hf⟩ := hExpand N a
    exact ⟨f, by rw [hf, hZN, zero_mul, add_zero]⟩
  have hZero (f : K⟦X⟧) : Φ f = 0 ↔ (X : K⟦X⟧) ^ N ∣ f := by
    constructor
    · intro hf
      by_cases h : f = 0
      · exact h.symm ▸ dvd_zero _
      let g := divXPowOrder f
      let j := f.order.toNat
      have he : (X : K⟦X⟧) ^ j * g = f := X_pow_order_mul_divXPowOrder
      have hg : IsUnit g := isUnit_iff_constantCoeff.mpr
        (isUnit_iff_ne_zero.mpr (fun hz => h (constantCoeff_divXPowOrder_eq_zero_iff.mp hz)))
      have hEq : Z ^ j * Φ g = 0 := by
        have he' := congrArg Φ he
        rwa [map_mul, map_pow, hX, hf] at he'
      have hj : Z ^ j = 0 := (hg.map Φ.toRingHom).mul_right_cancel (hEq.trans (zero_mul _).symm)
      rw [← he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ ((hPowers j).mp hj)) _
    · rintro ⟨g, rfl⟩
      rw [map_mul, map_pow, hX, hZN, zero_mul]
  have hDeriv (f : K⟦X⟧) (j : ℕ) :
      D (e (trunc j f)) = v * e (trunc j (powerSeriesCoefficientDerivation δ f)) := by
    induction j with
    | zero => simp only [trunc_zero', map_zero, mul_zero]
    | succ j ih =>
      have hTerm (a : K) : D (s a * Z ^ j) = v * (s (δ a) * Z ^ j) := by
        rw [mul_comm (s a), derivation_mul_horizontal_pow D hDZ, hDs]
        ring
      rw [trunc_succ, trunc_succ, map_add e, map_add e, map_add D, ih, mul_add]
      congr 1
      rw [powerSeriesCoefficientDerivation_coeff]
      simp only [e, Polynomial.aeval_monomial]
      exact hTerm _
  exact ⟨Φ.restrictScalars k, hSurj, hX, hC, hπ, hZero, fun f => hDeriv f N⟩

end SaariVerification
