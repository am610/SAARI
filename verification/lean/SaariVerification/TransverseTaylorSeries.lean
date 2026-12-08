import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import SaariVerification.LocalDerivation

/-!
The normalized transverse derivation gives a formal Taylor map to the
residue field, including when that residue field has positive transcendence
degree. The differentiation rule also proves multiplicativity by induction.
-/

namespace SaariVerification

open scoped PowerSeries
open Function

noncomputable section

section Taylor

variable {k A K : Type*} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K] [CharZero K]
  (e : A →ₐ[k] K)

private def derivationTaylorSeries (D : Derivation k A A) (a : A) :
    PowerSeries K :=
  PowerSeries.mk fun n => e (((D : A → A)^[n]) a) / (n.factorial : _)

omit [CharZero K] in
private theorem derivationTaylorSeries_constantCoeff (D : Derivation k A A) (a : A) :
    PowerSeries.constantCoeff K (derivationTaylorSeries e D a) =
      e a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [derivationTaylorSeries, PowerSeries.coeff_mk, iterate_zero_apply,
    Nat.factorial_zero, Nat.cast_one, div_one]

private theorem derivationTaylorSeries_derivative (D : Derivation k A A) (a : A) :
    PowerSeries.derivative K (derivationTaylorSeries e D a) =
      derivationTaylorSeries e D (D a) := by
  apply PowerSeries.ext
  intro n
  have hN : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hNext : ((n : K) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [PowerSeries.coeff_derivative, derivationTaylorSeries, PowerSeries.coeff_mk,
    iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hN, hNext]
  ring

omit [CharZero K] in
private theorem derivationTaylorSeries_add (D : Derivation k A A) (a b : A) :
    derivationTaylorSeries e D (a + b) = derivationTaylorSeries e D a + derivationTaylorSeries e D b := by
  apply PowerSeries.ext
  intro n
  have hIter (m : ℕ) : ((D : A → A)^[m]) (a + b) = ((D : A → A)^[m]) a + ((D : A → A)^[m]) b := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [iterate_succ_apply', ih, map_add]
  simp only [derivationTaylorSeries, PowerSeries.coeff_mk, map_add, hIter, add_div]

private theorem derivationTaylorSeries_mul (D : Derivation k A A) (a b : A) :
    derivationTaylorSeries e D (a * b) = derivationTaylorSeries e D a * derivationTaylorSeries e D b := by
  apply PowerSeries.ext
  intro n
  induction n generalizing a b with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, derivationTaylorSeries_constantCoeff, map_mul]
  | succ n ih =>
    let t := derivationTaylorSeries e D
    let dSeries := PowerSeries.derivative K
    have hDer (a : A) : dSeries (t a) = t (D a) := derivationTaylorSeries_derivative e D a
    have hAdd (x y : A) : t (x + y) = t x + t y := derivationTaylorSeries_add e D x y
    have h : PowerSeries.coeff K n (dSeries (t (a * b))) =
        PowerSeries.coeff K n (dSeries (t a * t b)) := by
      rw [hDer, D.leibniz, smul_eq_mul, smul_eq_mul, hAdd, dSeries.leibniz,
        smul_eq_mul, smul_eq_mul, hDer, hDer, map_add, map_add]
      exact congrArg₂ (· + ·) (ih a (D b)) (ih b (D a))
    have hNZ : ((n : K) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    change PowerSeries.coeff K n (PowerSeries.derivative K (t (a * b))) =
      PowerSeries.coeff K n (PowerSeries.derivative K (t a * t b)) at h
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h
    exact mul_right_cancel₀ hNZ h

/-- Taylor expansion of a derivation at an algebra homomorphism. -/
def derivationTaylor (D : Derivation k A A) : A →ₐ[k] PowerSeries K where
  toFun := derivationTaylorSeries e D
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp only [derivationTaylorSeries, PowerSeries.coeff_mk, iterate_fixed D.map_zero, map_zero, zero_div]
  map_one' := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff, derivationTaylorSeries_constantCoeff, map_one]
    | succ n => simp only [derivationTaylorSeries, PowerSeries.coeff_mk, iterate_succ_apply,
        D.map_one_eq_zero, iterate_fixed D.map_zero, map_zero, zero_div, PowerSeries.coeff_one,
        Nat.succ_ne_zero, if_false]
  map_add' := derivationTaylorSeries_add e D
  map_mul' := derivationTaylorSeries_mul e D
  commutes' a := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.algebraMap_apply]
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, derivationTaylorSeries_constantCoeff,
        PowerSeries.constantCoeff_C, e.commutes]
    | succ n => simp only [derivationTaylorSeries, PowerSeries.coeff_mk, iterate_succ_apply,
        D.map_algebraMap, iterate_fixed D.map_zero, map_zero, zero_div, PowerSeries.coeff_succ_C]

theorem derivationTaylor_constantCoeff (D : Derivation k A A) (a : A) :
    PowerSeries.constantCoeff K (derivationTaylor e D a) = e a :=
  derivationTaylorSeries_constantCoeff e D a

theorem derivationTaylor_derivative (D : Derivation k A A) (a : A) :
    PowerSeries.derivative K (derivationTaylor e D a) = derivationTaylor e D (D a) :=
  derivationTaylorSeries_derivative e D a

theorem derivationTaylor_coeff (D : Derivation k A A) (a : A) (n : ℕ) :
    PowerSeries.coeff K n (derivationTaylor e D a) = e (((D : A → A)^[n]) a) / (n.factorial : K) := by
  change PowerSeries.coeff K n (derivationTaylorSeries e D a) = _
  simp only [derivationTaylorSeries, PowerSeries.coeff_mk]

end Taylor

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CharZero (IsLocalRing.ResidueField A)]

/-- Taylor expansion of the residue under a regular derivation. -/
def transverseTaylor (D : Derivation k A A) : A →ₐ[k] PowerSeries (IsLocalRing.ResidueField A) :=
  derivationTaylor (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) D

theorem transverseTaylor_constantCoeff (D : Derivation k A A) (a : A) :
    PowerSeries.constantCoeff (IsLocalRing.ResidueField A) (transverseTaylor D a) =
      IsLocalRing.residue A a :=
  derivationTaylor_constantCoeff _ D a

theorem transverseTaylor_derivative (D : Derivation k A A) (a : A) :
    PowerSeries.derivative (IsLocalRing.ResidueField A) (transverseTaylor D a) = transverseTaylor D (D a) :=
  derivationTaylor_derivative _ D a

/-- A parameter of derivative one and residue zero maps to the series variable. -/
theorem transverseTaylor_parameter (D : Derivation k A A) {z : A} (hz : IsLocalRing.residue A z = 0)
    (hDz : D z = 1) : transverseTaylor D z = PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  let K := IsLocalRing.ResidueField A
  let e := IsScalarTower.toAlgHom k A K
  change PowerSeries.coeff K n (derivationTaylorSeries e D z) = PowerSeries.coeff K n PowerSeries.X
  rcases n with _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_X]
    exact (derivationTaylorSeries_constantCoeff e D z).trans hz
  · rcases n with _ | n
    · simp only [zero_add, derivationTaylorSeries, PowerSeries.coeff_mk, iterate_one, hDz, map_one,
        Nat.factorial_one, Nat.cast_one, div_one, PowerSeries.coeff_one_X]
    · simp only [derivationTaylorSeries, PowerSeries.coeff_mk, iterate_succ_apply, hDz,
        D.map_one_eq_zero, iterate_fixed D.map_zero, map_zero, zero_div, PowerSeries.coeff_X,
        if_neg (by omega : n + 2 ≠ 1)]

end

end SaariVerification
