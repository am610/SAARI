import SaariVerification.DifferentialPolynomials
import SaariVerification.FractionDerivation
import SaariVerification.PowerSeriesCoefficientDerivation
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Derivation

/-!
The Euler derivation on formal Laurent series with a derivation on
coefficients. Polynomial coefficients in a logarithm allow formal
integration at the resonant Laurent exponent.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries

noncomputable section

private def powerSeriesEulerWithCoefficients {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) :
    Derivation k R⟦X⟧ R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) • (PowerSeries.derivative R).restrictScalars k +
    powerSeriesCoefficientDerivation D

private theorem powerSeriesEulerWithCoefficients_coeff {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) (p : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff R n (powerSeriesEulerWithCoefficients D p) =
      (n : R) * PowerSeries.coeff R n p + D (PowerSeries.coeff R n p) := by
  change PowerSeries.coeff R n (PowerSeries.X * PowerSeries.derivative R p +
    powerSeriesCoefficientDerivation D p) = _
  rw [map_add, powerSeriesCoefficientDerivation_coeff]
  congr 1
  cases n with
  | zero => simp only [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

local instance {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] :
    @IsScalarTower k R⟦X⟧ R⸨X⸩ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem laurent_base_smul_eq_mul {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (a : k) (f : R⸨X⸩) :
    a • f = algebraMap k R⸨X⸩ a * f := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul]
  apply HahnSeries.ext
  funext n
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, Algebra.smul_def, smul_eq_mul]

private def localizedEuler {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) :
    @Derivation k R⸨X⸩ R⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  localizationDerivation (K := k) (F := R⸨X⸩) (Submonoid.powers (PowerSeries.X : R⟦X⟧))
    (powerSeriesEulerWithCoefficients D)

/-- The Euler derivation `t * ∂/∂t` together with a derivation on
    the Laurent coefficient ring. -/
def laurentEulerWithCoefficients {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) :
    Derivation k R⸨X⸩ R⸨X⸩ where
  toFun := localizedEuler D
  map_add' f g := by
    letI : Module k R⸨X⸩ := Algebra.toModule
    exact (localizedEuler D).map_add f g
  map_one_eq_zero' := by
    letI : Module k R⸨X⸩ := Algebra.toModule
    exact (localizedEuler D).map_one_eq_zero
  leibniz' f g := by
    letI : Module k R⸨X⸩ := Algebra.toModule
    exact (localizedEuler D).leibniz f g
  map_smul' a f := by
    change localizedEuler D (algebraMap k R⸨X⸩ a * f) = a • localizedEuler D f
    rw [laurent_base_smul_eq_mul]
    letI : Module k R⸨X⸩ := Algebra.toModule
    rw [(localizedEuler D).leibniz, (localizedEuler D).map_algebraMap, smul_zero, add_zero, smul_eq_mul]

private theorem laurentEulerWithCoefficients_powerSeries {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) (p : R⟦X⟧) :
    laurentEulerWithCoefficients D (p : R⸨X⸩) =
      (powerSeriesEulerWithCoefficients D p : R⸨X⸩) :=
  localizationDerivation_algebraMap (F := R⸨X⸩)
    (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (powerSeriesEulerWithCoefficients D) p

private theorem laurentEulerWithCoefficients_single_one {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) :
    laurentEulerWithCoefficients D (HahnSeries.single 1 (1 : R) : R⸨X⸩) =
      HahnSeries.single 1 (1 : R) := by
  rw [← HahnSeries.ofPowerSeries_X, laurentEulerWithCoefficients_powerSeries]
  congr 1
  change PowerSeries.X * PowerSeries.derivative R (PowerSeries.X : R⟦X⟧) +
    powerSeriesCoefficientDerivation D PowerSeries.X = PowerSeries.X
  rw [PowerSeries.derivative_X, mul_one, powerSeriesCoefficientDerivation_X, add_zero]

private theorem laurentEulerWithCoefficients_single {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) (j : ℤ) :
    laurentEulerWithCoefficients D (HahnSeries.single j (1 : R) : R⸨X⸩) =
      (j : R⸨X⸩) * HahnSeries.single j (1 : R) := by
  let E := laurentEulerWithCoefficients D
  let t : R⸨X⸩ := HahnSeries.single 1 1
  have hT : E t = t := laurentEulerWithCoefficients_single_one D
  have hPow (n : ℕ) : t ^ n = HahnSeries.single (n : ℤ) (1 : R) := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  have hNat (n : ℕ) : E (HahnSeries.single (n : ℤ) (1 : R)) =
      (n : R⸨X⸩) * HahnSeries.single (n : ℤ) (1 : R) := by
    rw [← hPow, E.leibniz_pow, hT, smul_eq_mul, nsmul_eq_mul]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, pow_succ]
  cases j with
  | ofNat n => exact hNat n
  | negSucc n =>
    let p : R⸨X⸩ := HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : R)
    let q : R⸨X⸩ := HahnSeries.single ((n + 1 : ℕ) : ℤ) (1 : R)
    have hpq : p * q = 1 := by
      dsimp only [p, q]
      rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, ← HahnSeries.C_apply, map_one]
    have hq : E q = ((n + 1 : ℕ) : R⸨X⸩) * q := hNat (n + 1)
    change E p = _ * p
    rw [E.leibniz_of_mul_eq_one hpq, smul_eq_mul, hq, Int.cast_negSucc]
    linear_combination -((n + 1 : ℕ) : R⸨X⸩) * p * hpq

private theorem laurentEulerWithCoefficients_powerSeries_coeff {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)
    (p : R⟦X⟧) (n : ℤ) :
    (laurentEulerWithCoefficients D (p : R⸨X⸩)).coeff n =
      (n : R) * (p : R⸨X⸩).coeff n + D ((p : R⸨X⸩).coeff n) := by
  rw [laurentEulerWithCoefficients_powerSeries]
  cases n with
  | ofNat j =>
    rw [Int.ofNat_eq_coe]
    simp only [LaurentSeries.coeff_coe_powerSeries, Int.cast_natCast,
      powerSeriesEulerWithCoefficients_coeff]
  | negSucc j =>
    have hZero (q : R⟦X⟧) : (q : R⸨X⸩).coeff (Int.negSucc j) = 0 := by
      change (HahnSeries.ofPowerSeries ℤ R q).coeff (Int.negSucc j) = 0
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
      rintro ⟨i, hi⟩
      exact not_le_of_gt (Int.negSucc_lt_zero j) (hi ▸ Int.natCast_nonneg i)
    simp only [hZero, mul_zero, map_zero, add_zero]

/-- The Euler operator acts separately on each Laurent exponent. -/
theorem laurentEulerWithCoefficients_coeff {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)
    (f : R⸨X⸩) (n : ℤ) :
    (laurentEulerWithCoefficients D f).coeff n = (n : R) * f.coeff n + D (f.coeff n) := by
  let E := laurentEulerWithCoefficients D
  let j := f.order
  let p : R⟦X⟧ := f.powerSeriesPart
  let s : R⸨X⸩ := HahnSeries.single j 1
  have hf : s * (p : R⸨X⸩) = f := LaurentSeries.single_order_mul_powerSeriesPart f
  have hShift (a : R⸨X⸩) : (s * a).coeff n = a.coeff (n - j) := by
    simpa only [sub_add_cancel, one_mul, s] using
      (HahnSeries.coeff_single_mul_add (a := n - j) (b := j) (r := (1 : R)) (x := a))
  have hScalar (a : R⸨X⸩) : ((j : R⸨X⸩) * a).coeff n = (j : R) * a.coeff n := by
    rw [← map_intCast (HahnSeries.C (Γ := ℤ)) j, HahnSeries.C_apply]
    simpa only [add_zero] using
      (HahnSeries.coeff_single_mul_add (a := n) (b := 0) (r := (j : R)) (x := a))
  change (E f).coeff n = _
  rw [← hf, E.leibniz, smul_eq_mul, smul_eq_mul,
    show E s = (j : R⸨X⸩) * s from laurentEulerWithCoefficients_single D j,
    mul_comm (p : R⸨X⸩), mul_assoc (j : R⸨X⸩), HahnSeries.coeff_add, hScalar]
  simp only [hShift]
  rw [show (E (p : R⸨X⸩)).coeff (n - j) = ((n - j : ℤ) : R) * (p : R⸨X⸩).coeff (n - j) +
    D ((p : R⸨X⸩).coeff (n - j)) from laurentEulerWithCoefficients_powerSeries_coeff D p (n - j),
    Int.cast_sub]
  ring

open Polynomial in
private theorem polynomial_euler_surjective {k : Type*} [Field k] [CharZero k] (a : k) :
    Function.Surjective (fun p : k[X] => C a * p + p.derivative) := by
  intro p
  by_cases ha : a = 0
  · obtain ⟨q, hq⟩ := exists_polynomial_antiderivative p
    exact ⟨q, by simpa only [ha, map_zero, zero_mul, zero_add] using hq⟩
  have hMonomial (n : ℕ) (b : k) :
      ∃ q : k[X], C a * q + q.derivative = monomial n b := by
    induction n generalizing b with
    | zero =>
      refine ⟨C (a⁻¹ * b), ?_⟩
      simp only [derivative_C, add_zero, ← map_mul, monomial_zero_left]
      congr 1
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    | succ n ih =>
      let q := monomial (n + 1) (a⁻¹ * b)
      have hq : C a * q = monomial (n + 1) b := by
        change C a * monomial (n + 1) (a⁻¹ * b) = _
        rw [C_mul_monomial, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      obtain ⟨r, hr⟩ := ih ((a⁻¹ * b) * ((n : k) + 1))
      have hDer : q.derivative = C a * r + r.derivative := by
        dsimp only [q]
        rw [derivative_monomial_succ, hr]
      refine ⟨q - r, ?_⟩
      rw [mul_sub, derivative_sub, hq, hDer]
      abel
  induction p using Polynomial.induction_on' with
  | monomial n b => exact hMonomial n b
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    change C a * r + r.derivative = p at hr
    change C a * s + s.derivative = q at hs
    change C a * (r + s) + (r + s).derivative = _
    rw [mul_add, derivative_add, add_add_add_comm, hr, hs]

/-- With polynomial coefficients in a formal logarithm, the Laurent Euler
derivation has an antiderivative for every series. Zero target coefficients
can be integrated by zero, so the antiderivative stays bounded below. -/
theorem logLaurentEuler_surjective {k : Type*} [Field k] [CharZero k] :
    Function.Surjective
      (laurentEulerWithCoefficients (Polynomial.derivative' (R := k))) := by
  classical
  intro f
  let h (n : ℤ) := polynomial_euler_surjective (n : k) (f.coeff n)
  let g (n : ℤ) := if f.coeff n = 0 then 0 else (h n).choose
  have hBound : BddBelow (Function.support g) := by
    apply HahnSeries.forallLTEqZero_supp_BddBelow g f.order
    intro n hn
    have hf : f.coeff n = 0 := by
      by_contra hne
      exact (not_le_of_gt hn) (HahnSeries.order_le_of_coeff_ne_zero hne)
    exact if_pos hf
  refine ⟨HahnSeries.ofSuppBddBelow g hBound, HahnSeries.ext ?_⟩
  funext n
  rw [laurentEulerWithCoefficients_coeff, HahnSeries.ofSuppBddBelow_coeff]
  by_cases hn : f.coeff n = 0
  · simp only [g, if_pos hn, hn, mul_zero, map_zero, add_zero]
  · simp only [g, if_neg hn]
    rw [← map_intCast (Polynomial.C : k →+* Polynomial k) n]
    exact (h n).choose_spec

end
end SaariVerification
