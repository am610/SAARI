import SaariVerification.TruncatedHorizontalPowerSeries

/-!
Power series truncated at successive horizontal degrees form a tower.
The kernel at each step is the last coefficient, on which any
surjective coefficient derivation still admits antiderivatives.
-/
namespace SaariVerification

open scoped PowerSeries

abbrev FormalJet (R : Type*) [CommRing R] (n : ℕ) :=
  R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n}

namespace FormalJet

set_option maxHeartbeats 250000
set_option maxRecDepth 500

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

noncomputable local instance (n : ℕ) : Module (FormalJet R n) (FormalJet R n) :=
  Semiring.toModule

/-- The horizontal power-series jet quotient map. -/
def mk (n : ℕ) : R⟦X⟧ →ₐ[k] FormalJet R n :=
  Ideal.Quotient.mkₐ k _

theorem mk_surjective (n : ℕ) : Function.Surjective (mk (k := k) (R := R) n) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem mk_eq_zero_iff (n : ℕ) (f : R⟦X⟧) :
    mk (k := k) n f = 0 ↔ (PowerSeries.X : R⟦X⟧) ^ n ∣ f := by
  change (Ideal.Quotient.mk _ f = 0) ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Forgetting the last coefficient maps one jet degree to the preceding degree. -/
def step (n : ℕ) : FormalJet R (n + 1) →ₐ[k] FormalJet R n :=
  Ideal.Quotient.liftₐ _ (mk n) (fun f hf => by
    rw [Ideal.mem_span_singleton] at hf
    exact (mk_eq_zero_iff n f).mpr ((pow_dvd_pow _ (Nat.le_succ n)).trans hf))

theorem step_mk (n : ℕ) (f : R⟦X⟧) :
    step (k := k) n (mk (k := k) (n + 1) f) = mk (k := k) n f := rfl

theorem step_surjective (n : ℕ) : Function.Surjective (step (k := k) (R := R) n) := by
  intro a
  obtain ⟨f, rfl⟩ := mk_surjective (k := k) n a
  exact ⟨mk (k := k) (n + 1) f, step_mk n f⟩

theorem uniformizer_pow_zero {n N : ℕ} (h : n ≤ N) :
    (mk (k := k) n (PowerSeries.X : R⟦X⟧)) ^ N = 0 := by
  rw [← map_pow, mk_eq_zero_iff]
  exact pow_dvd_pow _ h

theorem step_kernel_form (n : ℕ) (a : FormalJet R (n + 1))
    (ha : step (k := k) n a = 0) :
    ∃ b : R⟦X⟧, a = mk (k := k) (n + 1) (PowerSeries.X ^ n * b) := by
  obtain ⟨f, rfl⟩ := mk_surjective (k := k) (n + 1) a
  rw [step_mk, mk_eq_zero_iff] at ha
  obtain ⟨b, rfl⟩ := ha
  exact ⟨b, rfl⟩

theorem step_kernel_killed (n : ℕ) (a : FormalJet R (n + 1))
    (ha : step (k := k) n a = 0) :
    mk (k := k) (n + 1) PowerSeries.X * a = 0 := by
  obtain ⟨b, rfl⟩ := step_kernel_form n a ha
  rw [← map_mul, mk_eq_zero_iff, ← mul_assoc, ← pow_succ']
  exact dvd_mul_right _ _

theorem step_kernel_nilpotent {n : ℕ} (hn : 0 < n) :
    IsNilpotent (RingHom.ker (step (k := k) (R := R) n).toRingHom) := by
  let z := mk (k := k) (R := R) (n + 1) PowerSeries.X
  let I := RingHom.ker (step (k := k) (R := R) n).toRingHom
  have hLe : I ≤ Ideal.span {z ^ n} := by
    intro a ha
    have ha' : step (k := k) n a = 0 := RingHom.mem_ker.mp ha
    obtain ⟨p, rfl⟩ := step_kernel_form n a ha'
    rw [Ideal.mem_span_singleton]
    refine ⟨mk (k := k) (n + 1) p, ?_⟩
    rw [← map_pow, ← map_mul]
  have hTwo : (Ideal.span {z ^ n} : Ideal (FormalJet R (n + 1))) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot]
    exact uniformizer_pow_zero (by omega)
  have hPow : I ^ 2 ≤ (Ideal.span {z ^ n} : Ideal (FormalJet R (n + 1))) ^ 2 :=
    pow_le_pow_left' hLe 2
  have heq : I ^ 2 = (⊥ : Ideal (FormalJet R (n + 1))) :=
    le_antisymm (hPow.trans_eq hTwo) bot_le
  exact ⟨2, heq.trans Ideal.zero_eq_bot.symm⟩

private theorem derivative_preserves_jet (D : Derivation k R R) (n : ℕ) (f : R⟦X⟧)
    (hf : mk (k := k) n f = 0) :
    mk (k := k) n (powerSeriesCoefficientDerivation D f) = 0 := by
  rw [mk_eq_zero_iff] at hf ⊢
  obtain ⟨g, rfl⟩ := hf
  rw [derivation_mul_horizontal_pow (powerSeriesCoefficientDerivation D)
    (powerSeriesCoefficientDerivation_X D)]
  exact dvd_mul_right _ _

/-- The coefficient derivation on a jet is induced by differentiation
of its power-series coefficients. -/
noncomputable def derivative (D : Derivation k R R) (n : ℕ) :
    Derivation k (FormalJet R n) (FormalJet R n) :=
  Derivation.liftOfSurjective (mk_surjective (k := k) (R := R) n)
    (d := powerSeriesCoefficientDerivation D) (derivative_preserves_jet D n)

theorem derivative_mk (D : Derivation k R R) (n : ℕ) (f : R⟦X⟧) :
    derivative D n (mk (k := k) n f) = mk (k := k) n (powerSeriesCoefficientDerivation D f) :=
  Derivation.liftOfSurjective_apply (mk_surjective (k := k) (R := R) n)
    (d := powerSeriesCoefficientDerivation D) (derivative_preserves_jet D n) f

theorem derivative_step (D : Derivation k R R) (n : ℕ) (a : FormalJet R (n + 1)) :
    step (k := k) n (derivative D (n + 1) a) = derivative D n (step (k := k) n a) := by
  obtain ⟨f, rfl⟩ := mk_surjective (k := k) (n + 1) a
  let p := powerSeriesCoefficientDerivation D f
  calc
    step (k := k) n (derivative D (n + 1) (mk (k := k) (n + 1) f)) =
        step (k := k) n (mk (k := k) (n + 1) p) :=
      congrArg (step (k := k) (R := R) n) (derivative_mk D (n + 1) f)
    _ = mk (k := k) n p := step_mk n p
    _ = derivative D n (mk (k := k) n f) := (derivative_mk D n f).symm

theorem derivative_uniformizer (D : Derivation k R R) (n : ℕ) :
    derivative D n (mk (k := k) n PowerSeries.X) = 0 := by
  exact (derivative_mk D n PowerSeries.X).trans
    ((congrArg (mk (k := k) (R := R) n) (powerSeriesCoefficientDerivation_X D)).trans
      (map_zero (mk (k := k) (R := R) n)))

theorem derivative_constant (D : Derivation k R R) (n : ℕ) (a : R) :
    derivative D n (mk (k := k) n (PowerSeries.C R a)) = mk (k := k) n (PowerSeries.C R (D a)) := by
  have hC : powerSeriesCoefficientDerivation D (PowerSeries.C R a) = PowerSeries.C R (D a) := by
    apply PowerSeries.ext
    intro j
    simp only [powerSeriesCoefficientDerivation_coeff, PowerSeries.coeff_C]
    by_cases h : j = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, D.map_zero]
  exact (derivative_mk D n (PowerSeries.C R a)).trans
    (congrArg (mk (k := k) (R := R) n) hC)

theorem step_kernel_integrable (D : Derivation k R R) (hD : Function.Surjective D)
    (n : ℕ) (a : FormalJet R (n + 1)) (ha : step (k := k) n a = 0) :
    ∃ b, step (k := k) n b = 0 ∧ derivative D (n + 1) b = a := by
  obtain ⟨f, rfl⟩ := step_kernel_form n a ha
  choose g hg using fun i : ℕ => hD (PowerSeries.coeff R i f)
  let p := PowerSeries.mk g
  have hp : powerSeriesCoefficientDerivation D p = f := by
    apply PowerSeries.ext
    intro i
    rw [powerSeriesCoefficientDerivation_coeff, PowerSeries.coeff_mk, hg]
  refine ⟨mk (k := k) (n + 1) (PowerSeries.X ^ n * p), ?_, ?_⟩
  · rw [step_mk, mk_eq_zero_iff]
    exact dvd_mul_right _ _
  · have hP : powerSeriesCoefficientDerivation D (PowerSeries.X ^ n * p) = PowerSeries.X ^ n * f := by
      rw [derivation_mul_horizontal_pow (powerSeriesCoefficientDerivation D)
        (powerSeriesCoefficientDerivation_X D), hp]
    exact (derivative_mk D (n + 1) (PowerSeries.X ^ n * p)).trans
      (congrArg (mk (k := k) (R := R) (n + 1)) hP)


/-- The constant coefficient is defined on every positive jet degree. -/
def constantCoeff {n : ℕ} (hn : 0 < n) : FormalJet R n →ₐ[k] R :=
  let c : R⟦X⟧ →ₐ[k] R :=
    { toRingHom := PowerSeries.constantCoeff R
      commutes' := fun a => by
        change PowerSeries.constantCoeff R (algebraMap k R⟦X⟧ a) = _
        rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
  Ideal.Quotient.liftₐ _ c (fun f hf => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hf
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply f) ▸ (hf 0 hn))

theorem constantCoeff_mk {n : ℕ} (hn : 0 < n) (f : R⟦X⟧) :
    constantCoeff (k := k) hn (mk (k := k) n f) = PowerSeries.constantCoeff R f := rfl

theorem constantCoeff_step {n : ℕ} (hn : 0 < n) (a : FormalJet R (n + 1)) :
    constantCoeff (k := k) hn (step (k := k) n a) =
      constantCoeff (k := k) (Nat.zero_lt_succ n) a := by
  obtain ⟨f, rfl⟩ := mk_surjective (k := k) (n + 1) a
  calc
    constantCoeff (k := k) hn (step (k := k) n (mk (k := k) (n + 1) f)) =
        constantCoeff (k := k) hn (mk (k := k) n f) :=
      congrArg (constantCoeff (k := k) (R := R) hn) (step_mk n f)
    _ = PowerSeries.constantCoeff R f := constantCoeff_mk hn f
    _ = constantCoeff (k := k) (Nat.zero_lt_succ n) (mk (k := k) (n + 1) f) :=
      (constantCoeff_mk (Nat.zero_lt_succ n) f).symm

end FormalJet
end SaariVerification
