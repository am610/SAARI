import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
Polynomial Lie derivatives along a trajectory. Noetherian stabilization
expresses a sufficiently high Lie derivative in terms of the preceding
ones. The result can be used to propagate a polynomial constraint along
a polynomial ordinary differential equation.
-/
namespace SaariVerification

open scoped BigOperators

noncomputable section

variable {ι : Type*}

abbrev PhasePolynomial (ι : Type*) := MvPolynomial ι ℂ

/-- Lie derivative in a polynomial vector field. -/
def lieDerivative (V : ι → PhasePolynomial ι) :
    Derivation ℂ (PhasePolynomial ι) (PhasePolynomial ι) :=
  MvPolynomial.mkDerivation ℂ V

@[simp] theorem lieDerivative_X (V : ι → PhasePolynomial ι) (i : ι) :
    lieDerivative V (MvPolynomial.X i) = V i :=
  MvPolynomial.mkDerivation_X ℂ V i

/-- Evaluating the Lie derivative gives the physical-time derivative
    along any solution of the polynomial equations. -/
theorem hasDerivAt_polynomial_along_flow (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {t : ℝ} (hx : ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    (p : PhasePolynomial ι) :
    HasDerivAt (fun τ => MvPolynomial.aeval (x τ) p)
      (MvPolynomial.aeval (x t) (lieDerivative V p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using (hasDerivAt_const t a)
  | add p r hp hr =>
    simpa only [map_add] using HasDerivAt.add hp hr
  | mul_X p i hp =>
    simpa only [Derivation.leibniz, smul_eq_mul, lieDerivative_X, MvPolynomial.aeval_X,
      map_mul, map_add, mul_comm, add_comm] using hp.mul (hx i)

/-- The order-n polynomial Lie jet of a polynomial observable. -/
def lieJet (V : ι → PhasePolynomial ι) (p : PhasePolynomial ι) (n : ℕ) :
    PhasePolynomial ι :=
  (lieDerivative V)^[n] p

/-- A polynomial substitution commutes with a Lie derivative up to a
    scalar factor if it does so on the coordinate variables. -/
theorem map_lieDerivative_of_X {κ : Type*} (V : ι → PhasePolynomial ι)
    (W : κ → PhasePolynomial κ) (f : PhasePolynomial ι →ₐ[ℂ] PhasePolynomial κ)
    (c : PhasePolynomial κ) (h : ∀ i, f (V i) = c * lieDerivative W (f (MvPolynomial.X i)))
    (p : PhasePolynomial ι) :
    f (lieDerivative V p) = c * lieDerivative W (f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, lieDerivative_X, map_mul, map_add, hp, h]
    ring

/-- A polynomial substitution that intertwines the coordinate vector
    fields also intertwines all Lie jets. -/
theorem map_lieJet_of_X {κ : Type*} (V : ι → PhasePolynomial ι) (W : κ → PhasePolynomial κ)
    (f : PhasePolynomial ι →ₐ[ℂ] PhasePolynomial κ)
    (h : ∀ i, f (V i) = lieDerivative W (f (MvPolynomial.X i)))
    (p : PhasePolynomial ι) (n : ℕ) :
    f (lieJet V p n) = lieJet W (f p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lieJet, Function.iterate_succ_apply'] at *
    rw [map_lieDerivative_of_X V W f 1 (fun i => by rw [one_mul, h]),
      one_mul, ih]

theorem hasDerivAt_lieJet (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {t : ℝ} (hx : ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    (p : PhasePolynomial ι) (n : ℕ) :
    HasDerivAt (fun τ => MvPolynomial.aeval (x τ) (lieJet V p n))
      (MvPolynomial.aeval (x t) (lieJet V p (n + 1))) t := by
  simpa only [lieJet, Function.iterate_succ_apply'] using
    hasDerivAt_polynomial_along_flow V x hx (lieJet V p n)

/-- For each polynomial observable, sufficiently many of its Lie jets
    determine a polynomial recurrence for the next derivative. -/
theorem exists_lieJet_recurrence [Finite ι] (V : ι → PhasePolynomial ι)
    (p : PhasePolynomial ι) :
    ∃ n : ℕ, ∃ a : Fin (n + 1) → PhasePolynomial ι,
      lieJet V p (n + 1) = ∑ i, a i * lieJet V p i := by
  classical
  let J (n : ℕ) := Ideal.span (Set.range (fun i : Fin (n + 1) => lieJet V p i))
  have hmono : Monotone J := by
    intro n m hnm
    apply Ideal.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hnm)⟩, rfl⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨J, hmono⟩
  have hmem : lieJet V p (n + 1) ∈ J (n + 1) :=
    Ideal.subset_span (Set.mem_range_self (Fin.last (n + 1)))
  have he : J n = J (n + 1) := hn (n + 1) (Nat.le_succ n)
  rw [← he] at hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  exact ⟨n, a, ha.symm⟩

end
end SaariVerification
