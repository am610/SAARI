import SaariVerification.DifferentialCurveBasis
import SaariVerification.FiniteJetAlgebraMap
import SaariVerification.NilpotentBasisLift

/-!
A finite horizontal jet lifts through a one-degree extension by correcting
the values of the constant basis elements inside the last coefficient.
-/
namespace SaariVerification

universe u v

set_option maxHeartbeats 2900000 in
/-- Across one target jet degree, an antiderivative of each basis error
corrects the lift to a differential algebra map. The horizontal parameter
annihilates the new kernel, so the right sides of the constant basis
equations are fixed during the correction. -/
theorem exists_differential_finite_jet_lift {k K S Q T : Type u} {ι : Type v}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    [CommRing S] [Algebra k S] [CommRing Q] [Algebra k Q] [CommRing T] [Algebra k T]
    (ρ : S →ₐ[k] K) (s : K →ₐ[k] S) (hs : ∀ a, ρ (s a) = a)
    (Z : S) (N : ℕ) (hPowers : ∀ j : ℕ, Z ^ j = 0 ↔ N ≤ j)
    (hKer : RingHom.ker ρ.toRingHom = Ideal.span {Z})
    (D : Derivation k S S) (d : Derivation k K K) (hDZ : D Z = 0)
    (hCompat : ∀ a, ρ (D a) = d (ρ a))
    (x : K) (c : ι → K) (hx : D (s x) = 1) (hc : ∀ i, d (c i) = 0)
    (hb : IsTranscendenceBasis k (Sum.elim (fun _ : PUnit.{u + 1} => x) c))
    (π : Q →ₐ[k] T) (hπ : Function.Surjective π)
    (hNil : IsNilpotent (RingHom.ker π.toRingHom))
    (E : Derivation k Q Q) (e : Derivation k T T) (hE : ∀ a, π (E a) = e (π a))
    (z : Q) (hZPow : z ^ N = 0) (hEZ : E z = 0)
    (hKill : ∀ a, π a = 0 → z * a = 0)
    (hIntegrate : ∀ a, π a = 0 → ∃ b, π b = 0 ∧ E b = a)
    (f₀ : S →ₐ[k] T) (hZ : π z = f₀ Z) (hDiff₀ : ∀ a, e (f₀ a) = f₀ (D a))
    (X : Q) (hX : π X = f₀ (s x)) (hEX : E X = 1) :
    ∃ f : S →ₐ[k] Q, (∀ a, π (f a) = f₀ a) ∧ f Z = z ∧
      f (s x) = X ∧ ∀ a, E (f a) = f (D a) := by
  let b := Sum.elim (fun _ : PUnit.{u + 1} => x) c
  have hSourceNil : Z ^ N = 0 := (hPowers N).mpr le_rfl
  have hLifts (B : PUnit.{u + 1} ⊕ ι → Q) (hB : ∀ i, π (B i) = f₀ (s (b i))) :
      ∃ f : S →ₐ[k] Q, (∀ a, π (f a) = f₀ a) ∧ f Z = z ∧ ∀ i, f (s (b i)) = B i := by
    obtain ⟨g, hg, hgB⟩ := exists_nilpotent_lift_with_basis_values π hπ hNil (f₀.comp s) b hb B hB
    obtain ⟨f, hfZ, hfS⟩ := exists_finite_jet_algebra_map ρ s hs Z N hPowers hKer g z hZPow
    have hRed : ∀ a, π (f a) = f₀ a := by
      apply finite_jet_induction ρ s hs Z N hSourceNil hKer
      · intro a
        rw [hfS]
        exact hg a
      · rwa [hfZ]
      · intro a a' ha ha'
        rw [map_add, map_add, map_add, ha, ha']
      · intro a a' ha ha'
        rw [map_mul, map_mul, map_mul, ha, ha']
    exact ⟨f, hRed, hfZ, fun i => (hfS (b i)).trans (hgB i)⟩
  choose B hB using fun i => hπ (f₀ (s (b i)))
  obtain ⟨g, hg, hgZ, -⟩ := hLifts B hB
  let defect (i : ι) := g (D (s (c i))) - E (g (s (c i)))
  have hDefect (i : ι) : π (defect i) = 0 := by
    change π (g (D (s (c i))) - E (g (s (c i)))) = 0
    rw [map_sub, hE, hg, hg, hDiff₀, sub_self]
  choose a haKer haE using fun i => hIntegrate (defect i) (hDefect i)
  let C : PUnit.{u + 1} ⊕ ι → Q := Sum.elim (fun _ => X) (fun i => g (s (c i)) + a i)
  have hC (i : PUnit.{u + 1} ⊕ ι) : π (C i) = f₀ (s (b i)) := by
    cases i with
    | inl => exact hX
    | inr i =>
      change π (g (s (c i)) + a i) = f₀ (s (c i))
      rw [map_add, hg, haKer, add_zero]
  obtain ⟨f, hf, hfZ, hfB⟩ := hLifts C hC
  have hfX : f (s x) = X := hfB (.inl PUnit.unit)
  have hSame (y : S) (hy : ρ y = 0) : f y = g y := by
    have hyK : y ∈ RingHom.ker ρ.toRingHom := RingHom.mem_ker.mpr hy
    rw [hKer, Ideal.mem_span_singleton] at hyK
    obtain ⟨w, rfl⟩ := hyK
    rw [map_mul, map_mul, hfZ, hgZ, ← sub_eq_zero, ← mul_sub]
    apply hKill
    rw [map_sub, hf, hg, sub_self]
  have hBasisDiff (i : PUnit.{u + 1} ⊕ ι) :
      E (f (s (b i))) = f (D (s (b i))) := by
    cases i with
    | inl i =>
      change E (f (s x)) = f (D (s x))
      rw [hfX, hEX, hx, map_one]
    | inr i =>
      have hci : ρ (D (s (c i))) = 0 := by rw [hCompat, hs, hc]
      change E (f (s (b (.inr i)))) = f (D (s (c i)))
      rw [hSame _ hci, hfB]
      change E (g (s (c i)) + a i) = g (D (s (c i)))
      rw [map_add, haE]
      dsimp only [defect]
      abel
  letI : Algebra K S := s.toRingHom.toAlgebra
  letI : Algebra S Q := f.toRingHom.toAlgebra
  letI : Algebra K Q := (f.comp s).toRingHom.toAlgebra
  letI : IsScalarTower k S Q := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  letI : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq (fun a => (s.commutes a).symm)
  letI : IsScalarTower k K Q := IsScalarTower.of_algebraMap_eq (fun a => ((f.comp s).commutes a).symm)
  letI : IsScalarTower K S Q := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let Δ : Derivation k S Q := E.compAlgebraMap S - (Algebra.linearMap S Q).compDer D
  have hVal (y : S) : Δ y = E (f y) - f (D y) := rfl
  have hΔK : Δ.compAlgebraMap K = 0 :=
    derivation_eq_zero_of_transcendence_basis (Δ.compAlgebraMap K) b hb
      (fun i => sub_eq_zero.mpr (hBasisDiff i))
  have hΔs (y : K) : Δ (s y) = 0 := by
    have h := congrArg (fun δ : Derivation k K Q => δ y) hΔK
    exact h
  have hΔZ : Δ Z = 0 := by rw [hVal, hfZ, hEZ, hDZ, map_zero, sub_zero]
  have hAll : ∀ y, Δ y = 0 :=
    finite_jet_induction ρ s hs Z N hSourceNil hKer (fun y => Δ y = 0) hΔs hΔZ
      (fun a b ha hb => by
        change Δ (a + b) = 0
        rw [map_add, show Δ a = 0 from ha, show Δ b = 0 from hb, add_zero])
      (fun a b ha hb => by
        change Δ (a * b) = 0
        rw [Δ.leibniz, show Δ a = 0 from ha, show Δ b = 0 from hb, smul_zero, smul_zero, add_zero])
  exact ⟨f, hf, hfZ, hfX, fun y => sub_eq_zero.mp (hAll y)⟩

end SaariVerification
