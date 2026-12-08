import SaariVerification.DifferentialFiniteJetLift
import SaariVerification.FormalJetTarget

/-!
A finite horizontal jet lifts into power-series coefficients over a
differential extension with antiderivatives, preserving its normalized rate.
-/
namespace SaariVerification

open scoped PowerSeries

universe u v

set_option maxHeartbeats 2600000 in
/-- A differential map on the residue field into a coefficient ring with
antiderivatives extends to every finite horizontal jet. -/
theorem exists_horizontal_differential_jet_expansion_with_section
    {k K S R : Type u} {ι : Type v}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    [CommRing S] [Algebra k S] [CommRing R] [Algebra k R]
    (ρ : S →ₐ[k] K) (s : K →ₐ[k] S) (hs : ∀ a, ρ (s a) = a)
    (Z : S) (N : ℕ) (hN : 0 < N) (hPowers : ∀ j : ℕ, Z ^ j = 0 ↔ N ≤ j)
    (hKer : RingHom.ker ρ.toRingHom = Ideal.span {Z})
    (D : Derivation k S S) (d : Derivation k K K) (hDZ : D Z = 0)
    (hCompat : ∀ a, ρ (D a) = d (ρ a))
    (x : K) (c : ι → K) (hx : D (s x) = 1) (hc : ∀ i, d (c i) = 0)
    (hb : IsTranscendenceBasis k (Sum.elim (fun _ : PUnit.{u + 1} => x) c))
    (E : Derivation k R R) (hE : Function.Surjective E)
    (g : K →ₐ[k] R) (hg : ∀ a, E (g a) = g (d a)) :
    ∃ f : S →ₐ[k] FormalJet R N,
      f Z = FormalJet.mk (k := k) N PowerSeries.X ∧
      f (s x) = FormalJet.mk (k := k) N (PowerSeries.C R (g x)) ∧
      (∀ a, FormalJet.constantCoeff (k := k) hN (f a) = g (ρ a)) ∧
      ∀ a, FormalJet.derivative E N (f a) = f (D a) := by
  let C : R →ₐ[k] R⟦X⟧ :=
    { toRingHom := PowerSeries.C R
      commutes' := fun _ => PowerSeries.algebraMap_apply.symm }
  have hρZ : ρ Z = 0 := RingHom.mem_ker.mp (hKer.symm ▸ Ideal.subset_span (Set.mem_singleton Z))
  have hdx : d x = 1 := by
    have he := hCompat (s x)
    rw [hx, hs, map_one] at he
    exact he.symm
  have hIter (n : ℕ) (hn : n < N) : ∃ f : S →ₐ[k] FormalJet R (n + 1),
      f Z = FormalJet.mk (k := k) (n + 1) PowerSeries.X ∧
      f (s x) = FormalJet.mk (k := k) (n + 1) (PowerSeries.C R (g x)) ∧
      (∀ a, FormalJet.constantCoeff (k := k) (Nat.zero_lt_succ n) (f a) = g (ρ a)) ∧
      ∀ a, FormalJet.derivative E (n + 1) (f a) = f (D a) := by
    induction n with
    | zero =>
      let j := FormalJet.mk (k := k) (R := R) 1
      let f := (j.comp C).comp (g.comp ρ)
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · change j (C (g (ρ Z))) = j PowerSeries.X
        rw [hρZ, map_zero g, map_zero C, map_zero j]
        exact ((FormalJet.mk_eq_zero_iff (k := k) 1 (PowerSeries.X : R⟦X⟧)).mpr
          (by rw [pow_one])).symm
      · change j (PowerSeries.C R (g (ρ (s x)))) = _
        rw [hs]
      · intro a
        change FormalJet.constantCoeff (k := k) _ (j (PowerSeries.C R (g (ρ a)))) = _
        rw [FormalJet.constantCoeff_mk, PowerSeries.constantCoeff_C]
      · intro a
        change FormalJet.derivative E 1 (j (PowerSeries.C R (g (ρ a)))) =
          j (PowerSeries.C R (g (ρ (D a))))
        rw [FormalJet.derivative_constant, hg, hCompat]
    | succ n ih =>
      obtain ⟨f₀, hfZ, hfX, hfC, hfD⟩ := ih (n.lt_succ_self.trans hn)
      let π := FormalJet.step (k := k) (R := R) (n + 1)
      let z := FormalJet.mk (k := k) (R := R) (n + 2) PowerSeries.X
      let X := FormalJet.mk (k := k) (n + 2) (PowerSeries.C R (g x))
      have hTargetZ : π z = f₀ Z := hfZ.symm
      have hTargetX : π X = f₀ (s x) := hfX.symm
      have hDerivX : FormalJet.derivative E (n + 2) X = 1 := by
        change FormalJet.derivative E (n + 2)
          (FormalJet.mk (k := k) (n + 2) (PowerSeries.C R (g x))) = 1
        rw [FormalJet.derivative_constant, hg, hdx, map_one, map_one, map_one]
      obtain ⟨f, hf, hfZ', hfX', hfD'⟩ := exists_differential_finite_jet_lift ρ s hs Z N
        hPowers hKer D d hDZ hCompat x c hx hc hb π (FormalJet.step_surjective (n + 1))
        (FormalJet.step_kernel_nilpotent (Nat.zero_lt_succ n))
        (FormalJet.derivative E (n + 2)) (FormalJet.derivative E (n + 1))
        (FormalJet.derivative_step E (n + 1)) z (FormalJet.uniformizer_pow_zero (by omega))
        (FormalJet.derivative_uniformizer E (n + 2)) (FormalJet.step_kernel_killed (n + 1))
        (FormalJet.step_kernel_integrable E hE (n + 1)) f₀ hTargetZ hfD X hTargetX hDerivX
      refine ⟨f, hfZ', hfX', fun a => ?_, hfD'⟩
      rw [← FormalJet.constantCoeff_step (Nat.zero_lt_succ n)]
      change FormalJet.constantCoeff (k := k) (Nat.zero_lt_succ n) (π (f a)) = g (ρ a)
      rw [hf, hfC]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact hIter n (Nat.lt_succ_self n)

/-- The finite differential expansion exists when the residue has curve
dimension over its constants and a lifted parameter has derivative one. -/
theorem exists_horizontal_differential_jet_expansion {k K S R : Type u}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    [CommRing S] [Algebra k S] [CommRing R] [Algebra k R]
    (ρ : S →ₐ[k] K) (hρ : Function.Surjective ρ)
    (Z : S) (N : ℕ) (hN : 0 < N) (hPowers : ∀ j : ℕ, Z ^ j = 0 ↔ N ≤ j)
    (hKer : RingHom.ker ρ.toRingHom = Ideal.span {Z})
    (D : Derivation k S S) (d : Derivation k K K) (hDZ : D Z = 0)
    (hCompat : ∀ a, ρ (D a) = d (ρ a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) K ≤ 1)
    (x : S) (hx : D x = 1)
    (E : Derivation k R R) (hE : Function.Surjective E)
    (g : K →ₐ[k] R) (hg : ∀ a, E (g a) = g (d a)) :
    ∃ f : S →ₐ[k] FormalJet R N,
      f Z = FormalJet.mk (k := k) N PowerSeries.X ∧
      f x = FormalJet.mk (k := k) N (PowerSeries.C R (g (ρ x))) ∧
      (∀ a, FormalJet.constantCoeff (k := k) hN (f a) = g (ρ a)) ∧
      ∀ a, FormalJet.derivative E N (f a) = f (D a) := by
  have hdx : d (ρ x) = 1 := by rw [← hCompat, hx, map_one]
  obtain ⟨ι, c, hc, hb⟩ := exists_transcendence_basis_with_constant_tail d (ρ x) hdx hDim
  choose y hy using fun i => hρ (c i)
  let C : PUnit.{u + 1} ⊕ ι → S := Sum.elim (fun _ => x) y
  have hC (i : PUnit.{u + 1} ⊕ ι) : ρ (C i) = (AlgHom.id k K) (Sum.elim (fun _ => ρ x) c i) := by
    cases i with
    | inl => rfl
    | inr i => exact hy i
  have hNil : IsNilpotent (RingHom.ker ρ.toRingHom) := by
    refine ⟨N, ?_⟩
    rw [hKer, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_bot.mpr ((hPowers N).mpr le_rfl)
  obtain ⟨s, hs, hBasis⟩ := exists_nilpotent_lift_with_basis_values ρ hρ hNil
    (AlgHom.id k K) _ hb C hC
  have hsx : s (ρ x) = x := hBasis (.inl PUnit.unit)
  obtain ⟨f, hfZ, hfx, hfC, hfD⟩ := exists_horizontal_differential_jet_expansion_with_section
    ρ s hs Z N hN hPowers hKer D d hDZ hCompat (ρ x) c (hsx.symm ▸ hx) hc hb E hE g hg
  exact ⟨f, hfZ, (congrArg f hsx).symm.trans hfx, hfC, hfD⟩

end SaariVerification
