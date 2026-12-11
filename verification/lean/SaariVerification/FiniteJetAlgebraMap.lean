import SaariVerification.TruncatedHorizontalPowerSeries

/-!
An algebra map on the coefficient field and a nilpotent value for the
uniformizer determine an algebra map on a finite local jet.
-/
namespace SaariVerification

open scoped PowerSeries

set_option maxHeartbeats 2200000 in
/-- The source jet maps to any algebra with the prescribed coefficient
map and a value of the horizontal parameter killed by the same power. -/
theorem exists_finite_jet_algebra_map {k K S Q : Type*}
    [CommRing k] [Field K] [Algebra k K] [CommRing S] [Algebra k S]
    [CommRing Q] [Algebra k Q] (ρ : S →ₐ[k] K) (s : K →ₐ[k] S)
    (hs : ∀ a, ρ (s a) = a) (Z : S) (N : ℕ)
    (hPowers : ∀ j : ℕ, Z ^ j = 0 ↔ N ≤ j)
    (hKer : RingHom.ker ρ.toRingHom = Ideal.span {Z})
    (g : K →ₐ[k] Q) (z : Q) (hz : z ^ N = 0) :
    ∃ f : S →ₐ[k] Q, f Z = z ∧ ∀ a, f (s a) = g a := by
  obtain ⟨Φ, hSurj, hX, hC, -, hΦker, -⟩ :=
    horizontal_power_series_evaluation ρ s hs Z N hPowers hKer 0 (by simp) 0 0 (by simp)
  let c : Polynomial K →ₐ[k] K⟦X⟧ :=
    (Polynomial.coeToPowerSeries.algHom (R := K) (A := K)).restrictScalars k
  let ψ := Φ.comp c
  have hψ (p : Polynomial K) : ψ p = Φ (p : K⟦X⟧) := rfl
  have hψSurj : Function.Surjective ψ := by
    intro a
    obtain ⟨q, rfl⟩ := hSurj a
    refine ⟨PowerSeries.trunc N q, ?_⟩
    apply sub_eq_zero.mp
    rw [hψ, ← map_sub, hΦker, PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hj, sub_self]
  letI : Algebra K Q := g.toRingHom.toAlgebra
  letI : IsScalarTower k K Q := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  let e : Polynomial K →ₐ[k] Q := (Polynomial.aeval (R := K) z).restrictScalars k
  have hΨKer : RingHom.ker ψ.toRingHom ≤ RingHom.ker e.toRingHom := by
    intro p hp
    have hp' : ψ p = 0 := RingHom.mem_ker.mp hp
    rw [hψ, hΦker, PowerSeries.X_pow_dvd_iff] at hp'
    have hdiv : (Polynomial.X : Polynomial K) ^ N ∣ p := Polynomial.X_pow_dvd_iff.mpr (fun j hj => by
      simpa only [Polynomial.coeff_coe] using hp' j hj)
    obtain ⟨q, rfl⟩ := hdiv
    apply RingHom.mem_ker.mpr
    change e (Polynomial.X ^ N * q) = 0
    rw [map_mul, map_pow, show e Polynomial.X = z from Polynomial.aeval_X z, hz, zero_mul]
  let f₀ := ψ.toRingHom.liftOfSurjective hψSurj ⟨e.toRingHom, hΨKer⟩
  have hf (p : Polynomial K) : f₀ (ψ p) = e p :=
    ψ.toRingHom.liftOfRightInverse_comp_apply
      (Function.surjInv hψSurj) (Function.rightInverse_surjInv hψSurj)
      ⟨e.toRingHom, hΨKer⟩ p
  let f : S →ₐ[k] Q :=
    { toRingHom := f₀
      commutes' := fun a => by
        change f₀ (algebraMap k S a) = _
        rw [← ψ.commutes a, hf, e.commutes] }
  refine ⟨f, ?_, ?_⟩
  · have hψX : ψ Polynomial.X = Z := by rw [hψ, Polynomial.coe_X, hX]
    change f₀ Z = z
    rw [← hψX, hf]
    exact Polynomial.aeval_X z
  · intro a
    have hψC : ψ (Polynomial.C a) = s a := by rw [hψ, Polynomial.coe_C, hC]
    change f₀ (s a) = g a
    rw [← hψC, hf]
    exact Polynomial.aeval_C z a


/-- A property of a finite jet follows from its validity on the
coefficient section and the uniformizer and closure under sums and products. -/
theorem finite_jet_induction {k K S : Type*}
    [CommRing k] [Field K] [Algebra k K] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] K) (s : K →ₐ[k] S) (hs : ∀ a, ρ (s a) = a)
    (Z : S) (N : ℕ) (hNil : Z ^ N = 0)
    (hKer : RingHom.ker ρ.toRingHom = Ideal.span {Z})
    (P : S → Prop) (hSection : ∀ a, P (s a)) (hZ : P Z)
    (hAdd : ∀ a b, P a → P b → P (a + b))
    (hMul : ∀ a b, P a → P b → P (a * b)) : ∀ a, P a := by
  have hZero : P 0 := by simpa only [map_zero] using hSection 0
  have hOne : P 1 := by simpa only [map_one] using hSection 1
  have hPow (j : ℕ) : P (Z ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using hOne
    | succ j ih => rw [pow_succ]; exact hMul _ _ ih hZ
  have hDecomp (a : S) : ∃ b, a = s (ρ a) + Z * b := by
    have hI : a - s (ρ a) ∈ RingHom.ker ρ.toRingHom := by
      rw [RingHom.mem_ker]
      change ρ (a - s (ρ a)) = 0
      rw [map_sub, hs, sub_self]
    rw [hKer, Ideal.mem_span_singleton] at hI
    obtain ⟨b, hb⟩ := hI
    exact ⟨b, by rw [← hb, add_sub_cancel]⟩
  have hApprox (j : ℕ) (a : S) : ∃ b, P b ∧ ∃ c, a = b + Z ^ j * c := by
    induction j with
    | zero => exact ⟨0, hZero, a, by rw [pow_zero, one_mul, zero_add]⟩
    | succ j ih =>
      obtain ⟨b, hb, c, hc⟩ := ih
      obtain ⟨e, he⟩ := hDecomp c
      refine ⟨b + Z ^ j * s (ρ c), hAdd _ _ hb (hMul _ _ (hPow j) (hSection _)), e, ?_⟩
      calc
        a = b + Z ^ j * (s (ρ c) + Z * e) := by rw [← he]; exact hc
        _ = _ := by rw [pow_succ]; ring
  intro a
  obtain ⟨b, hb, c, hc⟩ := hApprox N a
  rw [hNil, zero_mul, add_zero] at hc
  exact hc.symm ▸ hb

end SaariVerification
