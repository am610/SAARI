import SaariVerification.FiniteTrueTriangleHorizontalExclusion

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 10000000 in
/-- At a finite horizontal divisor, the Newtonian equations exclude a
triangle with exactly one true edge in either ordering of the two
nontrue signed lengths. -/
theorem finite_true_triangle_false_on_horizontal_chart {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m : ℕ) (hm : 0 < m)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (r : Fin 3 → A) (hNonzero : ∀ i, r i ≠ 0)
    (hZero : ∀ i, IsLocalRing.residue A (r i) = 0)
    (e : Fin 3 → Aˣ) (hExterior : ∀ i, (e i : A) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ))
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹) :
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    ∀ I U : k, I ≠ 0 → (∑ i, X i * Y i) = algebraMap k A I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U →
    let ρ := IsLocalRing.residue A
    let x : Fin 3 → A := ![X 2 - X 1, X 3 - X 1, X 3 - X 2]
    let y : Fin 3 → A := ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 2]
    (∀ i, r i ^ 2 = x i * y i) → ρ (X 2) = ρ (X 1) → ρ (X 3) ≠ ρ (X 1) →
    ρ (Y 2) = ρ (Y 1) → ρ (Y 3) = ρ (Y 1) → (∃ i, d (ρ (e i : A)) ≠ 0) → False := by
  intro h12 h13 h23 hForceX hForceY I U hI hInertia hPotential ρ x y
    hSq hTrue hLarge hY₂ hY₃ hVar
  have hFactor (i : Fin 3) : ∃ n : ℕ, ∃ u : Aˣ, r i = z ^ n * (u : A) := by
    obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hNonzero i) hz
    exact ⟨n, u, he.trans (mul_comm _ _)⟩
  choose n u hR using hFactor
  have hn (i : Fin 3) : 0 < n i := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := hZero i
    rw [hR i, he, pow_zero, one_mul] at h
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit) h
  have hU : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_sub, map_sum, map_units_inv, f.commutes, ← hR]
    exact (eq_sub_of_add_eq hPotential).symm
  have hX₀ : ρ (x 0) = 0 := by
    change ρ (X 2 - X 1) = 0
    rw [map_sub, hTrue, sub_self]
  have hX₁ : IsUnit (x 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (X 3 - X 1) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.mpr hLarge
  have hX₂ : IsUnit (x 2) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (X 3 - X 2) ≠ 0
    rw [map_sub, hTrue]
    exact sub_ne_zero.mpr hLarge
  have hYdiff : y 0 = y 1 - y 2 := by
    change Y 2 - Y 1 = (Y 3 - Y 1) - (Y 3 - Y 2)
    ring
  obtain ⟨t, ht, hst, hOrder, _⟩ := finite_true_triangle_orders f.toRingHom hf hz x y n u hn
    hX₀ hX₁ hX₂ hYdiff (fun i => by rw [← hR, hSq]) hU
  let s := n 0
  let order : Fin 3 → ℕ := ![s, s, t]
  rcases hOrder with ⟨hOne, hTwo, _⟩ | ⟨hTwo, hOne, _⟩
  · have hOrderFactor (i : Fin 3) : r i = z ^ order i * (u i : A) := by
      fin_cases i
      · exact hR 0
      · change r 1 = z ^ s * (u 1 : A)
        rw [hR 1, hOne]
      · change r 2 = z ^ t * (u 2 : A)
        rw [hR 2, hTwo]
    simp_rw [hOrderFactor] at h12 h13 h23 hPotential hSq
    exact finite_true_triangle_false_on_ordered_horizontal_chart (B := B) f hf Dtime D d hd hDim
      hz hDz m s t hm ht hst hD X Y hX hY u e hExterior W hSym hExt
      h12 h13 h23 hForceX hForceY I U hI hInertia hPotential hSq hTrue hLarge hY₂ hY₃ hVar
  · let P : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let Q : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let S : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let X' := X ∘ P
    let Y' := Y ∘ P
    let r' := r ∘ Q
    let u' := u ∘ Q
    let e' := e ∘ S
    let W' (i j : Fin 4) := W (P i) (P j)
    have hOrderFactor (i : Fin 3) : r' i = z ^ order i * (u' i : A) := by
      fin_cases i
      · exact hR 0
      · change r 2 = z ^ s * (u 2 : A)
        rw [hR 2, hTwo]
      · change r 1 = z ^ t * (u 1 : A)
        rw [hR 1, hOne]
    have hX' : ∑ i, X' i = 0 := (Equiv.sum_comp P X).trans hX
    have hY' : ∑ i, Y' i = 0 := (Equiv.sum_comp P Y).trans hY
    have hI' : ∑ i, X' i * Y' i = algebraMap k A I :=
      (Equiv.sum_comp P (fun i => X i * Y i)).trans hInertia
    have hExterior' (i : Fin 3) : (e' i : A) ^ 2 = (X' 0 - X' i.succ) * (Y' 0 - Y' i.succ) := by
      fin_cases i
      · exact hExterior 1
      · exact hExterior 0
      · exact hExterior 2
    have hExt' (i : Fin 3) : W' 0 i.succ = (f (e' i : A))⁻¹ := by
      fin_cases i
      · exact hExt 1
      · exact hExt 0
      · exact hExt 2
    have h12' : W' 1 2 = (f (r' 0))⁻¹ := (hSym 2 1).trans h12
    have h13' : W' 1 3 = (f (r' 1))⁻¹ := h23
    have h23' : W' 2 3 = (f (r' 2))⁻¹ := h13
    have hForce (Z : Fin 4 → A)
        (he : ∀ i, Dtime (Dtime (f (Z i))) = ∑ j, (f (Z j) - f (Z i)) * W i j ^ 3)
        (i : Fin 4) : Dtime (Dtime (f (Z (P i)))) = ∑ j, (f (Z (P j)) - f (Z (P i))) * W' i j ^ 3 :=
      (he (P i)).trans (Equiv.sum_comp P (fun j => (f (Z j) - f (Z (P i))) * W (P i) j ^ 3)).symm
    have hPotential' : (∑ i, (f (r' i))⁻¹) + (∑ i, (f (e' i : A))⁻¹) = algebraMap k F U := by
      change (∑ i, (f (r (Q i)))⁻¹) + (∑ i, (f (e (S i) : A))⁻¹) = _
      rw [Equiv.sum_comp Q (fun i => (f (r i))⁻¹), Equiv.sum_comp S (fun i => (f (e i : A))⁻¹)]
      exact hPotential
    let x' : Fin 3 → A := ![X' 2 - X' 1, X' 3 - X' 1, X' 3 - X' 2]
    let y' : Fin 3 → A := ![Y' 2 - Y' 1, Y' 3 - Y' 1, Y' 3 - Y' 2]
    have hSq' (i : Fin 3) : r' i ^ 2 = x' i * y' i := by
      fin_cases i
      · change r 0 ^ 2 = (X 1 - X 2) * (Y 1 - Y 2)
        have he : r 0 ^ 2 = (X 2 - X 1) * (Y 2 - Y 1) := hSq 0
        rw [he]
        ring
      · exact hSq 2
      · exact hSq 1
    have hVar' : ∃ i, d (ρ (e' i : A)) ≠ 0 := by
      obtain ⟨i, hi⟩ := hVar
      exact ⟨S.symm i, by change d (ρ (e (S (S.symm i)) : A)) ≠ 0; rwa [Equiv.apply_symm_apply]⟩
    have hLarge' : ρ (X' 3) ≠ ρ (X' 1) := by
      change ρ (X 3) ≠ ρ (X 2)
      rwa [hTrue]
    simp_rw [hOrderFactor] at h12' h13' h23' hPotential' hSq'
    exact finite_true_triangle_false_on_ordered_horizontal_chart (B := B) f hf Dtime D d hd hDim
      hz hDz m s t hm ht hst hD X' Y' hX' hY' u' e' hExterior' W'
      (fun i j => hSym (P i) (P j)) hExt' h12' h13' h23'
      (hForce X hForceX) (hForce Y hForceY) I U hI hI' hPotential' hSq'
      hTrue.symm hLarge' hY₂.symm (hY₃.trans hY₂.symm) hVar'

end SaariVerification
