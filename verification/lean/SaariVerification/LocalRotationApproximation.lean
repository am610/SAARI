import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic

/-!
A regular transverse derivation admits arbitrary finite-order solutions
of the scalar equation for rotation of the circular coordinates.
Each correction stays in the original local ring.
-/
namespace SaariVerification

/-- Restrict a derivation to a subring when its image is regular there. -/
noncomputable def regularDerivationRestrict {k A K : Type*} [CommRing k] [CommRing A]
    [CommRing K] [Algebra k A] [Algebra k K]
    (f : A →ₐ[k] K) (hf : Function.Injective f) (D : Derivation k K K)
    (hRegular : ∀ a, D (f a) ∈ f.toRingHom.range) : Derivation k A A := by
  let δ (a : A) := Classical.choose (hRegular a)
  have hδ (a : A) : f (δ a) = D (f a) := Classical.choose_spec (hRegular a)
  have hSmul (c : k) (a : A) : f (c • a) = c • f a := f.toLinearMap.map_smul c a
  exact
    { toFun := δ
      map_add' := fun a b => hf (by simp only [hδ, map_add])
      map_smul' := fun c a => hf (calc
        f (δ (c • a)) = D (c • f a) := by rw [hδ, hSmul]
        _ = c • D (f a) := D.toLinearMap.map_smul c (f a)
        _ = f (c • δ a) := by rw [hSmul, hδ])
      map_one_eq_zero' := hf (by
        change f (δ 1) = f 0
        rw [hδ, map_one, D.map_one_eq_zero, map_zero])
      leibniz' := fun a b => hf (by
        change f (δ (a * b)) = f (a * δ b + b * δ a)
        simp only [hδ, smul_eq_mul, map_mul, map_add, D.leibniz]) }

theorem regularDerivationRestrict_apply {k A K : Type*} [CommRing k] [CommRing A]
    [CommRing K] [Algebra k A] [Algebra k K]
    (f : A →ₐ[k] K) (hf : Function.Injective f) (D : Derivation k K K)
    (hRegular : ∀ a, D (f a) ∈ f.toRingHom.range) (a : A) :
    f (regularDerivationRestrict f hf D hRegular a) = D (f a) :=
  Classical.choose_spec (hRegular a)

theorem exists_unit_derivation_equation_mod_uniformizer
    {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [IsLocalRing A]
    (D : Derivation k A A) (z : A) (hz : z ∈ IsLocalRing.maximalIdeal A)
    (hzD : IsUnit (D z)) (b : A) (N : ℕ) :
    ∃ u : Aˣ, (u : A) - 1 ∈ IsLocalRing.maximalIdeal A ∧
      z ^ N ∣ D (u : A) - b * (u : A) := by
  let M := IsLocalRing.maximalIdeal A
  have hApprox (n : ℕ) :
      ∃ u : A, u - 1 ∈ M ∧ ∃ a : A, D u - b * u = z ^ n * a := by
    induction n with
    | zero => exact ⟨1, by simp [M], -b, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu, a, ha⟩ := ih
      have hNumeral : IsUnit ((n + 1 : ℕ) : A) := by
        rw [← map_natCast (algebraMap k A)]
        exact (isUnit_iff_ne_zero.mpr
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : k) ≠ 0)).map _
      let v := (hNumeral.mul hzD).unit
      let c := -((↑(v⁻¹ : Aˣ) : A) * a)
      have hv : (v : A) = ((n + 1 : ℕ) : A) * D z := (hNumeral.mul hzD).unit_spec
      have hc : (((n + 1 : ℕ) : A) * D z) * c = -a := by
        rw [← hv, show c = -((↑(v⁻¹ : Aˣ) : A) * a) from rfl, mul_neg, ← mul_assoc,
          Units.mul_inv, one_mul]
      have hδ : D (z ^ (n + 1) * c) =
          z ^ n * ((((n + 1 : ℕ) : A) * D z) * c) + z ^ (n + 1) * D c := by
        rw [D.leibniz, D.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
      refine ⟨u + z ^ (n + 1) * c, ?_, D c - b * c, ?_⟩
      · have hPow : z ^ (n + 1) ∈ M := by
          rw [pow_succ']
          exact M.mul_mem_right _ hz
        rw [show u + z ^ (n + 1) * c - 1 = (u - 1) + z ^ (n + 1) * c by ring]
        exact M.add_mem hu (M.mul_mem_right _ hPow)
      · rw [map_add, hδ, hc]
        calc
          _ = (D u - b * u) - z ^ n * a + z ^ (n + 1) * (D c - b * c) := by ring
          _ = _ := by rw [ha, sub_self, zero_add]
  obtain ⟨u, hu, c, hc⟩ := hApprox N
  have hUnit : IsUnit u := by
    by_contra hn
    have h : (1 : A) ∈ M := by
      rw [show (1 : A) = u - (u - 1) by ring]
      exact M.sub_mem (show u ∈ M from hn) hu
    exact h isUnit_one
  exact ⟨hUnit.unit, by rw [hUnit.unit_spec]; exact hu,
    by rw [hUnit.unit_spec]; exact ⟨c, hc⟩⟩

/-- A regular transverse field derivation admits unit solutions of its
    scalar rotation equation to any prescribed finite order. -/
theorem exists_unit_field_derivation_equation_mod_uniformizer
    {k A K : Type*} [Field k] [CharZero k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [IsLocalRing A]
    (f : A →ₐ[k] K) (hf : Function.Injective f) (D : Derivation k K K)
    (hRegular : ∀ a, D (f a) ∈ f.toRingHom.range)
    (z : A) (hz : z ∈ IsLocalRing.maximalIdeal A)
    (hD_z : ∃ d : Aˣ, D (f z) = f (d : A))
    (B : K) (hB : B ∈ f.toRingHom.range) (N : ℕ) :
    ∃ (u : Aˣ) (a : A), (u : A) - 1 ∈ IsLocalRing.maximalIdeal A ∧
      let s := f (u : A)
      let ε := (f z) ^ N * f a
      D s = (B + ε) * s ∧ D s⁻¹ = (-B - ε) * s⁻¹ := by
  let δ := regularDerivationRestrict f hf D hRegular
  have hδ (a : A) : f (δ a) = D (f a) := regularDerivationRestrict_apply f hf D hRegular a
  obtain ⟨d, hd⟩ := hD_z
  have hd_z : δ z = (d : A) := hf ((hδ z).trans hd)
  obtain ⟨b, hb⟩ := hB
  have hb' : f b = B := hb
  obtain ⟨u, hu, a, ha⟩ := exists_unit_derivation_equation_mod_uniformizer δ z hz
    (hd_z.symm ▸ d.isUnit) b N
  let s := f (u : A)
  let e := a * (↑(u⁻¹ : Aˣ) : A)
  let ε := (f z) ^ N * f e
  have hs : s ≠ 0 := (u.isUnit.map f).ne_zero
  have hError : D s - B * s = (f z) ^ N * f a := by
    simpa only [s, map_sub, map_mul, map_pow, hδ, hb'] using congrArg f ha
  have hInv : f (↑(u⁻¹ : Aˣ) : A) * s = 1 := by
    rw [show s = f (u : A) from rfl, ← map_mul, Units.inv_mul, map_one]
  have hε : ε * s = (f z) ^ N * f a := by
    change (f z) ^ N * f (a * (↑(u⁻¹ : Aˣ) : A)) * s = _
    rw [map_mul, mul_assoc, mul_assoc, hInv, mul_one]
  have hForwards : D s = (B + ε) * s := by
    linear_combination hError - hε
  refine ⟨u, e, hu, hForwards, ?_⟩
  change D s⁻¹ = (-B - ε) * s⁻¹
  rw [D.leibniz_inv, hForwards, smul_eq_mul]
  field_simp [hs]
  ring

end SaariVerification
