import SaariVerification.AdjacentTransverseBalance

/-!
The first-order equations of a four-body transverse frame give the
inconsistent adjacent force balance when the two small components vanish.
-/
namespace SaariVerification

set_option maxHeartbeats 2100000 in
/-- Two opposite-type adjacent zeros cannot occur in the transverse
    circular equations of four equal masses. -/
theorem transverse_adjacent_positions_false {k A K : Type*}
    [Field k] [CharZero k] [Field K] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Algebra k K] (f : A →ₐ[k] K) (hf : Function.Injective f)
    (D : Derivation k K K) (d : Derivation k A A) (hD : ∀ a, f (d a) = D (f a))
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hd : IsUnit (d z))
    (m n : ℕ) (hn : n ≠ 0) (u v : Aˣ) (x y : Fin 4 → A) (V W : Fin 4 → K)
    (w : Fin 4 → Fin 4 → K) (εx εy : A)
    (h01 : w 0 1 = (f z ^ n * f (u : A))⁻¹) (h02 : w 0 2 = (f z ^ n * f (v : A))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hExterior : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      w a b ∈ f.toRingHom.range) :
    let ρ := IsLocalRing.residue A
    let Z := f z
    let F (p : Fin 4 → A) (a : Fin 4) := ∑ c, (f (p c) - f (p a)) * w a c ^ 3
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 → ρ (v : A) = -ρ (u : A) →
    f (x 1 - x 0) * f (y 1 - y 0) = (Z ^ n * f (u : A)) ^ 2 →
    f (x 2 - x 0) * f (y 2 - y 0) = (Z ^ n * f (v : A)) ^ 2 →
    (∀ a, D (f (x a)) = Z ^ m * V a + f εx * f (x a)) →
    (∀ a, D (f (y a)) = Z ^ m * W a + f εy * f (y a)) →
    (∀ a, D (V a) = Z ^ m * F x a + f εx * V a) →
    (∀ a, D (W a) = Z ^ m * F y a + f εy * W a) → False := by
  intro ρ Z F hh hl hOpp hSq₀ hSq₁ hKx hKy hAx hAy
  let h := x 1 - x 0
  let l := y 2 - y 0
  have hSmall (s a : A) (u : Aˣ) (ha : ρ a ≠ 0)
      (hSq : f a * f s = (Z ^ n * f (u : A)) ^ 2) :
      ∃ t : A, f s = Z ^ (2 * n) * f t ∧ a * t = (u : A) ^ 2 := by
    have hu : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ha
    let t := (↑hu.unit⁻¹ : A) * (u : A) ^ 2
    have ht : a * t = (u : A) ^ 2 := by
      have hv : a * (↑hu.unit⁻¹ : A) = 1 :=
        (congrArg (fun a : A => a * (↑hu.unit⁻¹ : A)) hu.unit_spec.symm).trans (Units.mul_inv _)
      rw [show t = (↑hu.unit⁻¹ : A) * (u : A) ^ 2 from rfl, ← mul_assoc, hv, one_mul]
    refine ⟨t, mul_left_cancel₀ (hu.map f).ne_zero ?_, ht⟩
    rw [hSq, mul_left_comm, ← map_mul, ht, map_pow, mul_pow, Nat.mul_comm 2 n, pow_mul]
  obtain ⟨a, ha, haSq⟩ := hSmall (y 1 - y 0) h u hh hSq₀
  obtain ⟨b, hb, hbSq⟩ := hSmall (x 2 - x 0) l v hl (by rw [mul_comm]; exact hSq₁)
  let T := f.toRingHom.range
  have hTerm (p : Fin 4 → A) (a b i j : Fin 4) (hw : w i j ∈ T) :
      (f (p a) - f (p b)) * w i j ^ 3 ∈ T :=
    T.mul_mem ⟨p a - p b, map_sub f _ _⟩ (T.pow_mem hw 3)
  obtain ⟨e₁, he₁⟩ := T.sub_mem (T.add_mem
    (hTerm y 2 1 1 2 (hExterior 1 2 (by decide))) (hTerm y 3 1 1 3 (hExterior 1 3 (by decide))))
    (hTerm y 3 0 0 3 (hExterior 0 3 (by decide)))
  obtain ⟨e₂, he₂⟩ := T.sub_mem (T.add_mem
    (hTerm x 1 2 2 1 (hExterior 2 1 (by decide))) (hTerm x 3 2 2 3 (hExterior 2 3 (by decide))))
    (hTerm x 3 0 0 3 (hExterior 0 3 (by decide)))
  have he₁' : f e₁ = (f (y 2) - f (y 1)) * w 1 2 ^ 3 +
      (f (y 3) - f (y 1)) * w 1 3 ^ 3 - (f (y 3) - f (y 0)) * w 0 3 ^ 3 := he₁
  have he₂' : f e₂ = (f (x 1) - f (x 2)) * w 2 1 ^ 3 +
      (f (x 3) - f (x 2)) * w 2 3 ^ 3 - (f (x 3) - f (x 0)) * w 0 3 ^ 3 := he₂
  have hSplit₁ : F y 1 - F y 0 =
      -2 * (Z ^ (2 * n) * f a) / (Z ^ n * f (u : A)) ^ 3 -
        f l / (Z ^ n * f (v : A)) ^ 3 + f e₁ := by
    rw [he₁', ← ha]
    have el : f l = f (y 2) - f (y 0) := map_sub f _ _
    simp only [F, Fin.sum_univ_four, h10, h01, h02, map_sub, el, div_eq_mul_inv, inv_pow]
    ring
  have hSplit₂ : F x 2 - F x 0 =
      -2 * (Z ^ (2 * n) * f b) / (Z ^ n * f (v : A)) ^ 3 -
        f h / (Z ^ n * f (u : A)) ^ 3 + f e₂ := by
    rw [he₂', ← hb]
    have eh : f h = f (x 1) - f (x 0) := map_sub f _ _
    simp only [F, Fin.sum_univ_four, h20, h01, h02, map_sub, eh, div_eq_mul_inv, inv_pow]
    ring
  refine transverse_adjacent_circular_force_false f hf D d hD hz hzM hd m n hn
    u v h l a b e₁ e₂ εy εx (W 1 - W 0) (V 2 - V 0) hh hl hOpp haSq hbSq ?_ ?_ ?_ ?_
  · rw [← ha, map_sub f, map_sub D, hKy, hKy]; ring
  · rw [← hSplit₁, map_sub D, hAy, hAy]; ring
  · rw [← hb, map_sub f, map_sub D, hKx, hKx]; ring
  · rw [← hSplit₂, map_sub D, hAx, hAx]; ring

end SaariVerification
