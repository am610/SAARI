import SaariVerification.FiniteAttachedTriangleScaledForces

/-!
When the attachment has maximal length order, it contributes the
same nonzero leading force to the first two small relative coordinates.
-/

namespace SaariVerification

/-- The two incident small minus coordinates have the same leading
relative force when the attachment has maximal order. -/
theorem attached_triangle_scaled_minus_residues {A : Type*}
    [CommRing A] [IsLocalRing A]
    {z : A} (hz : IsLocalRing.residue A z = 0)
    (s : ℕ) (hs : 0 < s) (n : Fin 4 → ℕ) (hAttach : n 3 = s) (u : Fin 4 → Aˣ)
    (y ext : Fin 3 → A) (hy₀ : IsLocalRing.residue A (y 0) = 0)
    (hy₁ : IsLocalRing.residue A (y 1) = 0) :
    let ρ := IsLocalRing.residue A
    let v := attachedTriangleScaledWeight z s n u
    ∀ i : Fin 2, ρ (attachedTriangleRelativeForce y v i.castSucc + z ^ (3 * s) * ext i.castSucc) =
      -ρ (y 2) * (ρ (u 3 : A))⁻¹ ^ 3 := by
  intro ρ v i
  have hY₀ : ρ (y 0) = 0 := hy₀
  have hY₁ : ρ (y 1) = 0 := hy₁
  have hV : ρ (v 3) = (ρ (u 3 : A))⁻¹ ^ 3 := by
    have h := residue_attached_triangle_scaled_weight hz s n u 3 hAttach.le
    simpa only [hAttach, if_pos rfl] using h
  have hExt (j : Fin 3) : ρ (z ^ (3 * s) * ext j) = 0 := by
    rw [map_mul, map_pow, hz, zero_pow (by omega), zero_mul]
  fin_cases i
  · change ρ (-2 * y 0 * v 0 - y 1 * v 1 + (y 1 - y 0) * v 2 - y 2 * v 3 +
      z ^ (3 * s) * ext 0) = _
    simp only [map_add, hExt, map_sub, map_mul, map_neg, hY₀, hY₁,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_zero, hV, neg_mul]
  · change ρ (-y 0 * v 0 - 2 * y 1 * v 1 + (y 0 - y 1) * v 2 - y 2 * v 3 +
      z ^ (3 * s) * ext 1) = _
    simp only [map_add, hExt, map_sub, map_mul, map_neg, hY₀, hY₁,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_zero, hV, neg_mul]

set_option maxHeartbeats 6500000 in
/-- The maximal attachment bounds physical time using each incident
triangle edge. All undivided large coordinates are affine, and the
small minus coordinates are affine precisely above the forced order. -/
theorem finite_attached_triangle_maximal_attachment_residues {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (hMax : ∀ i, n i ≤ s) (hAttach : n 3 = s)
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (a : Fin 2 → A)
    (ha : ∀ i, y i.castSucc = z ^ (2 * n i.castSucc) * a i) :
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    let w := ρ (y 2)
    w ≠ 0 →
    (∀ i : Fin 2, 3 * s + 2 * n i.castSucc ≤ 2 * m) ∧
    (∀ i, d (d (ρ (x i))) = 0 ∧ d (d (ρ (y i))) = 0) ∧
    ∀ i : Fin 2, d (d (ρ (a i))) =
      if 2 * m = 3 * s + 2 * n i.castSucc then -w * (ρ (u 3 : A))⁻¹ ^ 3 else 0 := by
  intro r hX hY ρ w hw
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A :=
    hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hy (i : Fin 2) : ρ (y i.castSucc) = 0 := by
    rw [ha i, map_mul, map_pow, hzR, zero_pow (by have := hn i.castSucc; omega), zero_mul]
  let v := attachedTriangleScaledWeight z s n u
  let force (b ext : Fin 3 → A) (i : Fin 3) :=
    attachedTriangleRelativeForce b v i + z ^ (3 * s) * ext i
  have hForceX := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u x extX hX
  have hForceY := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u y extY hY
  have hRes (i : Fin 2) : ρ (force y extY i.castSucc) = -w * (ρ (u 3 : A))⁻¹ ^ 3 :=
    attached_triangle_scaled_minus_residues hzR s hs n hAttach u y extY (hy 0) (hy 1) i
  have hSmall (i : Fin 2) : f (force y extY i.castSucc) =
      f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * n i.castSucc) * f (a i))) := by
    have he := hForceY i.castSucc
    rwa [ha i, map_mul, map_pow] at he
  have hβ : ρ (u 3 : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u 3).isUnit
  have hLe (i : Fin 2) : 3 * s + 2 * n i.castSucc ≤ 2 * m := by
    have he := horizontal_scaled_acceleration_le_of_residue_ne_zero f hf Dtime D hzF hzR hDz m hD
      (a i) (force y extY i.castSucc) (2 * n i.castSucc) (3 * s) (hSmall i)
      ((hRes i).trans_ne (mul_ne_zero (neg_ne_zero.mpr hw) (pow_ne_zero _ (inv_ne_zero hβ))))
    omega
  have hStrict : 3 * s < 2 * m := by
    have h0 := hLe 0
    have hn0 := hn (0 : Fin 2).castSucc
    omega
  have hAffine (b c : A) (he : f c = f z ^ (3 * s) * Dtime (Dtime (f b))) :
      d (d (ρ b)) = 0 :=
    horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      b c 0 (3 * s) (by omega) (by simpa only [pow_zero, one_mul] using he)
  refine ⟨hLe, fun i => ⟨hAffine _ _ (hForceX i), hAffine _ _ (hForceY i)⟩, ?_⟩
  intro i
  by_cases he : 2 * m = 3 * s + 2 * n i.castSucc
  · rw [if_pos he]
    have hCoeff := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (a i) (force y extY i.castSucc) (2 * n i.castSucc) (3 * s) 0 (by omega) (hSmall i)
    rw [hd, hd, hCoeff, pow_zero, one_mul, hRes]
  · rw [if_neg he]
    have hi := hLe i
    exact horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
      (a i) (force y extY i.castSucc) (2 * n i.castSucc) (3 * s) (by omega) (hSmall i)

end SaariVerification
