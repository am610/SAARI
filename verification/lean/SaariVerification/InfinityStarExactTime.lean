import SaariVerification.InfinityStarGaugeExclusion
import SaariVerification.InfinityAdjacentInertialForce

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem star_residue_derivation_of_tangency {k A : Type*}
    [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A) (z : A) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (hTangent : z ∣ D z) :
    ∃ d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a) := by
  apply exists_residue_derivation D
  intro a ha
  rw [hSpan, Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨b, rfl⟩ := ha
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (hTangent.mul_left _)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 21000000 in
/-- The regular-center tangent chart admits the exact rotation and time
extensions. The extensions retain the covariant force and all four
conserved quantities, so the horizontal exclusion applies. -/
theorem infinity_star_tangent_false_in_balanced_frame {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k F F) (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c b : A) (θ : F) (m n s : ℕ) (hm : 0 < m) (hs : 0 < s)
    (hD : ∀ a, f (D₀ a) = f z ^ m * D (f a)) (hDz : D₀ z = z * b) (hAngle : f c = f z ^ m * θ)
    (p q : Aˣ) (u e : Fin 3 → Aˣ) (x y : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (pivot : Fin 3)
    (hVar : ∃ i, d₀ (IsLocalRing.residue A (x i) / IsLocalRing.residue A (x pivot)) ≠ 0)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) (I J E U : k) :
    let Z := f z
    let X := Fin.cons (α := fun _ => F) (3 * f (p : A))
      (fun i => Z ^ (-(2 * (n : ℤ))) * f (x i) - f (p : A))
    let Y := Fin.cons (α := fun _ => F) (3 * f (q : A))
      (fun i => Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y i) - f (q : A))
    let P (a : F) := D a + θ * a
    let M (a : F) := D a + (-θ) * a
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 → W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * W i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * W i j ^ 3) →
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * M (Y i) - P (X i) * Y i)) = algebraMap k F J →
    (∑ i, P (X i) * M (Y i)) = algebraMap k F E →
    (∑ i, l i) + (∑ i, Z ^ n * f (e i : A)) = algebraMap k F U → False := by
  intro Z X Y P M l hOuter h01 h12 h20 hFX hFY hI hJ hE hU
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := Localization.AtPrime (polynomialResidueIdeal B)
  let F₁ := RatFunc F
  let F₂ := RatFunc F₁
  let j₁ := (algebraMap A[X] B).comp Polynomial.C
  let j₂ := (algebraMap B[X] L).comp Polynomial.C
  let j := j₂.comp j₁
  letI : IsScalarTower k F F₁ := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k F₁ F₂ := IsScalarTower.of_algebraMap_eq' rfl
  let i₁ : F →ₐ[k] F₁ := IsScalarTower.toAlgHom k F F₁
  let i₂ : F₁ →ₐ[k] F₂ := IsScalarTower.toAlgHom k F₁ F₂
  let i := i₂.comp i₁
  have hzf : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hD' (a : A) : f (D₀ a) = f z ^ (m : ℤ) * D (f a) := by simpa only [zpow_natCast] using hD a
  have hAngle' : f c = f z ^ (m : ℤ) * θ := by simpa only [zpow_natCast] using hAngle
  obtain ⟨f₁, D₁, E₁, R₁, hf₁, hMap₁, hScale₁, hE₁, hR₁, hGen₁⟩ :=
    exists_exact_tangent_rotation_with_generator f hf D₀ D hzf (m : ℤ) hD' θ c hAngle'
  have hLift₁ (a : A) : f₁ (j₁ a) = i₁ (f a) := hMap₁ a
  have hExtend₁ (a : F) : E₁ (i₁ a) = i₁ (D a) := hE₁ a
  have hScale (a : B) : f₁ (D₁ a) = i₁ (f z) ^ m * E₁ (f₁ a) := by
    simpa only [zpow_natCast] using hScale₁ a
  have hCoeff₁ (a : A) : D₁ (j₁ a) = j₁ (D₀ a) := by
    apply hf₁
    rw [hScale, hLift₁, hLift₁, hExtend₁, hD, map_mul, map_pow]
  obtain ⟨hDvr, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hDvr
  have hZ₁ : f₁ (j₁ z) ≠ 0 := (map_ne_zero_iff f₁ hf₁).mpr hz₁.ne_zero
  have hDz₁ : D₁ (j₁ z) = j₁ z * j₁ b := by rw [hCoeff₁, hDz, map_mul]
  obtain ⟨d₁, hd₁⟩ := star_residue_derivation_of_tangency D₁ (j₁ z) hz₁.maximalIdeal_eq ⟨j₁ b, hDz₁⟩
  have hCompat₁ (a : B) : f₁ (D₁ a) = f₁ (j₁ z) ^ m * E₁ (f₁ a) := by rw [hLift₁, hScale]
  obtain ⟨f₂, D₂, E₂, T, hf₂, hMap₂, hD₂, hE₂, hCoeff₂, hSpan, hDz₂, hGen₂, hT⟩ :=
    exists_horizontal_time_extension_with_generator f₁ hf₁ D₁ E₁ hZ₁ m hCompat₁ hz₁.maximalIdeal_eq (j₁ b) hDz₁
  let Z' := j z * (T : L)
  obtain ⟨d₂, hd₂⟩ := star_residue_derivation_of_tangency D₂ Z' hSpan (hDz₂.symm ▸ dvd_zero Z')
  have hLift₂ (a : B) : f₂ (j₂ a) = i₂ (f₁ a) := hMap₂ a
  have hExtend₂ (a : F₁) : E₂ (i₂ a) = i₂ (E₁ a) := hE₂ a
  have hLift (a : A) : f₂ (j a) = i (f a) := by change f₂ (j₂ (j₁ a)) = _; rw [hLift₂, hLift₁]; rfl
  have hExtend (a : F) : E₂ (i a) = i (D a) := by
    change E₂ (i₂ (i₁ a)) = i₂ (i₁ (D a))
    rw [hExtend₂, hExtend₁]
  let R := R₁.map j₂.toMonoidHom
  let r := f₂ (R : L)
  have hr : r ≠ 0 := (R.isUnit.map f₂).ne_zero
  have hr₂ : r = i₂ (f₁ (R₁ : B)) := hLift₂ _
  have hR : E₂ r = i θ * r := by rw [hr₂, hExtend₂, hR₁, map_mul]; rfl
  have hRinv : E₂ r⁻¹ = i (-θ) * r⁻¹ := by
    rw [E₂.leibniz_inv, hR, map_neg, smul_eq_mul]
    field_simp [hr]
    ring
  obtain ⟨_, _, _, hXg, hYg, hug, heg⟩ :=
    infinity_star_gauge_coordinate_transport j f₂.toRingHom T R z n s x y u e hx hy hSq
  let x' (a : Fin 3) := (↑(T ^ (2 * n) * R) : L) * j (x a)
  let y' (a : Fin 3) := (↑(T⁻¹ ^ (2 * (n + s)) * R⁻¹) : L) * j (y a)
  let p' := R * p.map j.toMonoidHom
  let q' := R⁻¹ * q.map j.toMonoidHom
  let u' (a : Fin 3) := T⁻¹ ^ s * (u a).map j.toMonoidHom
  let e' (a : Fin 3) := T⁻¹ ^ n * (e a).map j.toMonoidHom
  let X' := Fin.cons (α := fun _ => F₂) (3 * f₂ (p' : L))
    (fun a => f₂ Z' ^ (-(2 * (n : ℤ))) * f₂ (x' a) - f₂ (p' : L))
  let Y' := Fin.cons (α := fun _ => F₂) (3 * f₂ (q' : L))
    (fun a => f₂ Z' ^ (2 * ((n : ℤ) + (s : ℤ))) * f₂ (y' a) - f₂ (q' : L))
  let l' (a : Fin 3) := (f₂ Z' ^ s * f₂ (u' a : L))⁻¹
  have hZg : f₂ (T : L) * f₂ (j z) = f₂ Z' := by rw [show Z' = j z * (T : L) from rfl, map_mul, mul_comm]
  have hp' : f₂ (p' : L) = r * i (f (p : A)) := by
    change f₂ ((R : L) * j (p : A)) = _
    rw [map_mul, hLift]
  have hq' : f₂ (q' : L) = r⁻¹ * i (f (q : A)) := by
    change f₂ ((↑R⁻¹ : L) * j (q : A)) = _
    rw [map_mul, map_units_inv, hLift]
  have hX' (a : Fin 4) : X' a = r * i (X a) := by
    refine Fin.cases ?_ (fun a => ?_) a
    · change 3 * f₂ (p' : L) = r * i (3 * f (p : A))
      rw [hp', map_mul, map_ofNat, mul_left_comm]
    · have h := hXg a
      change (f₂ (T : L) * f₂ (j z)) ^ (-(2 * (n : ℤ))) * f₂ (x' a) =
        r * (f₂ (j z) ^ (-(2 * (n : ℤ))) * f₂ (j (x a))) at h
      rw [hZg, hLift, hLift] at h
      change f₂ Z' ^ (-(2 * (n : ℤ))) * f₂ (x' a) - f₂ (p' : L) =
        r * i (Z ^ (-(2 * (n : ℤ))) * f (x a) - f (p : A))
      rw [h, hp', map_sub, map_mul, map_zpow₀, mul_sub]
  have hY' (a : Fin 4) : Y' a = r⁻¹ * i (Y a) := by
    refine Fin.cases ?_ (fun a => ?_) a
    · change 3 * f₂ (q' : L) = r⁻¹ * i (3 * f (q : A))
      rw [hq', map_mul, map_ofNat, mul_left_comm]
    · have h := hYg a
      change (f₂ (T : L) * f₂ (j z)) ^ (2 * (n + s)) * f₂ (y' a) =
        r⁻¹ * (f₂ (j z) ^ (2 * (n + s)) * f₂ (j (y a))) at h
      rw [hZg, hLift, hLift] at h
      change f₂ Z' ^ (2 * ((n : ℤ) + (s : ℤ))) * f₂ (y' a) - f₂ (q' : L) =
        r⁻¹ * i (Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y a) - f (q : A))
      rw [show 2 * ((n : ℤ) + (s : ℤ)) = ((2 * (n + s) : ℕ) : ℤ) by push_cast; ring]
      simp only [zpow_natCast, h, hq', map_sub, map_mul, map_pow, mul_sub, Z]
  have hl' (a : Fin 3) : l' a = i (l a) := by
    have h := hug a
    change (f₂ (T : L) * f₂ (j z)) ^ s * f₂ (u' a : L) = f₂ (j z) ^ s * f₂ (j (u a : A)) at h
    change (f₂ Z' ^ s * f₂ (u' a : L))⁻¹ = i ((Z ^ s * f (u a : A))⁻¹)
    rw [hZg, hLift, hLift] at h
    rw [h, map_inv₀, map_mul, map_pow]
  have he' (a : Fin 3) : f₂ Z' ^ n * f₂ (e' a : L) = i (Z ^ n * f (e a : A)) := by
    have h := heg a
    change (f₂ (T : L) * f₂ (j z)) ^ n * f₂ (e' a : L) = f₂ (j z) ^ n * f₂ (j (e a : A)) at h
    rw [hZg, hLift, hLift] at h
    simpa only [map_mul, map_pow] using h
  have hV (v a : F₂) (ω x : F) (hva : v = a * i x) (ha : E₂ a = i ω * a) :
      E₂ v = a * i (D x + ω * x) := by
    rw [hva, E₂.leibniz, smul_eq_mul, smul_eq_mul, ha, hExtend, map_add, map_mul]
    ring
  have hVX (a : Fin 4) : E₂ (X' a) = r * i (P (X a)) := hV _ _ _ _ (hX' a) hR
  have hVY (a : Fin 4) : E₂ (Y' a) = r⁻¹ * i (M (Y a)) := hV _ _ _ _ (hY' a) hRinv
  have hProd (v w : F) : (r * i v) * (r⁻¹ * i w) = i (v * w) := by
    rw [map_mul, mul_mul_mul_comm, mul_inv_cancel₀ hr, one_mul]
  refine infinity_star_false_from_exact_gauges (B₀ := B₀) D₀ d₀ hd₀ hDim hz b m n s hm hs
    p q u e x y hx hy hSq pivot hVar D₁ d₁ D₂ d₂ R₁ T f₂ E₂ (fun a b => i (W a b))
    hd₁ hCoeff₁ hd₂ hGen₁ hGen₂ hCoeff₂ hT hf₂ hDz₂ hD₂
    (fun a b => congrArg i (hSym a b)) (fun a => (congrArg i (hOuter a)).trans (he' a).symm)
    ((congrArg i h01).trans (hl' 0).symm) ((congrArg i h12).trans (hl' 1).symm)
    ((congrArg i h20).trans (hl' 2).symm) ?_ ?_ I J E U ?_ ?_ ?_ ?_
  · intro a
    change E₂ (E₂ (X' a)) = ∑ b, (X' b - X' a) * i (W a b) ^ 3
    simp only [hX']
    exact infinity_adjacent_inertial_circular_dynamics D E₂ i hExtend θ r hR X W hFX a
  · intro a
    change E₂ (E₂ (Y' a)) = ∑ b, (Y' b - Y' a) * i (W a b) ^ 3
    simp only [hY']
    exact infinity_adjacent_inertial_circular_dynamics D E₂ i hExtend (-θ) r⁻¹ hRinv Y W hFY a
  · change (∑ a, X' a * Y' a) = algebraMap k F₂ I
    simp only [hX', hY', hProd, ← map_sum, hI, i.commutes]
  · change (∑ a, (X' a * E₂ (Y' a) - E₂ (X' a) * Y' a)) = algebraMap k F₂ J
    simp only [hVX, hVY]
    simp only [hX', hY', hProd, ← map_sub, ← map_sum, hJ, i.commutes]
  · change (∑ a, E₂ (X' a) * E₂ (Y' a)) = algebraMap k F₂ E
    simp only [hVX, hVY, hProd]
    rw [← map_sum i, hE, i.commutes]
  · change (∑ a, l' a) + (∑ a, f₂ Z' ^ n * f₂ (e' a : L)) = algebraMap k F₂ U
    simp only [hl', he']
    rw [← map_sum i, ← map_sum i, ← map_add, hU, i.commutes]

end SaariVerification
