import SaariVerification.InfinityStarGaugeTransport
import SaariVerification.InfinityStarLocalGauge
import SaariVerification.InfinityStarHorizontalExclusion
import SaariVerification.FiniteGaugeAffineModel

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 275000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 13000000 in
/-- A centered tangent star is excluded in the exact local rotation and time
extensions once the inertial equations and conserved quantities are transported. -/
theorem infinity_star_false_from_exact_gauges {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (b : A) (m n s : ℕ) (hm : 0 < m) (hs : 0 < s)
    (p q : Aˣ) (u e : Fin 3 → Aˣ) (x y : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (pivot : Fin 3)
    (hVar : ∃ i, d₀ (IsLocalRing.residue A (x i) / IsLocalRing.residue A (x pivot)) ≠ 0) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let j := j₂.comp j₁
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    ∀ (D₁ : Derivation k B B) (d₁ : Derivation k (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField B))
      (D₂ : Derivation k L L) (d₂ : Derivation k (IsLocalRing.ResidueField L) (IsLocalRing.ResidueField L))
      (R₁ : Bˣ) (T : Lˣ) (f : L →ₐ[k] F) (D : Derivation k F F) (W : Fin 4 → Fin 4 → F),
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) →
    (R₁ : B) = algebraMap A[X] B X → (T : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (T : L) ^ m * j₂ (D₁ a)) →
    D₂ (T : L) = -((T : L) ^ m * (j b * (T : L))) →
    let Z := j z * (T : L)
    let R := R₁.map j₂.toMonoidHom
    let α := T ^ (2 * n) * R
    let β := T⁻¹ ^ (2 * (n + s)) * R⁻¹
    let x' (i : Fin 3) := (α : L) * j (x i)
    let y' (i : Fin 3) := (β : L) * j (y i)
    let p' := R * p.map j.toMonoidHom
    let q' := R⁻¹ * q.map j.toMonoidHom
    let u' (i : Fin 3) := T⁻¹ ^ s * (u i).map j.toMonoidHom
    let e' (i : Fin 3) := T⁻¹ ^ n * (e i).map j.toMonoidHom
    let X' := Fin.cons (α := fun _ => F) (3 * f (p' : L))
      (fun i => f Z ^ (-(2 * (n : ℤ))) * f (x' i) - f (p' : L))
    let Y' := Fin.cons (α := fun _ => F) (3 * f (q' : L))
      (fun i => f Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y' i) - f (q' : L))
    let l (i : Fin 3) := (f Z ^ s * f (u' i : L))⁻¹
    Function.Injective f → D₂ Z = 0 → (∀ a, f (D₂ a) = f Z ^ m * D (f a)) →
    (∀ i j, W i j = W j i) → (∀ i : Fin 3, W 0 i.succ = f Z ^ n * f (e' i : L)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 → W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, D (D (X' i)) = ∑ j, (X' j - X' i) * W i j ^ 3) →
    (∀ i, D (D (Y' i)) = ∑ j, (Y' j - Y' i) * W i j ^ 3) →
    ∀ (I J E U : k),
    (∑ i, X' i * Y' i) = algebraMap k F I →
    (∑ i, (X' i * D (Y' i) - D (X' i) * Y' i)) = algebraMap k F J →
    (∑ i, D (X' i) * D (Y' i)) = algebraMap k F E →
    (∑ i, l i) + (∑ i, f Z ^ n * f (e' i : L)) = algebraMap k F U → False := by
  intro B L j₁ j₂ j ρ₁ ρ₂ D₁ d₁ D₂ d₂ R₁ T f D W hd₁ hD₁ hd₂ hR hT hD₂ hLog
    Z R α β x' y' p' q' u' e' X' Y' l hf hZ hD hSym hOuter h01 h12 h20 hFX hFY I J E U hI hJ hE hU
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  obtain ⟨hL, hz₂⟩ := local_polynomial_discreteValuationRing hz₁
  letI : IsDiscreteValuationRing L := hL
  have hz' : Irreducible Z := (irreducible_mul_isUnit T.isUnit).mpr hz₂
  have hNZ : f Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz'.ne_zero
  have hRZ : ρ₂ Z = 0 := (IsLocalRing.residue_eq_zero_iff Z).mpr
    (hz'.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self Z)
  obtain ⟨M, hFinite, hFrac⟩ := local_polynomial_two_residue_has_affine_model (k := k) (A := A) (B₀ := B₀)
  letI : Algebra.FiniteType k M := hFinite
  letI : IsFractionRing M (IsLocalRing.ResidueField L) := hFrac
  obtain ⟨hx', hy', hSq', _⟩ := infinity_star_gauge_coordinate_transport j f.toRingHom T R z n s x y u e hx hy hSq
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  let ι := i₂.comp i₁
  let r := i₂ (ρ₁ (algebraMap A[X] B X))
  let v := ρ₂ (T : L)
  have hRR : ρ₂ (R : L) = r := by
    change i₂ (ρ₁ (R₁ : B)) = _
    rw [hR]
  have hv : v ≠ 0 := (T.map ρ₂.toMonoidHom).ne_zero
  have hxR (i : Fin 3) : ρ₂ (x' i) = v ^ (2 * n) * (r * ι (IsLocalRing.residue A (x i))) := by
    simp only [x', α, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hRR]
    change v ^ (2 * n) * r * ι (IsLocalRing.residue A (x i)) = _
    rw [mul_assoc]
  have hyR (i : Fin 3) : ρ₂ (y' i) = v ^ (-(2 * ((n : ℤ) + (s : ℤ)))) *
      (r⁻¹ * ι (IsLocalRing.residue A (y i))) := by
    simp only [y', β, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv, hRR]
    change v⁻¹ ^ (2 * (n + s)) * r⁻¹ * ι (IsLocalRing.residue A (y i)) = _
    rw [mul_assoc, inv_pow, show 2 * ((n : ℤ) + (s : ℤ)) = ((2 * (n + s) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  obtain ⟨i, hi⟩ := hVar
  let t₀ := IsLocalRing.residue A (x i) / IsLocalRing.residue A (x pivot)
  have hVar' : ∃ j, d₂ (ρ₂ (x' j) / ρ₂ (x' pivot)) ≠ 0 := by
    refine ⟨i, ?_⟩
    have hr : r ≠ 0 := hRR ▸ (R.map ρ₂.toMonoidHom).ne_zero
    have he : ρ₂ (x' i) / ρ₂ (x' pivot) = ι t₀ := by
      rw [hxR, hxR, ← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hv) hr)]
      exact (map_div₀ ι _ _).symm
    have hFirst := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun a => (hD₁ a).trans (one_mul _).symm) t₀
    change d₁ (i₁ t₀) = ρ₁ 1 * i₁ (d₀ t₀) at hFirst
    simp only [map_one, one_mul] at hFirst
    have hSecond := local_polynomial_residue_derivation_compatible D₁ d₁ hd₁ D₂ d₂ ((T : L) ^ m)
      hd₂ hD₂ (i₁ t₀)
    change d₂ (i₂ (i₁ t₀)) = ρ₂ ((T : L) ^ m) * i₂ (d₁ (i₁ t₀)) at hSecond
    rw [he]
    change d₂ (i₂ (i₁ t₀)) ≠ 0
    rw [hSecond, hFirst, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hv) (map_ne_zero_iff ι ι.injective |>.mpr hi)
  have hCurve (_ : 3 * s ≤ 2 * m) (hCenter : d₂ (ρ₂ (p' : L)) = 0)
      (hPot : (∑ j, (ρ₂ (u' j : L))⁻¹) = 0)
      (hMotion : ((∀ j, d₂ (d₂ (ρ₂ (x' j))) = 0) ∧ (∀ j, d₂ (d₂ (ρ₂ (y' j))) = 0)) ∨
        (2 * m = 3 * s ∧ (∑ j, d₂ (ρ₂ (x' j)) * d₂ (ρ₂ (y' j))) = 0 ∧
          (∀ j, d₂ (d₂ (ρ₂ (x' j))) = triangleNewtonForce (fun l => ρ₂ (u' l : L)) (ρ₂ ∘ x') j) ∧
          (∀ j, d₂ (d₂ (ρ₂ (y' j))) = triangleNewtonForce (fun l => ρ₂ (u' l : L)) (ρ₂ ∘ y') j))) :
      Algebra.trdeg (derivationConstantSubfield d₂) (IsLocalRing.ResidueField L) ≤ 1 := by
    have hC : ρ₂ (p' : L) = r * ι (IsLocalRing.residue A (p : A)) := by
      simp only [p', Units.val_mul, Units.coe_map, MonoidHom.coe_coe, map_mul, hRR]
      rfl
    rw [hC] at hCenter
    exact infinity_star_local_gauged_residue_trdeg_le_one D₀ d₀ hd₀ t₀ hi hDim
      D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ T (j₁ b) m n s hm hs hT hD₂ hLog
      ⟨IsLocalRing.residue A b, rfl⟩ (IsLocalRing.residue A (p : A))
      (IsLocalRing.residue A ∘ x) (IsLocalRing.residue A ∘ y) (fun j => ρ₂ (u' j : L))
      (ρ₂ ∘ x') (ρ₂ ∘ y') (p.map (IsLocalRing.residue A).toMonoidHom).ne_zero
      (fun j => ((u' j).map ρ₂.toMonoidHom).ne_zero) hCenter
      (fun j => by
        change ρ₂ (x' j) = v ^ (2 * (n : ℤ)) * (r * ι (IsLocalRing.residue A (x j)))
        rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        exact hxR j) hyR
      (by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ₂ hx')
      (by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ₂ hy')
      (fun j => by simpa only [map_pow, map_triangle_edge_product] using congrArg ρ₂ (hSq' j))
      hPot pivot hVar' hMotion
  exact infinity_star_horizontal_newton_false (B := M) f hf D D₂ d₂ hd₂ hNZ hRZ hZ m n s hs hD
    u' e' x' y' p' q' hx' hy' hSq' W hSym I J E U pivot hVar' hCurve
    hOuter h01 h12 h20 hFX hFY hI hJ hE hU

end SaariVerification
