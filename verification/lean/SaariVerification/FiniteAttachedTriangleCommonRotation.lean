import SaariVerification.FiniteAttachedTriangleHorizontal
import SaariVerification.FiniteAlternatingPathGaugeDimension
import SaariVerification.HorizontalTimeExtension
import SaariVerification.FiniteGaugeAffineModel

/-!
An attached triangle has a horizontal
residue chart after exact local rotation.
-/

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem residue_derivation_at_tangent_attached_generator {k A : Type*}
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

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 12500000 in
/-- An attached triangle is impossible after exact
local rotation and passage to a horizontal residue chart. -/
theorem finite_attached_triangle_false_after_exact_rotation {k A B₀ H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field H] [Algebra k H]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (hTangent : D₀ z = z * c)
    (m s : ℕ) (hs : 0 < s)
    (n : Fin 4 → ℕ) (hPos : ∀ i, 0 < n i) (hMaxOrder : ∀ i, n i ≤ s)
    (hTopOrder : ∃ i, n i = s) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let ρ₁ := IsLocalRing.residue B
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let R := algebraMap A[X] B Polynomial.X
    ∀ (D₁ : Derivation k B B) (Dtime : Derivation k H H) (f : B →ₐ[k] H),
    Function.Injective f → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, f (D₁ a) = f (j₁ z) ^ m * Dtime (f a)) →
    ∀ (w₀ p₀ : A) (X Y : Fin 4 → B) (u₀ : Fin 4 → Aˣ) (e₀ : Fin 2 → Aˣ) (W : Fin 4 → Fin 4 → H),
    let x := attachedTriangleDifferences X
    let y := attachedTriangleDifferences Y
    let r (i : Fin 4) := j₁ (z ^ (n i) * (u₀ i : A))
    let e (i : Fin 2) := (e₀ i).map j₁.toMonoidHom
    ρ₁ R * ρ₁ (y 2) = ρ₁ (j₁ w₀) → ρ₁ (x 0) = ρ₁ R * ρ₁ (j₁ p₀) →
    IsLocalRing.residue A w₀ ≠ 0 → (∑ i, X i) = 0 →
    (e 0 : B) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : B) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    (∀ i l, W i l = W l i) →
    W 0 2 = (f (e 0 : B))⁻¹ → W 0 3 = (f (e 1 : B))⁻¹ →
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ → W 0 1 = (f (r 3))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ l, (f (X l) - f (X i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ l, (f (Y l) - f (Y i)) * W i l ^ 3) →
    ∀ (I U : k), I ≠ 0 → (∑ i, X i * Y i) = algebraMap k B I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : B))⁻¹) = algebraMap k H U →
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 → r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) →
    r 3 ^ 2 = y 2 * x 2 →
    ρ₁ (X 0) = ρ₁ (X 1) → ρ₁ (Y 1) = ρ₁ (Y 2) → ρ₁ (Y 1) = ρ₁ (Y 3) →
    ρ₁ (x 0) ≠ 0 → ρ₁ (x 1) ≠ 0 → ρ₁ (y 2) ≠ 0 →
    (∃ i, d₀ (IsLocalRing.residue A (e₀ i : A)) ≠ 0) →
    False := by
  intro B ρ₁ j₁ R D₁ Dtime f hf hD₁ hD w₀ p₀ X Y u₀ e₀ W x y r e hw₀ hp₀ hw hX
    hE₀ hE₁ hSym h02 h03 h12 h13 h23 h01 hForceX hForceY I U hI hInertia hPotential
    hSq₀ hSq₁ hSq₂ hSq₃ hX₀ hY₂ hY₃ hp hq hw' hVar
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  have hzF : f (j₁ z) ≠ 0 := (map_ne_zero_iff f hf).mpr hz₁.ne_zero
  have hzD : D₁ (j₁ z) = j₁ z * j₁ c := by rw [hD₁, hTangent, map_mul]
  obtain ⟨d₁, hd₁⟩ := residue_derivation_at_tangent_attached_generator D₁ (j₁ z)
    hz₁.maximalIdeal_eq ⟨j₁ c, hzD⟩
  obtain ⟨g, D₂, E, speed, hg, hgMap, hScale, hE, hD₂, hMax, hZ, hUnit, _⟩ :=
    exists_horizontal_time_extension_with_generator f hf D₁ Dtime hzF m hD
      hz₁.maximalIdeal_eq (j₁ c) hzD
  let L := Localization.AtPrime (polynomialResidueIdeal B)
  let j₂ := (algebraMap B[X] L).comp Polynomial.C
  let ρ₂ := IsLocalRing.residue L
  let b := algebraMap H (RatFunc H)
  let Z := j₂ (j₁ z) * (speed : L)
  obtain ⟨hL, hz₂⟩ := local_polynomial_discreteValuationRing hz₁
  letI : IsDiscreteValuationRing L := hL
  have hUniformizer : Irreducible Z := (irreducible_mul_isUnit speed.isUnit).mpr hz₂
  obtain ⟨d₂, hd₂⟩ := residue_derivation_at_tangent_attached_generator D₂ Z hMax (hZ.symm ▸ dvd_zero Z)
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  let ι := i₂.comp i₁
  let X' := j₂ ∘ X
  let Y' := j₂ ∘ Y
  let x' := attachedTriangleDifferences X'
  let y' := attachedTriangleDifferences Y'
  let e' (i : Fin 2) := (e i).map j₂.toMonoidHom
  let u (i : Fin 4) := (u₀ i).map (j₂.comp j₁).toMonoidHom * speed⁻¹ ^ (n i)
  let W' (i l : Fin 4) := b (W i l)
  have hu (i : Fin 4) : Z ^ (n i) * (u i : L) = j₂ (r i) := by
    change (j₂ (j₁ z) * (speed : L)) ^ (n i) * (j₂ (j₁ (u₀ i : A)) * ((↑speed⁻¹ : L) ^ (n i))) =
      j₂ (j₁ (z ^ (n i) * (u₀ i : A)))
    simp only [map_pow, map_mul]
    calc
      _ = (j₂ (j₁ z) ^ (n i) * j₂ (j₁ (u₀ i : A))) * ((speed : L) * ↑speed⁻¹) ^ (n i) := by
        rw [mul_pow, mul_pow]
        ring
      _ = _ := by simp
  have hx' (i : Fin 3) : x' i = j₂ (x i) := by
    fin_cases i <;> exact (map_sub j₂ _ _).symm
  have hy' (i : Fin 3) : y' i = j₂ (y i) := by
    fin_cases i <;> exact (map_sub j₂ _ _).symm
  have hMap (a : B) : g (j₂ a) = b (f a) := hgMap a
  have hDeriv (a : H) : E (b a) = b (Dtime a) := hE a
  have hLift (a : B) : ρ₂ (j₂ a) = i₂ (ρ₁ a) := rfl
  have hEntry (i l : Fin 4) (a : B) (he : W i l = (f a)⁻¹) : W' i l = (g (j₂ a))⁻¹ := by
    rw [hMap]
    simpa only [W', map_inv₀] using congrArg b he
  have hForce' (v : Fin 4 → B)
      (he : ∀ i, Dtime (Dtime (f (v i))) = ∑ l, (f (v l) - f (v i)) * W i l ^ 3) (i : Fin 4) :
      E (E (g (j₂ (v i)))) = ∑ l, (g (j₂ (v l)) - g (j₂ (v i))) * W' i l ^ 3 := by
    simp only [hMap, hDeriv]
    simpa only [W', map_sum, map_mul, map_pow, map_sub] using congrArg b (he i)
  obtain ⟨i, hi⟩ := hVar
  let t := IsLocalRing.residue A (e₀ i : A)
  have ht : d₀ t ≠ 0 := hi
  have hVar' : ∃ l, d₂ (ρ₂ (e' l : L)) ≠ 0 := by
    refine ⟨i, ?_⟩
    have hFirst := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun a => (hD₁ a).trans (one_mul _).symm) t
    change d₁ (i₁ t) = ρ₁ 1 * i₁ (d₀ t) at hFirst
    simp only [map_one, one_mul] at hFirst
    have hSecond := local_polynomial_residue_derivation_compatible D₁ d₁ hd₁ D₂ d₂ ((speed : L) ^ m)
      hd₂ hD₂ (i₁ t)
    change d₂ (i₂ (i₁ t)) = ρ₂ ((speed : L) ^ m) * i₂ (d₁ (i₁ t)) at hSecond
    change d₂ (i₂ (i₁ t)) ≠ 0
    rw [hSecond, hFirst]
    exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (speed.isUnit.pow m))
      ((map_ne_zero_iff ι ι.injective).mpr ht)
  have hx₀ : ∑ i, X' i = 0 := by
    change ∑ i, j₂ (X i) = 0
    rw [← map_sum j₂, hX, map_zero]
  have hInertia' : ∑ i, X' i * Y' i = algebraMap k L I := by
    simpa only [X', Y', Function.comp_apply, map_sum, map_mul] using congrArg j₂ hInertia
  have hPotential' : (∑ i, (g (Z ^ (n i) * (u i : L)))⁻¹) + (∑ i, (g (e' i : L))⁻¹) =
        algebraMap k (RatFunc H) U := by
    have hExteriorVal (i : Fin 2) : g (e' i : L) = b (f (e i : B)) := hMap (e i : B)
    simp only [hu, hMap, hExteriorVal]
    simpa only [map_add, map_sum, map_inv₀] using congrArg b hPotential
  have hSq₀' : (Z ^ (n 0) * (u 0 : L)) ^ 2 = x' 0 * y' 0 := by
    rw [hu, hx', hy', ← map_pow, hSq₀, map_mul]
  have hSq₁' : (Z ^ (n 1) * (u 1 : L)) ^ 2 = x' 1 * y' 1 := by
    rw [hu, hx', hy', ← map_pow, hSq₁, map_mul]
  have hSq₂' : (Z ^ (n 2) * (u 2 : L)) ^ 2 = (x' 1 - x' 0) * (y' 1 - y' 0) := by
    rw [hu, hx', hx', hy', hy', ← map_sub, ← map_sub, ← map_pow, hSq₂, map_mul]
  have hSq₃' : (Z ^ (n 3) * (u 3 : L)) ^ 2 = y' 2 * x' 2 := by
    rw [hu, hx', hy', ← map_pow, hSq₃, map_mul]
  have hE₀' : (e' 0 : L) ^ 2 = (X' 0 - X' 2) * (Y' 0 - Y' 2) := by
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ hE₀
  have hE₁' : (e' 1 : L) ^ 2 = (X' 0 - X' 3) * (Y' 0 - Y' 3) := by
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ hE₁
  have hP : ρ₂ (x' 0) ≠ 0 := by rw [hx', hLift]; exact (map_ne_zero_iff i₂ i₂.injective).mpr hp
  have hQ : ρ₂ (x' 1) ≠ 0 := by rw [hx', hLift]; exact (map_ne_zero_iff i₂ i₂.injective).mpr hq
  have hW : ρ₂ (y' 2) ≠ 0 := by rw [hy', hLift]; exact (map_ne_zero_iff i₂ i₂.injective).mpr hw'
  let r₀ := i₂ (ρ₁ R)
  have hPScale : ρ₂ (x' 0) = r₀ * ι (IsLocalRing.residue A p₀) := by
    rw [hx', hLift]
    exact (congrArg i₂ hp₀).trans (map_mul i₂ _ _)
  have hr₀ : r₀ ≠ 0 := by
    intro he
    exact hP (by rw [hPScale, he, zero_mul])
  have hWScale : ρ₂ (y' 2) = r₀⁻¹ * ι (IsLocalRing.residue A w₀) := by
    apply mul_left_cancel₀ hr₀
    rw [← mul_assoc, mul_inv_cancel₀ hr₀, one_mul, hy', hLift]
    exact (map_mul i₂ _ _).symm.trans (congrArg i₂ hw₀)
  have hDim' (hm : 0 < m) (hConst : d₂ (ρ₂ (y' 2)) = 0) (hMove : d₂ (ρ₂ (x' 0)) ≠ 0)
      (hRate : d₂ (d₂ (ρ₂ (x' 0))) = 0) : Algebra.trdeg (derivationConstantSubfield d₂) (IsLocalRing.ResidueField L) ≤ 1 := by
    apply finite_two_gauge_residue_trdeg_le_one true D₀ d₀ hd₀ t ht hDim D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂
      speed m hUnit hD₂ (IsLocalRing.residue A w₀) (IsLocalRing.residue A p₀) hw (hWScale ▸ hConst) hm
    · change d₂ ((r₀⁻¹)⁻¹ * ι (IsLocalRing.residue A p₀)) ≠ 0
      rw [inv_inv]
      exact hPScale ▸ hMove
    · change d₂ (d₂ ((r₀⁻¹)⁻¹ * ι (IsLocalRing.residue A p₀))) = 0
      rw [inv_inv]
      exact hPScale ▸ hRate
  obtain ⟨M, hFinite, hFrac⟩ := local_polynomial_two_residue_has_affine_model (k := k) (A := A) (B₀ := B₀)
  letI : Algebra.FiniteType k M := hFinite
  letI : IsFractionRing M (IsLocalRing.ResidueField L) := hFrac
  exact finite_attached_triangle_all_orders_false (B := M) g hg E D₂ d₂ hd₂ hUniformizer hZ m s hs
    n hPos hMaxOrder hTopOrder
    hScale X' Y' hx₀ u e' W' (fun i l => congrArg b (hSym i l)) (hEntry _ _ _ h02) (hEntry _ _ _ h03)
    ((hEntry _ _ _ h12).trans (congrArg (fun a => (g a)⁻¹) (hu 0)).symm)
    ((hEntry _ _ _ h13).trans (congrArg (fun a => (g a)⁻¹) (hu 1)).symm)
    ((hEntry _ _ _ h23).trans (congrArg (fun a => (g a)⁻¹) (hu 2)).symm)
    ((hEntry _ _ _ h01).trans (congrArg (fun a => (g a)⁻¹) (hu 3)).symm)
    (hForce' X hForceX) (hForce' Y hForceY) I U hI hInertia' hPotential'
    hSq₀' hSq₁' hSq₂' hSq₃' hE₀' hE₁' (congrArg i₂ hX₀) (congrArg i₂ hY₂) (congrArg i₂ hY₃)
    hP hQ hW hVar' hDim'

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 9500000 in
/-- Specialization to four equal vanishing orders. -/
theorem finite_attached_triangle_common_order_false_after_exact_rotation {k A B₀ H : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field H] [Algebra k H]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (c : A) (hTangent : D₀ z = z * c)
    (m s : ℕ) (hs : 0 < s) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let ρ₁ := IsLocalRing.residue B
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let R := algebraMap A[X] B Polynomial.X
    ∀ (D₁ : Derivation k B B) (Dtime : Derivation k H H) (f : B →ₐ[k] H),
    Function.Injective f → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, f (D₁ a) = f (j₁ z) ^ m * Dtime (f a)) →
    ∀ (w₀ p₀ : A) (X Y : Fin 4 → B) (u₀ : Fin 4 → Aˣ) (e₀ : Fin 2 → Aˣ) (W : Fin 4 → Fin 4 → H),
    let x := attachedTriangleDifferences X
    let y := attachedTriangleDifferences Y
    let r (i : Fin 4) := j₁ (z ^ s * (u₀ i : A))
    let e (i : Fin 2) := (e₀ i).map j₁.toMonoidHom
    ρ₁ R * ρ₁ (y 2) = ρ₁ (j₁ w₀) → ρ₁ (x 0) = ρ₁ R * ρ₁ (j₁ p₀) →
    IsLocalRing.residue A w₀ ≠ 0 → (∑ i, X i) = 0 →
    (e 0 : B) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : B) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    (∀ i l, W i l = W l i) →
    W 0 2 = (f (e 0 : B))⁻¹ → W 0 3 = (f (e 1 : B))⁻¹ →
    W 1 2 = (f (r 0))⁻¹ → W 1 3 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ → W 0 1 = (f (r 3))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ l, (f (X l) - f (X i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ l, (f (Y l) - f (Y i)) * W i l ^ 3) →
    ∀ (I U : k), I ≠ 0 → (∑ i, X i * Y i) = algebraMap k B I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : B))⁻¹) = algebraMap k H U →
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 → r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) →
    r 3 ^ 2 = y 2 * x 2 →
    ρ₁ (X 0) = ρ₁ (X 1) → ρ₁ (Y 1) = ρ₁ (Y 2) → ρ₁ (Y 1) = ρ₁ (Y 3) →
    ρ₁ (x 0) ≠ 0 → ρ₁ (x 1) ≠ 0 → ρ₁ (y 2) ≠ 0 →
    (∃ i, d₀ (IsLocalRing.residue A (e₀ i : A)) ≠ 0) →
    False := by
  intro B ρ₁ j₁ R D₁ Dtime f hf hD₁ hD w₀ p₀ X Y u₀ e₀ W x y r e hw₀ hp₀ hw hX
    hE₀ hE₁ hSym h02 h03 h12 h13 h23 h01 hForceX hForceY I U hI hInertia hPotential
    hSq₀ hSq₁ hSq₂ hSq₃ hX₀ hY₂ hY₃ hp hq hw' hVar
  exact finite_attached_triangle_false_after_exact_rotation (B₀ := B₀) D₀ d₀ hd₀ hDim hz c hTangent m s hs
    (fun _ => s) (fun _ => hs) (fun _ => le_rfl) ⟨0, rfl⟩
    D₁ Dtime f hf hD₁ hD w₀ p₀ X Y u₀ e₀ W hw₀ hp₀ hw hX hE₀ hE₁ hSym h02 h03 h12 h13 h23 h01
    hForceX hForceY I U hI hInertia hPotential hSq₀ hSq₁ hSq₂ hSq₃ hX₀ hY₂ hY₃ hp hq hw' hVar

end SaariVerification
