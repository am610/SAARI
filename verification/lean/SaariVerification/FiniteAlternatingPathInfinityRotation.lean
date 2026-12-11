import SaariVerification.FiniteAlternatingPathHorizontal
import SaariVerification.FiniteAlternatingPathGaugeDimension
import SaariVerification.FiniteAlternatingPathTimePole
import SaariVerification.HorizontalTimeExtension
import SaariVerification.FiniteGaugeAffineModel

/-!
An exactly rotated alternating path with positive signed-length orders
has a horizontal residue chart to which the infinity obstruction applies.
-/

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

private theorem residue_derivation_at_tangent_path_generator {k A : Type*}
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
/-- A finite alternating path with positive length orders is impossible
after exact local rotation and passage to a horizontal residue chart. -/
theorem finite_alternating_path_false_after_exact_rotation {k A B₀ H : Type u}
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
    (m : ℕ) (orders : Fin 3 → ℕ) (hOrders : ∀ i, 0 < orders i) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let ρ₁ := IsLocalRing.residue B
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let R := algebraMap A[X] B Polynomial.X
    ∀ (D₁ : Derivation k B B) (Dtime : Derivation k H H) (f : B →ₐ[k] H),
    Function.Injective f → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, f (D₁ a) = f (j₁ z) ^ m * Dtime (f a)) →
    ∀ (w₀ p₀ : A) (X Y : Fin 4 → B) (u₀ e₀ : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → H),
    let x := alternatingPathDifferences X
    let y := alternatingPathDifferences Y
    let r (i : Fin 3) := j₁ (z ^ orders i * (u₀ i : A))
    let e (i : Fin 3) := (e₀ i).map j₁.toMonoidHom
    ρ₁ (x 1) = ρ₁ R * ρ₁ (j₁ w₀) → ρ₁ R * ρ₁ (y 0) = ρ₁ (j₁ p₀) →
    IsLocalRing.residue A w₀ ≠ 0 → (∑ i, X i) = 0 →
    (e 0 : B) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : B) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    (e 2 : B) ^ 2 = (X 1 - X 3) * (Y 1 - Y 3) →
    (∀ i l, W i l = W l i) →
    W 0 2 = (f (e 0 : B))⁻¹ → W 0 3 = (f (e 1 : B))⁻¹ → W 1 3 = (f (e 2 : B))⁻¹ →
    W 0 1 = (f (r 0))⁻¹ → W 1 2 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ l, (f (X l) - f (X i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ l, (f (Y l) - f (Y i)) * W i l ^ 3) →
    ∀ (I U : k), I ≠ 0 → (∑ i, X i * Y i) = algebraMap k B I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : B))⁻¹) = algebraMap k H U →
    (∀ i, r i ^ 2 = x i * y i) →
    ρ₁ (X 0) = ρ₁ (X 1) → ρ₁ (X 2) = ρ₁ (X 3) → ρ₁ (Y 1) = ρ₁ (Y 2) →
    ρ₁ (y 0) ≠ 0 → ρ₁ (x 1) ≠ 0 → ρ₁ (y 2) ≠ 0 →
    (∃ i, d₀ (IsLocalRing.residue A (e₀ i : A)) ≠ 0) →
    False := by
  intro B ρ₁ j₁ R D₁ Dtime f hf hD₁ hD w₀ p₀ X Y u₀ e₀ W x y r e hw₀ hp₀ hw hX
    hE₀ hE₁ hE₂ hSym h02 h03 h13 h01 h12 h23 hForceX hForceY I U hI hInertia hPotential hSq
    hX₁ hX₃ hY₂ hp hh hq hVar
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  have hzF : f (j₁ z) ≠ 0 := (map_ne_zero_iff f hf).mpr hz₁.ne_zero
  have hzD : D₁ (j₁ z) = j₁ z * j₁ c := by rw [hD₁, hTangent, map_mul]
  obtain ⟨d₁, hd₁⟩ := residue_derivation_at_tangent_path_generator D₁ (j₁ z)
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
  obtain ⟨d₂, hd₂⟩ := residue_derivation_at_tangent_path_generator D₂ Z hMax (hZ.symm ▸ dvd_zero Z)
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
  let ι := i₂.comp i₁
  let X' := j₂ ∘ X
  let Y' := j₂ ∘ Y
  let x' := alternatingPathDifferences X'
  let y' := alternatingPathDifferences Y'
  let e' (i : Fin 3) := (e i).map j₂.toMonoidHom
  let u (i : Fin 3) := (u₀ i).map (j₂.comp j₁).toMonoidHom * speed⁻¹ ^ orders i
  let W' (i l : Fin 4) := b (W i l)
  have hu (i : Fin 3) : Z ^ orders i * (u i : L) = j₂ (r i) := by
    change (j₂ (j₁ z) * (speed : L)) ^ orders i * (j₂ (j₁ (u₀ i : A)) * ((↑speed⁻¹ : L) ^ orders i)) =
      j₂ (j₁ (z ^ orders i * (u₀ i : A)))
    simp only [map_pow, map_mul]
    calc
      _ = (j₂ (j₁ z) ^ orders i * j₂ (j₁ (u₀ i : A))) * ((speed : L) * ↑speed⁻¹) ^ orders i := by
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
  have hPotential' : (∑ i, (g (Z ^ orders i * (u i : L)))⁻¹) + (∑ i, (g (e' i : L))⁻¹) =
        algebraMap k (RatFunc H) U := by
    have hExteriorVal (i : Fin 3) : g (e' i : L) = b (f (e i : B)) := hMap (e i : B)
    simp only [hu, hMap, hExteriorVal]
    simpa only [map_add, map_sum, map_inv₀] using congrArg b hPotential
  have hSq' (i : Fin 3) : (Z ^ orders i * (u i : L)) ^ 2 = x' i * y' i := by
    rw [hu, hx', hy', ← map_pow, hSq, map_mul]
  have hE₀' : (e' 0 : L) ^ 2 = (X' 0 - X' 2) * (Y' 0 - Y' 2) := by
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ hE₀
  have hE₁' : (e' 1 : L) ^ 2 = (X' 0 - X' 3) * (Y' 0 - Y' 3) := by
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ hE₁
  have hE₂' : (e' 2 : L) ^ 2 = (X' 1 - X' 3) * (Y' 1 - Y' 3) := by
    simpa only [e', Units.coe_map, MonoidHom.coe_coe, map_pow, map_mul, map_sub, X', Y', Function.comp_apply]
      using congrArg j₂ hE₂
  have hP : ρ₂ (y' 0) ≠ 0 := by rw [hy', hLift]; exact (map_ne_zero_iff i₂ i₂.injective).mpr hp
  have hH : ρ₂ (x' 1) ≠ 0 := by rw [hx', hLift]; exact (map_ne_zero_iff i₂ i₂.injective).mpr hh
  have hQ : ρ₂ (y' 2) ≠ 0 := by rw [hy', hLift]; exact (map_ne_zero_iff i₂ i₂.injective).mpr hq
  let r₀ := i₂ (ρ₁ R)
  have hOuter : ρ₂ (x' 1) = r₀ * ι (IsLocalRing.residue A w₀) := by
    rw [hx', hLift]
    exact (congrArg i₂ hw₀).trans (map_mul i₂ _ _)
  have hr₀ : r₀ ≠ 0 := by
    intro he
    exact hH (by rw [hOuter, he, zero_mul])
  have hInner : ρ₂ (y' 0) = r₀⁻¹ * ι (IsLocalRing.residue A p₀) := by
    apply mul_left_cancel₀ hr₀
    rw [← mul_assoc, mul_inv_cancel₀ hr₀, one_mul, hy', hLift]
    exact (map_mul i₂ _ _).symm.trans (congrArg i₂ hp₀)
  have hDim' (hm : 0 < m) (hConst : d₂ (ρ₂ (x' 1)) = 0) (hMove : d₂ (ρ₂ (y' 0)) ≠ 0)
      (hRate : d₂ (d₂ (ρ₂ (y' 0))) = 0) : Algebra.trdeg (derivationConstantSubfield d₂) (IsLocalRing.ResidueField L) ≤ 1 :=
    alternating_path_two_gauge_residue_trdeg_le_one D₀ d₀ hd₀ t ht hDim D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂
      speed m hUnit hD₂ (IsLocalRing.residue A w₀) (IsLocalRing.residue A p₀) hw
      (hOuter ▸ hConst) hm (hInner ▸ hMove) (hInner ▸ hRate)
  obtain ⟨M, hFinite, hFrac⟩ := local_polynomial_two_residue_has_affine_model (k := k) (A := A) (B₀ := B₀)
  letI : Algebra.FiniteType k M := hFinite
  letI : IsFractionRing M (IsLocalRing.ResidueField L) := hFrac
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ orders
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
  have hMaxOrder (i : Fin 3) : orders i ≤ orders imax := himax i (Finset.mem_univ _)
  exact finite_alternating_path_false_on_residue_curve (B := M) g hg E D₂ d₂ hd₂ hUniformizer hZ
    m (orders imax) (hOrders imax) hScale orders hOrders hMaxOrder ⟨imax, rfl⟩ X' Y' hx₀ u e' W'
    (fun i l => congrArg b (hSym i l)) (hEntry _ _ _ h02) (hEntry _ _ _ h03) (hEntry _ _ _ h13)
    ((hEntry _ _ _ h01).trans (congrArg (fun a => (g a)⁻¹) (hu 0)).symm)
    ((hEntry _ _ _ h12).trans (congrArg (fun a => (g a)⁻¹) (hu 1)).symm)
    ((hEntry _ _ _ h23).trans (congrArg (fun a => (g a)⁻¹) (hu 2)).symm)
    (hForce' X hForceX) (hForce' Y hForceY) I U hI hInertia' hPotential' hSq' hE₀' hE₁' hE₂'
    (congrArg i₂ hX₁) (congrArg i₂ hX₃) (congrArg i₂ hY₂) hP hH hQ hVar' hDim'

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 10500000 in
/-- The equal-order alternating path is impossible after exact local
rotation at a tangent divisor with curve residue field for every
integral time order. -/
theorem finite_alternating_path_equal_order_false_after_exact_rotation {k A B₀ H : Type u}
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
    (timeOrder : ℤ) (s : ℕ) (hs : 0 < s) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let ρ₁ := IsLocalRing.residue B
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let R := algebraMap A[X] B Polynomial.X
    ∀ (D₁ : Derivation k B B) (Dtime : Derivation k H H) (f : B →ₐ[k] H),
    Function.Injective f → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, f (D₁ a) = f (j₁ z) ^ timeOrder * Dtime (f a)) →
    ∀ (w₀ p₀ : A) (X Y : Fin 4 → B) (u₀ e₀ : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → H),
    let x := alternatingPathDifferences X
    let y := alternatingPathDifferences Y
    let r (i : Fin 3) := j₁ (z ^ s * (u₀ i : A))
    let e (i : Fin 3) := (e₀ i).map j₁.toMonoidHom
    ρ₁ (x 1) = ρ₁ R * ρ₁ (j₁ w₀) → ρ₁ R * ρ₁ (y 0) = ρ₁ (j₁ p₀) →
    IsLocalRing.residue A w₀ ≠ 0 → (∑ i, X i) = 0 →
    (e 0 : B) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : B) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    (e 2 : B) ^ 2 = (X 1 - X 3) * (Y 1 - Y 3) →
    (∀ i l, W i l = W l i) →
    W 0 2 = (f (e 0 : B))⁻¹ → W 0 3 = (f (e 1 : B))⁻¹ → W 1 3 = (f (e 2 : B))⁻¹ →
    W 0 1 = (f (r 0))⁻¹ → W 1 2 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ l, (f (X l) - f (X i)) * W i l ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ l, (f (Y l) - f (Y i)) * W i l ^ 3) →
    ∀ (I U : k), I ≠ 0 → (∑ i, X i * Y i) = algebraMap k B I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : B))⁻¹) = algebraMap k H U →
    (∀ i, r i ^ 2 = x i * y i) →
    ρ₁ (X 0) = ρ₁ (X 1) → ρ₁ (X 2) = ρ₁ (X 3) → ρ₁ (Y 1) = ρ₁ (Y 2) →
    ρ₁ (y 0) ≠ 0 → ρ₁ (x 1) ≠ 0 → ρ₁ (y 2) ≠ 0 →
    (∃ i, d₀ (IsLocalRing.residue A (e₀ i : A)) ≠ 0) →
    False := by
  intro B ρ₁ j₁ R D₁ Dtime f hf hD₁ hD w₀ p₀ X Y u₀ e₀ W x y r e hw₀ hp₀ hw hX
    hE₀ hE₁ hE₂ hSym h02 h03 h13 h01 h12 h23 hForceX hForceY I U hI hInertia hPotential hSq
    hX₁ hX₃ hY₂ hp hh hq hVar
  obtain ⟨hB, hz₁⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  have hzF : f (j₁ z) ≠ 0 := (map_ne_zero_iff f hf).mpr hz₁.ne_zero
  by_cases hNegative : timeOrder < 0
  · let n := (-timeOrder).toNat
    have hn : (n : ℤ) = -timeOrder := Int.toNat_of_nonneg (by omega)
    have hCancel : f (j₁ z) ^ n * f (j₁ z) ^ timeOrder = 1 := by
      rw [← zpow_natCast, hn, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hzF)]
    have hRegular (a : B) : Dtime (f a) ∈ f.toRingHom.range := by
      refine ⟨j₁ z ^ n * D₁ a, ?_⟩
      change f (j₁ z ^ n * D₁ a) = Dtime (f a)
      rw [map_mul, map_pow, hD, ← mul_assoc, hCancel, one_mul]
    let u₁ (i : Fin 3) := (u₀ i).map j₁.toMonoidHom
    have hr (i : Fin 3) : j₁ z ^ s * (u₁ i : B) = r i := by
      change j₁ z ^ s * j₁ (u₀ i : A) = j₁ (z ^ s * (u₀ i : A))
      rw [map_mul, map_pow]
    exact finite_alternating_path_equal_order_physical_time_not_regular f hf Dtime hz₁ s hs Y
      u₁ e W hSym h02 h03 h13 (h01.trans (congrArg (fun a => (f a)⁻¹) (hr 0)).symm) (h12.trans (congrArg (fun a => (f a)⁻¹) (hr 1)).symm)
      (h23.trans (congrArg (fun a => (f a)⁻¹) (hr 2)).symm) hForceY hY₂ hp hRegular
  let m := timeOrder.toNat
  have hmCast : (m : ℤ) = timeOrder := Int.toNat_of_nonneg (by omega)
  have hD' (a : B) : f (D₁ a) = f (j₁ z) ^ m * Dtime (f a) := by
    rw [← zpow_natCast, hmCast]
    exact hD a
  exact finite_alternating_path_false_after_exact_rotation (B₀ := B₀) D₀ d₀ hd₀ hDim hz c hTangent
    m (fun _ => s) (fun _ => hs) D₁ Dtime f hf hD₁ hD' w₀ p₀ X Y u₀ e₀ W hw₀ hp₀ hw hX
    hE₀ hE₁ hE₂ hSym h02 h03 h13 h01 h12 h23 hForceX hForceY I U hI hInertia hPotential hSq
    hX₁ hX₃ hY₂ hp hh hq hVar


end SaariVerification
