import SaariVerification.FiniteTriangleCriticalPlaceExclusion
import SaariVerification.FiniteTriangleHorizontalKinetic

/-!
The critical isolated horizontal triangle is excluded by its local
force, exterior geometry and potential equations.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

universe u

set_option maxHeartbeats 2900000 in
/-- The divided local equations exclude the isolated triangle at either
zero or positive internal force delay. -/
theorem horizontal_triangle_delayed_local_false {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (L N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (u e : Fin 3 → Aˣ)
    (hCenterX : (∑ i : Fin 3, c (.inl i)) = 0) (hCenterY : (∑ i : Fin 3, c (.inr i)) = 0)
    (hKinetic : L = 0 → let ρ := IsLocalRing.residue A
      (∑ i : Fin 3, d (ρ (c (.inl i))) * d (ρ (c (.inr i)))) = 0)
    (hVariation : L ≠ 0 → ∃ j : Fin 3, d (IsLocalRing.residue A (c (.inl j))) ≠ 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (g : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce u (c ∘ Sum.inl)) (triangleLiftedForce u (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * g i)
    (w : k) (hw : w ≠ 0)
    (hExterior : let K := IsLocalRing.ResidueField A
      let ρ := IsLocalRing.residue A
      ∀ j, ρ (e j : A) ^ 2 = algebraMap k K w * (algebraMap k K w + ρ (c (.inl j))))
    (weights : (Fin 3 ⊕ Fin 3) → Fin 3 → k)
    (hLeadingForce : let K := IsLocalRing.ResidueField A
      let ρ := IsLocalRing.residue A
      ∀ i, ρ (g i) = ∑ j, algebraMap k K (weights i j) * (ρ (e j : A) ^ 3)⁻¹)
    (U : k)
    (hPotential : (∑ i, (↑(u i)⁻¹ : A)) + z ^ N * (∑ j, (↑(e j)⁻¹ : A)) = z ^ N * algebraMap k A U) :
    False := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  let x (i : Fin 3) := ρ (c (.inl i))
  let y (i : Fin 3) := ρ (c (.inr i))
  let β (i : Fin 3) := ρ (u i : A)
  let r (j : Fin 3) := ρ (e j : A)
  have hzR : ρ z = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hr (i : Fin 3) : r i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e i).isUnit
  have hβSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := by
    simpa only [map_pow, map_triangle_edge_product, β, x, y, Function.comp_def] using congrArg ρ (hSq i)
  have hx : (∑ i, x i) = 0 := by simp only [x, ← map_sum, hCenterX, map_zero]
  have hy : (∑ i, y i) = 0 := by simp only [y, ← map_sum, hCenterY, map_zero]
  have hU : (∑ i, (β i)⁻¹) = 0 := by
    have he := congrArg ρ hPotential
    simpa only [map_add, map_sum, map_mul, map_pow, map_units_inv, hzR, zero_pow hN.ne',
      zero_mul, add_zero, β] using he
  have hdρ (a : A) : d (ρ a) = ρ (D a) := hd a
  have hd₂ (i : Fin 3 ⊕ Fin 3) : d (d (ρ (c i))) = ρ z ^ L *
      ρ (Sum.elim (triangleLiftedForce u (c ∘ Sum.inl)) (triangleLiftedForce u (c ∘ Sum.inr)) i) := by
    rw [hdρ, hdρ, hForce, map_add, map_mul, map_mul, map_pow, map_pow, hzR,
      zero_pow hN.ne', zero_mul, add_zero]
  have hPlace : Nonempty (CriticalTriangleExteriorPlace d (x 1 - x 0) (y 1 - y 0) (β 0) r) := by
    by_cases hL : L = 0
    · have hX (i : Fin 3) : d (d (x i)) = triangleNewtonForce β x i := by
        have he := hd₂ (.inl i)
        rw [hL, pow_zero, one_mul] at he
        exact he.trans (triangle_lifted_force_residue u (c ∘ Sum.inl) i)
      have hY (i : Fin 3) : d (d (y i)) = triangleNewtonForce β y i := by
        have he := hd₂ (.inr i)
        rw [hL, pow_zero, one_mul] at he
        exact he.trans (triangle_lifted_force_residue u (c ∘ Sum.inr) i)
      obtain ⟨P, -, -, -⟩ := critical_triangle_exterior_place_of_zero_energy (B := B) d hDim
        β x y hβ hβSq hx hy hU (hKinetic hL) hX hY w hw r hr hExterior
      exact ⟨P⟩
    · have hAffine (i : Fin 3 ⊕ Fin 3) : d (d (ρ (c i))) = 0 := by
        rw [hd₂, hzR, zero_pow hL, zero_mul]
      obtain ⟨P, -, -, -⟩ := affine_triangle_exterior_place_of_zero_acceleration (B := B) d hDim
        β x y hβ hβSq hx hy hU (fun i => hAffine (.inl i)) (fun i => hAffine (.inr i))
        (hVariation hL) w hw r hr hExterior
      exact ⟨P⟩
  obtain ⟨P⟩ := hPlace
  have hRate : d (x 1 - x 0) ≠ 0 := by
    rw [← P.rate_eq]
    exact (P.rate.map P.ring.subtype.toMonoidHom).ne_zero
  have hRateρ : ρ (D (c (.inl 1) - c (.inl 0))) = d (x 1 - x 0) := by
    rw [← hdρ, map_sub]
  have hMoving : IsUnit (D (c (.inl 1) - c (.inl 0))) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hRateρ.symm ▸ hRate)
  obtain ⟨q, v, b, hQ, hV, hB, hSquare, hPos, hAcc, hPot⟩ :=
    horizontal_triangle_delayed_divided_series_identities (B := B) D d hd hDim hz hDz L N hN c u e
      hMoving hSq g hForce U hPotential
  have hq₀ (i : Fin 3 ⊕ Fin 3) : coeff K 0 (q i) = ρ (c i) :=
    (coeff_zero_eq_constantCoeff_apply _).trans (hQ i)
  have hv₀ (i : Fin 3 ⊕ Fin 3) : coeff K 0 (v i) = ρ (D (c i)) :=
    (coeff_zero_eq_constantCoeff_apply _).trans (hV i)
  have hb₀ (i : Fin 3) : coeff K 0 (b i) = β i :=
    (coeff_zero_eq_constantCoeff_apply _).trans (hB i)
  have hRateV : coeff K 0 (v (.inl 1) - v (.inl 0)) = ρ (D (c (.inl 1) - c (.inl 0))) := by
    rw [map_sub, hv₀, hv₀, map_sub D, map_sub]
  refine triangle_timed_formal_system_false (B := B) d hDim L N hN q v b
    (fun i => hb₀ i ▸ hβ i) ?_ ?_ ?_ hSquare w hw r hr ?_ weights ?_ ?_ ?_ U hPot
  · change (∑ i : Fin 3, coeff K 0 (q (.inl i))) = 0
    simp only [hq₀]
    exact hx
  · change (∑ i : Fin 3, coeff K 0 (q (.inr i))) = 0
    simp only [hq₀]
    exact hy
  · intro hL
    change (∑ i : Fin 3, d (coeff K 0 (q (.inl i))) * d (coeff K 0 (q (.inr i)))) = 0
    simp only [hq₀]
    exact hKinetic hL
  · intro j
    change r j ^ 2 = algebraMap k K w * (algebraMap k K w + coeff K 0 (q (.inl j)))
    rw [hq₀]
    exact hExterior j
  · rw [hRateV, hRateρ]
    exact hRate
  · dsimp only
    rw [hRateV]
    exact hPos
  · dsimp only
    rw [hRateV]
    intro i
    have hGi : ρ (g i) = ∑ j, algebraMap k K (weights i j) * (r j ^ 3)⁻¹ :=
      hLeadingForce i
    have he := hAcc i
    change (X : K⟦X⟧) ^ (N + 1) ∣ (v (.inl 1) - v (.inl 0)) *
      powerSeriesCoefficientDerivation ((ρ (D (c (.inl 1) - c (.inl 0))))⁻¹ • d) (v i) -
      (X ^ L * trianglePowerSeriesForce b q i + C K (ρ (g i)) * X ^ N) at he
    rw [hGi] at he
    exact he

set_option maxHeartbeats 2900000 in
/-- At the common critical order the divided local Newtonian equations
are incompatible with constant potential and the isolated-triangle
exterior configuration. -/
theorem horizontal_triangle_critical_local_false {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (u e : Fin 3 → Aˣ)
    (hCenterX : (∑ i : Fin 3, c (.inl i)) = 0) (hCenterY : (∑ i : Fin 3, c (.inr i)) = 0)
    (hKinetic : let ρ := IsLocalRing.residue A
      (∑ i : Fin 3, d (ρ (c (.inl i))) * d (ρ (c (.inr i)))) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (g : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce u (c ∘ Sum.inl)) (triangleLiftedForce u (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = f i + z ^ N * g i)
    (w : k) (hw : w ≠ 0)
    (hExterior : let K := IsLocalRing.ResidueField A
      let ρ := IsLocalRing.residue A
      ∀ j, ρ (e j : A) ^ 2 = algebraMap k K w * (algebraMap k K w + ρ (c (.inl j))))
    (weights : (Fin 3 ⊕ Fin 3) → Fin 3 → k)
    (hLeadingForce : let K := IsLocalRing.ResidueField A
      let ρ := IsLocalRing.residue A
      ∀ i, ρ (g i) = ∑ j, algebraMap k K (weights i j) * (ρ (e j : A) ^ 3)⁻¹)
    (U : k)
    (hPotential : (∑ i, (↑(u i)⁻¹ : A)) + z ^ N * (∑ j, (↑(e j)⁻¹ : A)) = z ^ N * algebraMap k A U) :
    False := by
  refine horizontal_triangle_delayed_local_false (B := B) D d hd hDim hz hDz 0 N hN c u e
    hCenterX hCenterY (fun _ => hKinetic) (fun h => (h rfl).elim) hSq g ?_ w hw hExterior
    weights hLeadingForce U hPotential
  simpa only [pow_zero, one_mul] using hForce

/-- The three outer forces in a circular component, with their mean
removed to obtain the forces relative to the inner center. -/
def triangleCenteredExteriorForce {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (e : Fin 3 → Aˣ) (c : Fin 3 → A) (i : Fin 3) : A :=
  c i * (↑(e i)⁻¹ : A) ^ 3 -
    algebraMap k A (3 : k)⁻¹ * (∑ j, c j * (↑(e j)⁻¹ : A) ^ 3)

private theorem triangle_centered_exterior_force_residue {k A : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (e : Fin 3 → Aˣ) (c : Fin 3 → A) (w : k)
    (hw : ∀ j, IsLocalRing.residue A (c j) = algebraMap k (IsLocalRing.ResidueField A) w)
    (i : Fin 3) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    ρ (triangleCenteredExteriorForce (k := k) e c i) =
      ∑ j, algebraMap k K ((if i = j then w else 0) - (3 : k)⁻¹ * w) *
        (ρ (e j : A) ^ 3)⁻¹ := by
  classical
  intro K ρ
  let f := algebraMap k K
  let a (j : Fin 3) := (ρ (e j : A) ^ 3)⁻¹
  have hInv (j : Fin 3) : ρ ((↑(e j)⁻¹ : A) ^ 3) = a j := by
    rw [map_pow, map_units_inv, inv_pow]
  have hC (j : Fin 3) : ρ (c j) = f w := hw j
  have hGround : ρ (algebraMap k A (3 : k)⁻¹) = f (3 : k)⁻¹ := rfl
  have hLeft : ρ (triangleCenteredExteriorForce (k := k) e c i) =
      f w * a i - f (3 : k)⁻¹ * (∑ j, f w * a j) := by
    simp only [triangleCenteredExteriorForce, map_sub, map_mul, map_sum, hGround, hC, hInv]
  have hDiagonal : (∑ j, f (if i = j then w else 0) * a j) = f w * a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hLeft]
  change _ = ∑ j, f ((if i = j then w else 0) - (3 : k)⁻¹ * w) * a j
  simp only [map_sub f, map_mul f, sub_mul, Finset.sum_sub_distrib, hDiagonal]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]

set_option maxHeartbeats 3100000 in
/-- The scaled Newtonian and conservation equations exclude the isolated
horizontal triangle over a curve residue field for both admissible orders. -/
theorem finite_triangle_horizontal_false {k A B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m n : ℕ) (hn : 0 < n) (hOrder : 3 * n ≤ 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u e : Fin 3 → Aˣ) (x y exteriorX : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hX : ∀ i, Dtime (Dtime (f (x i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (exteriorX i))
    (wPlus wMinus : Aˣ)
    (hY : ∀ i, Dtime (Dtime (f z ^ (2 * n) * f (y i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) +
        f (triangleCenteredExteriorForce (k := k) e (fun j => 4 * (wMinus : A) - z ^ (2 * n) * y j) i))
    (hVariation : 3 * n < 2 * m → ∃ j, d (IsLocalRing.residue A (e j : A)) ≠ 0)
    (I : k) (P L J E : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J)
    (hKinetic : (∑ i : Fin 4, D (Fin.cons (α := fun _ => A) (3 * (wPlus : A)) (fun j => x j - ↑wPlus) i) *
      D (Fin.cons (α := fun _ => A) (3 * (wMinus : A)) (fun j => z ^ (2 * n) * y j - ↑wMinus) i)) =
      z ^ (2 * m) * E)
    (w : k) (hw : w ≠ 0)
    (hOuterX : IsLocalRing.residue A (4 * (wPlus : A)) = -algebraMap k (IsLocalRing.ResidueField A) w)
    (hOuterY : IsLocalRing.residue A (4 * (wMinus : A)) = -algebraMap k (IsLocalRing.ResidueField A) w)
    (hExterior : ∀ j, (e j : A) ^ 2 = (4 * (wPlus : A) - x j) * (4 * (wMinus : A) - z ^ (2 * n) * y j))
    (U : k)
    (hPotential : (∑ i, (f z ^ n * f (u i : A))⁻¹) + (∑ j, (f (e j : A))⁻¹) =
      algebraMap k F U) : False := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  let xA := Sum.elim x y
  let δ := 2 * m - 3 * n
  let c (j : Fin 3) := 4 * (wMinus : A) - z ^ (2 * n) * y j
  let extY := triangleCenteredExteriorForce (k := k) e c
  let g := Sum.elim (fun j => z ^ (δ + 2 * n) * exteriorX j) (fun j => z ^ δ * extY j)
  let weight : (Fin 3 ⊕ Fin 3) → Fin 3 → k :=
    Sum.elim (fun _ _ => 0) (fun i j => (if i = j then -w else 0) - (3 : k)⁻¹ * (-w))
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzR : ρ z = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz₂ : 2 * n ≠ 0 := by omega
  have hLift (j : ℕ) (p e : A) :
      f (p + z ^ j * e) = f z ^ j * ((f z ^ j)⁻¹ * f p + f e) := by
    rw [map_add, map_mul, map_pow, mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hzF), one_mul]
  have hDX (i : Fin 3) :
      D (D (x i)) = z ^ δ * (triangleLiftedForce u x i + z ^ (3 * n) * exteriorX i) := by
    have hL := hLift (3 * n) (triangleLiftedForce u x i) (exteriorX i)
    rw [← hX i] at hL
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (x i) _ 0 (3 * n) δ (by dsimp [δ]; omega) (by simpa only [pow_zero, one_mul] using hL)
    simpa only [pow_zero, one_mul] using he
  have hDY (i : Fin 3) :
      D (D (y i)) = z ^ δ * (triangleLiftedForce u y i + z ^ n * extY i) := by
    have hL := hLift n (triangleLiftedForce u y i) (extY i)
    change f (triangleLiftedForce u y i + z ^ n * extY i) =
      f z ^ n * ((f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i)) at hL
    have hEval : (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i) =
        Dtime (Dtime (f z ^ (2 * n) * f (y i))) := (hY i).symm
    rw [hEval] at hL
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (y i) _ (2 * n) n δ (by dsimp [δ]; omega) hL
    simpa only [pow_zero, one_mul] using he
  have hForce (i : Fin 3 ⊕ Fin 3) : D (D (xA i)) =
      z ^ δ * Sum.elim (triangleLiftedForce u (xA ∘ Sum.inl)) (triangleLiftedForce u (xA ∘ Sum.inr)) i +
        z ^ n * g i := by
    cases i with
    | inl j =>
      change D (D (x j)) = z ^ δ * triangleLiftedForce u x j + z ^ n * (z ^ (δ + 2 * n) * exteriorX j)
      rw [hDX, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 3
      omega
    | inr j =>
      change D (D (y j)) = z ^ δ * triangleLiftedForce u y j + z ^ n * (z ^ δ * extY j)
      rw [hDY, mul_add, mul_left_comm (z ^ δ) (z ^ n)]
  have hInner (hδ : δ = 0) : (∑ i, d (ρ (x i)) * d (ρ (y i))) = 0 := by
    have hCritical : 3 * n = 2 * m := by dsimp [δ] at hδ; omega
    obtain ⟨⟨aPlus, hPlus⟩, ⟨aMinus, hMinus⟩⟩ := horizontal_triangle_center_velocity_dvd
      D hDz n m (by omega) wPlus wMinus I P L J hInertia hAngular
    exact horizontal_triangle_kinetic_residue_zero D d hd hz.ne_zero hzR hDz n m (by omega) x y hx hy
      wPlus wMinus aPlus aMinus E hPlus hMinus hKinetic
  have hGeom (j : Fin 3) : ρ (e j : A) ^ 2 = algebraMap k K w * (algebraMap k K w + ρ (x j)) := by
    calc
      _ = (ρ (4 * (wPlus : A)) - ρ (x j)) *
          (ρ (4 * (wMinus : A)) - ρ z ^ (2 * n) * ρ (y j)) := by
        simpa only [map_mul, map_pow, map_sub] using congrArg ρ (hExterior j)
      _ = _ := by
        rw [show ρ (4 * (wPlus : A)) = -algebraMap k K w from hOuterX,
          show ρ (4 * (wMinus : A)) = -algebraMap k K w from hOuterY, hzR, zero_pow hz₂, zero_mul, sub_zero]
        ring
  have hC (j : Fin 3) : ρ (c j) = algebraMap k K (-w) := by
    have he : ρ (4 * (wMinus : A)) = -algebraMap k K w := hOuterY
    simp only [c, map_sub, map_mul, map_pow, hzR, zero_pow hz₂, zero_mul, sub_zero, map_neg]
    exact he
  let weights := if δ = 0 then weight else fun _ _ => (0 : k)
  have hLeading (i : Fin 3 ⊕ Fin 3) : ρ (g i) =
      ∑ j, algebraMap k K (weights i j) * (ρ (e j : A) ^ 3)⁻¹ := by
    have hExp : δ + 2 * n ≠ 0 := by omega
    cases i with
    | inl j =>
      simp only [g, Sum.elim_inl, map_mul, map_pow, hzR, zero_pow hExp, zero_mul]
      by_cases hδ : δ = 0 <;> simp [weights, hδ, weight]
    | inr j =>
      by_cases hδ : δ = 0
      · simp only [g, Sum.elim_inr, hδ, pow_zero, one_mul, weights, if_pos rfl, weight]
        exact triangle_centered_exterior_force_residue e c (-w) hC j
      · simp only [g, Sum.elim_inr, map_mul, map_pow, hzR, zero_pow hδ, zero_mul, weights,
          if_neg hδ, map_zero, Finset.sum_const_zero]
  have hPotentialA : (∑ i, (↑(u i)⁻¹ : A)) + z ^ n * (∑ j, (↑(e j)⁻¹ : A)) =
      z ^ n * algebraMap k A U := by
    apply hf
    have hScale (i : Fin 3) : (f (u i : A))⁻¹ =
        f z ^ n * (f z ^ n * f (u i : A))⁻¹ := by
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n hzF), mul_one]
    simp only [map_add, map_sum, map_mul, map_pow, map_units_inv, f.commutes]
    simp only [hScale, ← Finset.mul_sum, ← mul_add, hPotential]
  have hPositionVariation (hδ : δ ≠ 0) : ∃ j, d (ρ (x j)) ≠ 0 := by
    letI : CharZero K := Algebra.charZero_of_charZero k K
    obtain ⟨j, hj⟩ := hVariation (by dsimp [δ] at hδ; omega)
    refine ⟨j, fun hX₀ => ?_⟩
    have he := congrArg d (hGeom j)
    rw [pow_two, d.leibniz, d.leibniz, map_add, d.map_algebraMap, hX₀, zero_add,
      smul_zero, smul_zero, zero_add, smul_eq_mul] at he
    have he' : ((2 : K) * ρ (e j : A)) * d (ρ (e j : A)) = 0 := by linear_combination he
    have hE : ρ (e j : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e j).isUnit
    exact hj ((mul_eq_zero.mp he').resolve_left (mul_ne_zero (by norm_num) hE))
  exact horizontal_triangle_delayed_local_false (B := B) D d hd hDim hz hDz δ n hn xA u e
    hx hy hInner hPositionVariation hSq g hForce w hw hGeom
    weights hLeading U hPotentialA

set_option maxHeartbeats 3100000 in
/-- The critical horizontal isolated triangle is impossible when the
local divided equations, physical conservation identities, and the
exterior Newtonian forces hold over a curve residue field. -/
theorem finite_triangle_horizontal_critical_false {k A B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m n : ℕ) (hn : 0 < n) (hCritical : 3 * n = 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u e : Fin 3 → Aˣ) (x y exteriorX : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hX : ∀ i, Dtime (Dtime (f (x i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (exteriorX i))
    (wPlus wMinus : Aˣ)
    (hY : ∀ i, Dtime (Dtime (f z ^ (2 * n) * f (y i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) +
        f (triangleCenteredExteriorForce (k := k) e (fun j => 4 * (wMinus : A) - z ^ (2 * n) * y j) i))
    (I : k) (P L J E : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J)
    (hKinetic : (∑ i : Fin 4, D (Fin.cons (α := fun _ => A) (3 * (wPlus : A)) (fun j => x j - ↑wPlus) i) *
      D (Fin.cons (α := fun _ => A) (3 * (wMinus : A)) (fun j => z ^ (2 * n) * y j - ↑wMinus) i)) =
      z ^ (2 * m) * E)
    (w : k) (hw : w ≠ 0)
    (hOuterX : IsLocalRing.residue A (4 * (wPlus : A)) = -algebraMap k (IsLocalRing.ResidueField A) w)
    (hOuterY : IsLocalRing.residue A (4 * (wMinus : A)) = -algebraMap k (IsLocalRing.ResidueField A) w)
    (hExterior : ∀ j, (e j : A) ^ 2 = (4 * (wPlus : A) - x j) * (4 * (wMinus : A) - z ^ (2 * n) * y j))
    (U : k)
    (hPotential : (∑ i, (f z ^ n * f (u i : A))⁻¹) + (∑ j, (f (e j : A))⁻¹) =
      algebraMap k F U) : False := by
  exact finite_triangle_horizontal_false (B := B) f hf Dtime D d hd hDim hz hDz m n hn
    hCritical.le hD u e x y exteriorX hx hy hSq hX wPlus wMinus hY
    (fun he => (he.ne hCritical).elim) I P L J E hInertia hAngular hKinetic w hw hOuterX hOuterY
    hExterior U hPotential

end SaariVerification
