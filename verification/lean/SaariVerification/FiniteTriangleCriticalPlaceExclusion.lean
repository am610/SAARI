import SaariVerification.FiniteTriangleAffinePole
import SaariVerification.FiniteTriangleCriticalZeroEnergyPole
import SaariVerification.FiniteTriangleFormalSeriesExclusion
import SaariVerification.FiniteTriangleTimedRecurrence

/-!
The exterior pole and force bound at the selected place enter the
critical triangle's divided coefficient equations together.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Each linear combination of the exterior inverse cubes splits into
a regular term and a regular multiple of the one singular inverse cube. -/
theorem CriticalTriangleExteriorPlace.exterior_force_split
    {D : Derivation k F F} {h l u : F} {r : Fin 3 → F}
    (P : CriticalTriangleExteriorPlace D h l u r) (weight : Fin 3 → P.ring) :
    ∃ a b : P.ring,
      (∑ j, (weight j : F) * (r j ^ 3)⁻¹) = (a : F) + (b : F) * (r P.edge ^ 3)⁻¹ := by
  classical
  let T := Finset.univ.erase P.edge
  let term (j : Fin 3) := (weight j : F) * (r j ^ 3)⁻¹
  have hRegular (j : Fin 3) (hj : j ≠ P.edge) : (r j ^ 3)⁻¹ ∈ P.ring := by
    obtain ⟨v, hv⟩ := P.other_units j hj
    let val : P.ring := (↑v⁻¹ : P.ring) ^ 3
    have hVal : ((v : P.ring) : F) = r j := (congrArg Subtype.val hv).trans (P.length_eq j)
    have he : (val : F) = (r j ^ 3)⁻¹ := by
      change P.ring.subtype ((↑v⁻¹ : P.ring) ^ 3) = (r j ^ 3)⁻¹
      rw [map_pow, map_units_inv]
      change (((v : P.ring) : F)⁻¹) ^ 3 = (r j ^ 3)⁻¹
      rw [hVal, inv_pow]
    exact he ▸ val.property
  have hSum : (∑ j ∈ T, term j) ∈ P.ring := by
    apply P.ring.sum_mem
    intro j hj
    exact P.ring.mul_mem (weight j).property (hRegular j (Finset.mem_erase.mp hj).1)
  refine ⟨⟨∑ j ∈ T, term j, hSum⟩, weight P.edge, ?_⟩
  exact (Finset.sum_erase_add _ term (Finset.mem_univ P.edge)).symm

variable [CharZero k]

set_option maxHeartbeats 1900000 in
/-- The divided series cannot cancel the exterior pole at a common
place with regular leading data and the inverse-cube force bound. -/
theorem CriticalTriangleExteriorPlace.no_cancellation_of_formal_series
    {D : Derivation k F F} {h l u : F} {r : Fin 3 → F}
    (P : CriticalTriangleExteriorPlace D h l u r) (hr : ∀ j, r j ≠ 0)
    (N : ℕ) (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (u₀ : Fin 3 → P.ringˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ P.ring)
    (hUnits : ∀ i, coeff F 0 (b i) = ((u₀ i : P.ring) : F))
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (weight : (Fin 3 ⊕ Fin 3) → Fin 3 → P.ring) (err : (Fin 3 ⊕ Fin 3) → F⟦X⟧)
    (hForce : let E := powerSeriesCoefficientDerivation D
      ∀ i, E (E (q i)) = trianglePowerSeriesForce b q i +
        C F (∑ j, (weight i j : F) * (r j ^ 3)⁻¹) * X ^ N + X ^ (N + 1) * err i)
    (U : k) (errPotential : F⟦X⟧)
    (hPotential : (∑ i, (b i)⁻¹) + C F (∑ j, (r j)⁻¹) * X ^ N =
      C F (algebraMap k F U) * X ^ N + X ^ (N + 1) * errPotential) : False := by
  letI : IsDiscreteValuationRing P.ring := P.dvr
  letI : IsFractionRing P.ring F := P.fraction
  letI : Algebra k P.ring := ((algebraMap k F).codRestrict P.ring P.ground).toAlgebra
  let f := algebraMap P.ring F
  have hMem {a : F} : a ∈ P.ring ↔ a ∈ f.range := by
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.property
  let s := P.lengths P.edge
  have hs : s ≠ 0 := by
    intro he
    apply hr P.edge
    rw [← P.length_eq P.edge]
    change f s = 0
    rw [he, map_zero]
  have hCube : f P.z ^ (2 * (P.order + 1)) * (f s ^ 3)⁻¹ ∈ f.range := by
    change (P.z : F) ^ (2 * (P.order + 1)) * ((s : F) ^ 3)⁻¹ ∈ f.range
    rw [show (s : F) = r P.edge from P.length_eq P.edge]
    exact hMem.mp P.force_bound
  have hRegular (a : P.ring) : f P.z ^ P.order * D (f a) ∈ f.range := hMem.mp (P.regular a)
  choose a c hac using fun i => P.exterior_force_split (weight i)
  have hForce' (i : Fin 3 ⊕ Fin 3) :
      powerSeriesCoefficientDerivation D (powerSeriesCoefficientDerivation D (q i)) =
        trianglePowerSeriesForce b q i +
          C F (f (a i) + f (c i) * (f s ^ 3)⁻¹) * X ^ N + X ^ (N + 1) * err i := by
    change _ = trianglePowerSeriesForce b q i +
      C F ((a i : F) + (c i : F) * (f s ^ 3)⁻¹) * X ^ N + X ^ (N + 1) * err i
    rw [show f s = r P.edge from P.length_eq P.edge, ← hac i]
    exact hForce i
  let U₀ : P.ring := ⟨algebraMap k F U, P.ground U⟩
  exact critical_triangle_no_cancellation_of_formal_series D P.irreducible_z P.order hRegular
    P.speed.isUnit P.transverse s hs hCube N q b u₀ (fun i => hMem.mp (hLeading i)) hUnits hSquare
    a c err hForce' U₀ (∑ j, (r j)⁻¹) (fun hp => P.potential_pole (hMem.mpr hp)) errPotential hPotential

private theorem coeff_zero_triangle_force {F : Type*} [Field F]
    (b v : Fin 3 → F⟦X⟧) (i : Fin 3) :
    coeff F 0 (triangleWeightedForce (fun j => ((b j)⁻¹) ^ 3) v i) =
      triangleNewtonForce (fun j => coeff F 0 (b j)) (fun j => coeff F 0 (v j)) i := by
  let ρ := constantCoeff F
  let w (j : Fin 3) := ((b j)⁻¹) ^ 3
  let β (j : Fin 3) := coeff F 0 (b j)
  let x (j : Fin 3) := coeff F 0 (v j)
  have hTerm (a c e : Fin 3) : ρ ((v a - v c) * w e) = (x a - x c) / β e ^ 3 := by
    simp only [ρ, w, β, x, coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_pow,
      constantCoeff_inv, inv_pow, div_eq_mul_inv]
  rw [coeff_zero_eq_constantCoeff_apply]
  fin_cases i
  · change ρ ((v 1 - v 0) * w 0 + (v 2 - v 0) * w 2) = triangleNewtonForce β x 0
    simp only [map_add, hTerm, triangleNewtonForce_zero]
  · change ρ ((v 0 - v 1) * w 0 + (v 2 - v 1) * w 1) = triangleNewtonForce β x 1
    simp only [map_add, hTerm, triangleNewtonForce_one]
  · change ρ ((v 1 - v 2) * w 1 + (v 0 - v 2) * w 2) = triangleNewtonForce β x 2
    simp only [map_add, hTerm, triangleNewtonForce_two]

universe u

set_option maxHeartbeats 2300000 in
/-- The critical divided formal system is inconsistent over a
one-dimensional affine function field. The exterior place and all the
regularity hypotheses for the coefficient induction follow from the
constant coefficients of the system. -/
theorem critical_triangle_divided_formal_system_false {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (N : ℕ) (hN : 0 < N) (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (hLength : ∀ i, coeff F 0 (b i) ≠ 0)
    (hCenterX : (∑ i : Fin 3, coeff F 0 (q (.inl i))) = 0)
    (hCenterY : (∑ i : Fin 3, coeff F 0 (q (.inr i))) = 0)
    (hKinetic : (∑ i : Fin 3, D (coeff F 0 (q (.inl i))) * D (coeff F 0 (q (.inr i)))) = 0)
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (w : k) (hw : w ≠ 0) (r : Fin 3 → F) (hr : ∀ i, r i ≠ 0)
    (hExterior : ∀ i, r i ^ 2 = algebraMap k F w * (algebraMap k F w + coeff F 0 (q (.inl i))))
    (weight : (Fin 3 ⊕ Fin 3) → Fin 3 → k) (err : (Fin 3 ⊕ Fin 3) → F⟦X⟧)
    (hForce : let E := powerSeriesCoefficientDerivation D
      ∀ i, E (E (q i)) = trianglePowerSeriesForce b q i +
        C F (∑ j, algebraMap k F (weight i j) * (r j ^ 3)⁻¹) * X ^ N + X ^ (N + 1) * err i)
    (U : k) (errPotential : F⟦X⟧)
    (hPotential : (∑ i, (b i)⁻¹) + C F (∑ j, (r j)⁻¹) * X ^ N =
      C F (algebraMap k F U) * X ^ N + X ^ (N + 1) * errPotential) : False := by
  let β (i : Fin 3) := coeff F 0 (b i)
  let x (i : Fin 3) := coeff F 0 (q (.inl i))
  let y (i : Fin 3) := coeff F 0 (q (.inr i))
  have hn : ¬ (0 : ℕ) = N := Nat.ne_of_lt hN
  have hn' : ¬ N + 1 ≤ (0 : ℕ) := by omega
  have hβsq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := by
    have he := congrArg (constantCoeff F) (hSquare i)
    simpa only [map_pow, map_triangle_edge_product, ← coeff_zero_eq_constantCoeff_apply,
      β, x, y, Function.comp_def] using he
  have hInnerPotential : (∑ i, (β i)⁻¹) = 0 := by
    have he := congrArg (coeff F 0) hPotential
    simp only [map_add, map_sum, coeff_C_mul_X_pow, if_neg hn, coeff_X_pow_mul',
      if_neg hn', coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, map_mul, map_pow, constantCoeff_X,
      zero_pow (Nat.ne_of_gt hN), mul_zero, add_zero, zero_add] at he
    simpa only [β, coeff_zero_eq_constantCoeff_apply] using he
  have hAcc (i : Fin 3 ⊕ Fin 3) :
      D (D (coeff F 0 (q i))) = coeff F 0 (trianglePowerSeriesForce b q i) := by
    have he := congrArg (coeff F 0) (hForce i)
    simpa only [powerSeriesCoefficientDerivation_coeff, map_add, coeff_C_mul_X_pow,
      if_neg hn, coeff_X_pow_mul', if_neg hn', add_zero] using he
  have hX (i : Fin 3) : D (D (x i)) = triangleNewtonForce β x i :=
    (hAcc (.inl i)).trans (coeff_zero_triangle_force b (q ∘ Sum.inl) i)
  have hY (i : Fin 3) : D (D (y i)) = triangleNewtonForce β y i :=
    (hAcc (.inr i)).trans (coeff_zero_triangle_force b (q ∘ Sum.inr) i)
  obtain ⟨P, hLeading, -, u₀, hUnits⟩ := critical_triangle_exterior_place_of_zero_energy (B := B) D hDim
    β x y hLength hβsq hCenterX hCenterY hInnerPotential hKinetic hX hY w hw r hr hExterior
  let weights (i : Fin 3 ⊕ Fin 3) (j : Fin 3) : P.ring :=
    ⟨algebraMap k F (weight i j), P.ground (weight i j)⟩
  have hLead (i : Fin 3 ⊕ Fin 3) : coeff F 0 (q i) ∈ P.ring := by
    cases i with
    | inl j => exact (hLeading j).1
    | inr j => exact (hLeading j).2
  exact P.no_cancellation_of_formal_series hr N q b u₀ hLead
    (fun i => (hUnits i).symm) hSquare weights err hForce U errPotential hPotential

private theorem timed_constant_coefficient {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F)
    (rate p g : F⟦X⟧) (N : ℕ) (hN : 0 < N)
    (he : (X : F⟦X⟧) ^ N ∣ rate * powerSeriesCoefficientDerivation D p - g) :
    coeff F 0 rate * D (coeff F 0 p) = coeff F 0 g := by
  have hz := PowerSeries.X_pow_dvd_iff.mp he 0 hN
  rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply, map_mul] at hz
  simpa only [← coeff_zero_eq_constantCoeff_apply, powerSeriesCoefficientDerivation_coeff] using hz

set_option maxHeartbeats 3500000 in
/-- The timed divided equations contradict the exterior pole. At zero
internal delay the leading Newtonian system has zero bilinear kinetic
energy. A positive delay gives affine leading positions. -/
theorem triangle_timed_formal_system_false {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (L N : ℕ) (hN : 0 < N) (q v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (hLength : ∀ i, coeff F 0 (b i) ≠ 0)
    (hCenterX : (∑ i : Fin 3, coeff F 0 (q (.inl i))) = 0)
    (hCenterY : (∑ i : Fin 3, coeff F 0 (q (.inr i))) = 0)
    (hKinetic : L = 0 → (∑ i : Fin 3, D (coeff F 0 (q (.inl i))) * D (coeff F 0 (q (.inr i)))) = 0)
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (w : k) (hw : w ≠ 0) (r : Fin 3 → F) (hr : ∀ i, r i ≠ 0)
    (hExterior : ∀ i, r i ^ 2 = algebraMap k F w * (algebraMap k F w + coeff F 0 (q (.inl i))))
    (weight : (Fin 3 ⊕ Fin 3) → Fin 3 → k)
    (hRate : coeff F 0 (v (.inl 1) - v (.inl 0)) ≠ 0)
    (hPosition : let rate := v (.inl 1) - v (.inl 0)
      let E := powerSeriesCoefficientDerivation ((coeff F 0 rate)⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (q i) - v i)
    (hAcceleration : let rate := v (.inl 1) - v (.inl 0)
      let E := powerSeriesCoefficientDerivation ((coeff F 0 rate)⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (X ^ L * trianglePowerSeriesForce b q i + C F (∑ j, algebraMap k F (weight i j) * (r j ^ 3)⁻¹) * X ^ N))
    (U : k)
    (hPotential : (X : F⟦X⟧) ^ (N + 1) ∣ (∑ i, (b i)⁻¹) +
      C F (∑ j, (r j)⁻¹) * X ^ N - C F (algebraMap k F U) * X ^ N) : False := by
  let I := Fin 3 ⊕ Fin 3
  let β (i : Fin 3) := coeff F 0 (b i)
  let x (i : Fin 3) := coeff F 0 (q (.inl i))
  let y (i : Fin 3) := coeff F 0 (q (.inr i))
  let rate := v (.inl 1) - v (.inl 0)
  let τ := coeff F 0 rate
  let δ : Derivation k F F := τ⁻¹ • D
  let ext (i : I) := ∑ j, algebraMap k F (weight i j) * (r j ^ 3)⁻¹
  let Uext := ∑ j, (r j)⁻¹
  have hTime (a : F) : τ * δ a = D a := by
    change τ * (τ⁻¹ * D a) = D a
    rw [← mul_assoc, mul_inv_cancel₀ hRate, one_mul]
  have hβSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := by
    have he := congrArg (constantCoeff F) (hSquare i)
    simpa only [map_pow, map_triangle_edge_product, ← coeff_zero_eq_constantCoeff_apply,
      β, x, y, Function.comp_def] using he
  have hPotentialCoeff (n : ℕ) (hn : n ≤ N) :
      coeff F n (∑ i, (b i)⁻¹) + (if n = N then Uext else 0) =
        (if n = N then algebraMap k F U else 0) := by
    have h := PowerSeries.X_pow_dvd_iff.mp hPotential n (by omega)
    rw [map_sub, sub_eq_zero, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow] at h
    exact h
  have hInnerPotential : (∑ i, (β i)⁻¹) = 0 := by
    have he := hPotentialCoeff 0 (Nat.zero_le _)
    simpa only [if_neg (Nat.ne_of_lt hN), add_zero, map_sum, β,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv] using he
  have hVelocity (i : I) : D (coeff F 0 (q i)) = coeff F 0 (v i) := by
    have he := timed_constant_coefficient δ rate (q i) (v i) (N + 1) (by omega) (hPosition i)
    exact (hTime _).symm.trans he
  have hAcc (i : I) : D (coeff F 0 (v i)) =
      if L = 0 then coeff F 0 (trianglePowerSeriesForce b q i) else 0 := by
    have he := timed_constant_coefficient δ rate (v i)
      (X ^ L * trianglePowerSeriesForce b q i + C F (ext i) * X ^ N) (N + 1) (by omega) (hAcceleration i)
    rw [map_add, coeff_C_mul_X_pow, if_neg (Nat.ne_of_lt hN), add_zero, coeff_X_pow_mul'] at he
    simpa only [Nat.le_zero, Nat.zero_sub] using (hTime _).symm.trans he
  have hDa : D (x 1 - x 0) ≠ 0 := by
    change D (coeff F 0 (q (.inl 1)) - coeff F 0 (q (.inl 0))) ≠ 0
    rw [map_sub, hVelocity, hVelocity, ← map_sub]
    exact hRate
  have hPlace : ∃ P : CriticalTriangleExteriorPlace D (x 1 - x 0) (y 1 - y 0) (β 0) r,
      (∀ i, x i ∈ P.ring ∧ y i ∈ P.ring) ∧
      (∀ i, D (x i) ∈ P.ring ∧ D (y i) ∈ P.ring) ∧
      ∃ u : Fin 3 → P.ringˣ, ∀ i, ((u i : P.ring) : F) = β i := by
    by_cases hL : L = 0
    · have hForceX (i : Fin 3) : D (D (x i)) = triangleNewtonForce β x i := by
        change D (D (coeff F 0 (q (.inl i)))) = _
        rw [hVelocity, hAcc, if_pos hL]
        exact coeff_zero_triangle_force b (q ∘ Sum.inl) i
      have hForceY (i : Fin 3) : D (D (y i)) = triangleNewtonForce β y i := by
        change D (D (coeff F 0 (q (.inr i)))) = _
        rw [hVelocity, hAcc, if_pos hL]
        exact coeff_zero_triangle_force b (q ∘ Sum.inr) i
      exact critical_triangle_exterior_place_of_zero_energy (B := B) D hDim β x y hLength hβSq
        hCenterX hCenterY hInnerPotential (hKinetic hL) hForceX hForceY w hw r hr hExterior
    · have hAffine (i : I) : D (D (coeff F 0 (q i))) = 0 := by
        rw [hVelocity, hAcc, if_neg hL]
      have hVar : ∃ i, D (x i) ≠ 0 := by
        by_contra! h
        exact hDa (by rw [map_sub, h, h, sub_self])
      exact affine_triangle_exterior_place_of_zero_acceleration (B := B) D hDim β x y hLength hβSq
        hCenterX hCenterY hInnerPotential (fun i => hAffine (.inl i)) (fun i => hAffine (.inr i))
        hVar w hw r hr hExterior
  obtain ⟨P, hLead, hVel, βu, hβu⟩ := hPlace
  letI : IsDiscreteValuationRing P.ring := P.dvr
  letI : IsFractionRing P.ring F := P.fraction
  letI : Algebra k P.ring := ((algebraMap k F).codRestrict P.ring P.ground).toAlgebra
  let f := algebraMap P.ring F
  have hMem {a : F} : a ∈ P.ring ↔ a ∈ f.range := by
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.property
  have hQ₀ (i : I) : coeff F 0 (q i) ∈ f.range := by
    apply hMem.mp
    cases i with
    | inl i => exact (hLead i).1
    | inr i => exact (hLead i).2
  have hDQ₀ (i : I) : D (coeff F 0 (q i)) ∈ f.range := by
    apply hMem.mp
    cases i with
    | inl i => exact (hVel i).1
    | inr i => exact (hVel i).2
  have hV₀ (i : I) : coeff F 0 (v i) ∈ f.range := by rw [← hVelocity]; exact hDQ₀ i
  have hU₀ (j : Fin 3) : coeff F 0 (b j) = f (βu j : P.ring) := (hβu j).symm
  have hTwo : IsUnit (2 : P.ring) := by
    rw [← map_ofNat (algebraMap k P.ring) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hDV₀ (i : I) : D (coeff F 0 (v i)) ∈ f.range := by
    rw [hAcc]
    split_ifs
    · exact triangle_power_series_force_coefficients_regular hTwo q b βu hU₀ hSquare 0
        (fun j n hn => Nat.le_zero.mp hn ▸ hQ₀ j) i 0 le_rfl
    · exact f.range.zero_mem
  have hτ : τ = f (P.rate : P.ring) := by
    change coeff F 0 (v (.inl 1) - v (.inl 0)) = _
    rw [map_sub, ← hVelocity (.inl 1), ← hVelocity (.inl 0)]
    change D (x 1) - D (x 0) = ((P.rate : P.ring) : F)
    rw [P.rate_eq, map_sub]
  have hExtBound (i : I) : f P.z ^ (2 * (P.order + 1)) * ext i ∈ f.range := by
    let w' (j : Fin 3) : P.ring := ⟨algebraMap k F (weight i j), P.ground _⟩
    obtain ⟨a, b', he⟩ := P.exterior_force_split w'
    have he' : ext i = (a : F) + (b' : F) * (r P.edge ^ 3)⁻¹ := he
    apply hMem.mp
    change (P.z : F) ^ (2 * (P.order + 1)) * ext i ∈ P.ring
    rw [he', mul_add, mul_left_comm ((P.z : F) ^ (2 * (P.order + 1))) (b' : F)]
    exact P.ring.add_mem
      (P.ring.mul_mem (P.ring.pow_mem P.z.property _) a.property)
      (P.ring.mul_mem b'.property P.force_bound)
  have hReg (a : P.ring) : f P.z ^ P.order * D (f a) ∈ f.range := hMem.mp (P.regular a)
  have hPosTimed : let E := powerSeriesCoefficientDerivation ((f (P.rate : P.ring))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (q i) - v i := by
    rw [← hτ]
    exact hPosition
  have hAccTimed : let E := powerSeriesCoefficientDerivation ((f (P.rate : P.ring))⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (X ^ L * trianglePowerSeriesForce b q i + C F (ext i) * X ^ N) := by
    rw [← hτ]
    exact hAcceleration
  have hPositions := delayed_triangle_timed_coefficients_regular D P.irreducible_z P.order hReg
    P.speed.isUnit P.transverse P.rate L N q v b βu hQ₀ hV₀ hDQ₀ hDV₀ hU₀ hSquare ext
    hExtBound hτ hPosTimed hAccTimed
  let U₀ : P.ring := ⟨algebraMap k F U, P.ground U⟩
  have hBalance : (∑ i, coeff F N ((b i)⁻¹)) + Uext = f U₀ := by
    simpa only [map_sum, if_pos rfl] using hPotentialCoeff N le_rfl
  exact critical_triangle_no_cancellation_of_regular_positions (k := k) N q b βu
    (fun i n hn => hPositions n hn i) hU₀ hSquare U₀ Uext
    (fun he => P.potential_pole (hMem.mpr he)) hBalance

set_option maxHeartbeats 3500000 in
/-- The critical variable-time divided system contradicts the exterior
pole. The leading scalar equations supply a regular rate and regular
velocities at that place. The timed recurrence then makes all positions
regular through the first exterior degree. -/
theorem critical_triangle_timed_formal_system_false {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (N : ℕ) (hN : 0 < N) (q v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (b : Fin 3 → F⟦X⟧)
    (hLength : ∀ i, coeff F 0 (b i) ≠ 0)
    (hCenterX : (∑ i : Fin 3, coeff F 0 (q (.inl i))) = 0)
    (hCenterY : (∑ i : Fin 3, coeff F 0 (q (.inr i))) = 0)
    (hKinetic : (∑ i : Fin 3, D (coeff F 0 (q (.inl i))) * D (coeff F 0 (q (.inr i)))) = 0)
    (hSquare : ∀ i, b i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (w : k) (hw : w ≠ 0) (r : Fin 3 → F) (hr : ∀ i, r i ≠ 0)
    (hExterior : ∀ i, r i ^ 2 = algebraMap k F w * (algebraMap k F w + coeff F 0 (q (.inl i))))
    (weight : (Fin 3 ⊕ Fin 3) → Fin 3 → k)
    (hRate : coeff F 0 (v (.inl 1) - v (.inl 0)) ≠ 0)
    (hPosition : let rate := v (.inl 1) - v (.inl 0)
      let E := powerSeriesCoefficientDerivation ((coeff F 0 rate)⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (q i) - v i)
    (hAcceleration : let rate := v (.inl 1) - v (.inl 0)
      let E := powerSeriesCoefficientDerivation ((coeff F 0 rate)⁻¹ • D)
      ∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (trianglePowerSeriesForce b q i + C F (∑ j, algebraMap k F (weight i j) * (r j ^ 3)⁻¹) * X ^ N))
    (U : k)
    (hPotential : (X : F⟦X⟧) ^ (N + 1) ∣ (∑ i, (b i)⁻¹) +
      C F (∑ j, (r j)⁻¹) * X ^ N - C F (algebraMap k F U) * X ^ N) : False := by
  refine triangle_timed_formal_system_false (B := B) D hDim 0 N hN q v b hLength hCenterX hCenterY
    (fun _ => hKinetic) hSquare w hw r hr hExterior weight hRate hPosition ?_ U hPotential
  simpa only [pow_zero, one_mul] using hAcceleration

end SaariVerification
