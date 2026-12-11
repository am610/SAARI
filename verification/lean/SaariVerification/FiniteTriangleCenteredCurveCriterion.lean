import SaariVerification.FiniteTriangleNewtonianResidueExclusion
import SaariVerification.FiniteTriangleCenteredDynamics
import SaariVerification.FiniteTriangleCenteredInvariants

/-!
Exclusion of an isolated horizontal nontrue triangle from centered
four-body Newtonian equations on a finite local chart.
-/
namespace SaariVerification

open scoped BigOperators

universe u

set_option maxHeartbeats 6000000 in
/-- The horizontal isolated nontrue triangle is impossible for the
centered Newtonian equations if their leading data imply the residue
curve bound over the differential constants. -/
theorem finite_nontrue_triangle_horizontal_circular_false_of_curve_criterion {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (r : Fin 3 → A) (hNonzero : ∀ i, r i ≠ 0)
    (hZero : ∀ i, IsLocalRing.residue A (r i) = 0)
    (hLarge : ∀ i j : Fin 3, i ≠ j → IsUnit (X i.succ - X j.succ))
    (hLengths : ∀ i, r i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i)
    (e : Fin 3 → Aˣ)
    (hExterior : ∀ i : Fin 3, (e i : A) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ))
    (hVar : ∃ j, d (IsLocalRing.residue A (e j : A)) ≠ 0)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹)
    (h01 : W (Fin.succ 0) (Fin.succ 1) = (f (r 0))⁻¹)
    (h12 : W (Fin.succ 1) (Fin.succ 2) = (f (r 1))⁻¹)
    (h20 : W (Fin.succ 2) (Fin.succ 0) = (f (r 2))⁻¹)
    (hForceX : ∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3)
    (hForceY : ∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3)
    (I L U : k) (hI₀ : I ≠ 0)
    (hInertia : (∑ i, f (X i) * f (Y i)) = algebraMap k F I)
    (hAngular : (∑ i, (f (X i) * Dtime (f (Y i)) - Dtime (f (X i)) * f (Y i))) = algebraMap k F L)
    (hKinetic : (∑ i, Dtime (f (X i)) * Dtime (f (Y i))) = algebraMap k F U)
    (hPotential : (∑ i, (f (r i))⁻¹) + (∑ j, (f (e j : A))⁻¹) = algebraMap k F U)
    (hCurve : let ρ := IsLocalRing.residue A
      let a := algebraMap k A (3 : k)⁻¹ * X 0
      let b := algebraMap k A (3 : k)⁻¹ * Y 0
      ∀ (n : ℕ) (u : Fin 3 → Aˣ) (x y : Fin 3 → A),
        let β (i : Fin 3) := ρ (u i : A)
        let x' := ρ ∘ x
        let y' := ρ ∘ y
        0 < n → 3 * n ≤ 2 * m → IsUnit a → d (ρ a) = 0 →
        (∀ i, r i = z ^ n * (u i : A)) →
        (∀ i : Fin 3, x i = X i.succ + a) →
        (∀ i : Fin 3, z ^ (2 * n) * y i = Y i.succ + b) →
        (∑ i, x' i) = 0 → (∑ i, y' i) = 0 →
        (∀ i, β i ^ 2 = triangleEdgeProduct x' y' i) → (∑ i, (β i)⁻¹) = 0 →
        (3 * n = 2 * m → (∑ i, d (x' i) * d (y' i)) = 0) →
        (∀ i, d (d (x' i)) = if 3 * n = 2 * m then triangleNewtonForce β x' i else 0) →
        (∀ i, d (d (y' i)) = if 3 * n = 2 * m then triangleNewtonForce β y' i else 0) →
        (3 * n < 2 * m → ∃ i, d (x' i) ≠ 0) →
        Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    : False := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  let a := algebraMap k A (3 : k)⁻¹ * X 0
  let b := algebraMap k A (3 : k)⁻¹ * Y 0
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzR : ρ z = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hU : (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ j, (↑(e j)⁻¹ : A), ?_⟩
    change f (algebraMap k A U - ∑ j, (↑(e j)⁻¹ : A)) = _
    simp only [map_sub, map_sum, map_units_inv, f.commutes]
    exact (eq_sub_of_add_eq hPotential).symm
  obtain ⟨n, u, x, y, hn, hu, hx, hy, hReprX, hReprY, hSq⟩ :=
    finite_nontrue_triangle_centered_coordinates (k := k) f.toRingHom hf hz X Y hX hY
      r hNonzero hZero hLarge hLengths hU
  change X = Fin.cons (α := fun _ => A) (3 * a) (fun j => x j - a) at hReprX
  change Y = Fin.cons (α := fun _ => A) (3 * b) (fun j => z ^ (2 * n) * y j - b) at hReprY
  have hrF (i : Fin 3) : f (r i) = f z ^ n * f (u i : A) := by rw [hu, map_mul, map_pow]
  have hXrep : X = Fin.cons (α := fun _ => A) (3 * a) (fun j => z ^ (0 : ℕ) * x j - a) := by
    simpa only [pow_zero, one_mul] using hReprX
  obtain ⟨hAccA, hDX⟩ := finite_nontrue_triangle_centered_acceleration f Dtime hzF n 0 (by omega) u e
    X x a hXrep W hSym hExt (by rw [← hrF]; exact h01) (by rw [← hrF]; exact h12)
    (by rw [← hrF]; exact h20) hForceX
  obtain ⟨hAccB, hDY⟩ := finite_nontrue_triangle_centered_acceleration f Dtime hzF n (2 * n) (by omega) u e
    Y y b hReprY W hSym hExt (by rw [← hrF]; exact h01) (by rw [← hrF]; exact h12)
    (by rw [← hrF]; exact h20) hForceY
  let extX := triangleCenteredExteriorForce (k := k) e (fun j => 4 * a - x j)
  let extY := triangleCenteredExteriorForce (k := k) e (fun j => 4 * b - z ^ (2 * n) * y j)
  have hForX (i : Fin 3) : Dtime (Dtime (f (x i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (extX i) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using hDX i
  have hForY (i : Fin 3) : Dtime (Dtime (f z ^ (2 * n) * f (y i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i) := by
    simpa only [show 3 * n - 2 * n = n by omega] using hDY i
  have hU' : (∑ i, (f z ^ n * f (u i : A))⁻¹) ∈ f.toRingHom.range := by
    simpa only [hrF] using hU
  obtain ⟨hOrder, hLeadU, hLeadX, hLeadY⟩ :=
    finite_triangle_horizontal_of_regular_exterior_force f hf Dtime D d hd hzF hzR hDz m n
      hn.ne' hD u x y extX extY hSq hU' hForX hForY
  obtain ⟨hI, hL, hE⟩ := horizontal_triangle_centered_invariants f hf Dtime D hDz m n hD
    X Y x y a b hx hy hReprX hReprY I L U hInertia hAngular hKinetic
  have hOuterAcc (v : A) (c : Fin 3 → A)
      (he : Dtime (Dtime (f v)) = -(algebraMap k F (3 : k)⁻¹ *
        (∑ j, f (c j * (↑(e j)⁻¹ : A) ^ 3)))) : Dtime (Dtime (f v)) ∈ f.toRingHom.range := by
    refine ⟨-(algebraMap k A (3 : k)⁻¹ * (∑ j, c j * (↑(e j)⁻¹ : A) ^ 3)), ?_⟩
    change f (-(algebraMap k A (3 : k)⁻¹ * (∑ j, c j * (↑(e j)⁻¹ : A) ^ 3))) = _
    simpa only [map_neg, map_mul, map_sum, f.commutes] using he.symm
  obtain ⟨ha, hb, hDa, hDb⟩ := horizontal_triangle_outer_residues_constant f hf Dtime D d hd
    hzF hzR hDz m n (by omega) hn hD a b _ I hI₀ hI (hOuterAcc a _ hAccA) (hOuterAcc b _ hAccB)
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let wA := -(4 * ρ a)
  let wB := -(4 * ρ b)
  have hNZ (v : A) (hv : IsUnit v) : -(4 * ρ v) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by norm_num)
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hv))
  have hConstant (v : A) (hv : d (ρ v) = 0) : d (-(4 * ρ v)) = 0 := by
    rw [map_neg, d.leibniz, hv, show d (4 : K) = 0 from d.map_natCast 4]
    simp only [smul_zero, add_zero, neg_zero]
  let wPlus := ha.unit
  let wMinus := hb.unit
  have hA : (wPlus : A) = a := ha.unit_spec
  have hB : (wMinus : A) = b := hb.unit_spec
  have hOuterX : ρ (4 * (wPlus : A)) = -wA := by
    rw [hA, map_mul, map_ofNat, show -wA = 4 * ρ a from neg_neg _]
  have hOuterY : ρ (4 * (wMinus : A)) = -wB := by
    rw [hB, map_mul, map_ofNat, show -wB = 4 * ρ b from neg_neg _]
  have hGeometry (j : Fin 3) : (e j : A) ^ 2 =
      (4 * (wPlus : A) - x j) * (4 * (wMinus : A) - z ^ (2 * n) * y j) := by
    rw [hExterior, hReprX, hReprY, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, Fin.cons_succ, hA, hB]
    ring
  have hPot : (∑ i, (f z ^ n * f (u i : A))⁻¹) + (∑ j, (f (e j : A))⁻¹) =
      algebraMap k F U := by simpa only [hrF] using hPotential
  have hInner (hCritical : 3 * n = 2 * m) : (∑ i, d (ρ (x i)) * d (ρ (y i))) = 0 := by
    obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := horizontal_triangle_center_velocity_dvd D hDz n m (by omega)
      wPlus wMinus I (∑ i, x i * y i) (∑ i, (x i * D (y i) - D (x i) * y i))
      (algebraMap k A L) (by simpa only [hA, hB] using hI) (by simpa only [hA, hB] using hL)
    exact horizontal_triangle_kinetic_residue_zero D d hd hz.ne_zero hzR hDz n m (by omega) x y hx hy
      wPlus wMinus v w (algebraMap k A U) hv hw (by simpa only [hA, hB, ← hReprX, ← hReprY] using hE)
  have hOuterGeom (i : Fin 3) : ρ (e i : A) ^ 2 = wB * (wA + ρ (x i)) := by
    calc
      _ = (ρ (4 * (wPlus : A)) - ρ (x i)) *
          (ρ (4 * (wMinus : A)) - ρ z ^ (2 * n) * ρ (y i)) := by
        simpa only [map_pow, map_mul, map_sub] using congrArg ρ (hGeometry i)
      _ = _ := by
        rw [hOuterX, hOuterY, hzR, zero_pow (show 2 * n ≠ 0 by omega), zero_mul, sub_zero]
        ring
  have hPosition : ∃ i, d (ρ (x i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hVar
    refine ⟨i, fun hZero => ?_⟩
    have h := congrArg d (hOuterGeom i)
    rw [pow_two, d.leibniz, d.leibniz, map_add, hConstant a hDa, hConstant b hDb, hZero] at h
    simp only [smul_zero, smul_eq_mul, add_zero] at h
    have hD : ((2 : K) * ρ (e i : A)) * d (ρ (e i : A)) = 0 := by linear_combination h
    have hUnit : ρ (e i : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e i).isUnit
    exact hi ((mul_eq_zero.mp hD).resolve_left (mul_ne_zero (by norm_num) hUnit))
  have hDim : Algebra.trdeg (derivationConstantSubfield d) K ≤ 1 := by
    have hzR' : IsLocalRing.residue A z = 0 := hzR
    apply hCurve n u x y hn hOrder ha hDa hu
    · intro i
      have he := congrFun hReprX i.succ
      simp only [Fin.cons_succ] at he
      exact (eq_sub_iff_add_eq.mp he).symm
    · intro i
      have he := congrFun hReprY i.succ
      simp only [Fin.cons_succ] at he
      exact (eq_sub_iff_add_eq.mp he).symm
    · change ∑ i, ρ (x i) = 0
      rw [← map_sum, hx, map_zero]
    · change ∑ i, ρ (y i) = 0
      rw [← map_sum, hy, map_zero]
    · intro i
      simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSq i)
    · exact hLeadU
    · exact hInner
    · intro i
      by_cases he : 3 * n = 2 * m
      · simpa only [if_pos he, show 2 * m - 3 * n = 0 by omega, pow_zero, one_mul] using hLeadX i
      · simpa only [if_neg he, hzR', zero_pow (show 2 * m - 3 * n ≠ 0 by omega), zero_mul] using hLeadX i
    · intro i
      by_cases he : 3 * n = 2 * m
      · simpa only [if_pos he, show 2 * m - 3 * n = 0 by omega, pow_zero, one_mul] using hLeadY i
      · simpa only [if_neg he, hzR', zero_pow (show 2 * m - 3 * n ≠ 0 by omega), zero_mul] using hLeadY i
    · exact fun _ => hPosition
  refine finite_triangle_horizontal_false_over_residue_constants (B := B)
    f hf Dtime D d hd hDim hz hDz m n hn hOrder hD u e x y extX hx hy hSq hForX wPlus wMinus
    ?_ (fun _ => hVar) I (∑ i, x i * y i) (∑ i, (x i * D (y i) - D (x i) * y i))
    (algebraMap k A L) (algebraMap k A U) ?_ ?_ ?_ wA wB (hNZ a ha) (hNZ b hb)
    (hConstant a hDa) (hConstant b hDb) hOuterX hOuterY hGeometry U hPot
  · simpa only [hB] using hForY
  · simpa only [hA, hB] using hI
  · simpa only [hA, hB] using hL
  · simpa only [hA, hB, ← hReprX, ← hReprY] using hE

end SaariVerification
