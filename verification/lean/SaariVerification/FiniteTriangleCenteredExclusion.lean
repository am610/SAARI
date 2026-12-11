import SaariVerification.FiniteTriangleCenteredDynamics
import SaariVerification.FiniteTriangleCenteredInvariants

/-!
Exclusion of an isolated horizontal nontrue triangle from centered
four-body Newtonian equations on a finite local chart.
-/
namespace SaariVerification

open scoped BigOperators

universe u

private theorem triangle_lifted_force_scaled {A : Type*} [CommRing A]
    (u : Fin 3 → Aˣ) (s : A) (p : Fin 3 → A) (i : Fin 3) :
    triangleLiftedForce u (fun j => s * p j) i = s * triangleLiftedForce u p i := by
  fin_cases i <;> simp [triangleLiftedForce, triangleWeightedForce] <;> ring

private theorem triangle_centered_exterior_scaled {k A : Type*}
    [Field k] [CommRing A] [Algebra k A]
    (e : Fin 3 → Aˣ) (s : A) (p : Fin 3 → A) (i : Fin 3) :
    triangleCenteredExteriorForce (k := k) e (fun j => s * p j) i =
      s * triangleCenteredExteriorForce (k := k) e p i := by
  unfold triangleCenteredExteriorForce
  simp only [mul_assoc s, ← Finset.mul_sum]
  ring

set_option maxHeartbeats 7800000 in
/-- Exact circular Newtonian equations on a horizontal chart rule out
    the isolated nontrue triangle. Constant inertia and regular exterior
    forces give the required normalization of the outer separation. -/
theorem finite_nontrue_triangle_horizontal_circular_false {k A B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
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
  have hOrder := (finite_triangle_horizontal_of_regular_exterior_force f hf Dtime D d hd hzF hzR hDz m n
    hn.ne' hD u x y extX extY hSq hU' hForX hForY).1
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
  have hd₀ : d ≠ 0 := by
    obtain ⟨j, hj⟩ := hVar
    exact fun he => hj (by rw [he, Derivation.zero_apply])
  obtain ⟨a₀, ha₀⟩ := derivation_constants_of_trdeg_le_one d hd₀ hDim hDa
  obtain ⟨b₀, hb₀⟩ := derivation_constants_of_trdeg_le_one d hd₀ hDim hDb
  have hNZ (v : A) (c : k) (hv : IsUnit v) (hc : algebraMap k K c = ρ v) : c ≠ 0 := by
    intro he
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hv) (by rw [← hc, he, map_zero])
  have ha₀' := hNZ a a₀ ha ha₀
  have hb₀' := hNZ b b₀ hb hb₀
  obtain ⟨s, hS⟩ := IsAlgClosed.exists_pow_nat_eq (b₀ / a₀) (by decide : 0 < 2)
  have hs : s ≠ 0 := fun he => div_ne_zero hb₀' ha₀' (by rw [← hS, he, zero_pow (by decide : 2 ≠ 0)])
  have hEqual : s⁻¹ * b₀ = s * a₀ := by
    apply mul_left_cancel₀ hs
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, ← mul_assoc, ← pow_two, hS, div_mul_cancel₀ _ ha₀']
  let S := algebraMap k A s
  let T := algebraMap k A s⁻¹
  have hST : S * T = 1 := by rw [← map_mul, mul_inv_cancel₀ hs, map_one]
  have hp (p q : A) : (S * p) * (T * q) = p * q := by rw [mul_mul_mul_comm, hST, one_mul]
  let wPlus := ((isUnit_iff_ne_zero.mpr hs).map (algebraMap k A)).unit * ha.unit
  let wMinus := ((isUnit_iff_ne_zero.mpr (inv_ne_zero hs)).map (algebraMap k A)).unit * hb.unit
  have hA : (wPlus : A) = S * a := by rw [Units.val_mul, IsUnit.unit_spec, ha.unit_spec]
  have hB : (wMinus : A) = T * b := by rw [Units.val_mul, IsUnit.unit_spec, hb.unit_spec]
  let x' (i : Fin 3) := S * x i
  let y' (i : Fin 3) := T * y i
  let extX' (i : Fin 3) := S * extX i
  let w := -(4 * s * a₀)
  have hw : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hs) ha₀')
  have hMap (c : k) : ρ (algebraMap k A c) = algebraMap k K c := rfl
  have hOuterX : ρ (4 * (wPlus : A)) = -algebraMap k K w := by
    rw [hA, map_mul, map_mul, map_ofNat, hMap, ← ha₀]
    simp only [w, map_neg, neg_neg, map_mul, map_ofNat]
    ring
  have hOuterY : ρ (4 * (wMinus : A)) = -algebraMap k K w := by
    have he : algebraMap k K s⁻¹ * algebraMap k K b₀ = algebraMap k K s * algebraMap k K a₀ := by
      rw [← map_mul, ← map_mul, hEqual]
    rw [← hOuterX, hA, hB]
    simp only [map_mul, S, T, hMap]
    rw [show ρ a = algebraMap k K a₀ from ha₀.symm,
      show ρ b = algebraMap k K b₀ from hb₀.symm, he]
  have hx' : ∑ i, x' i = 0 := by simp only [x', ← Finset.mul_sum, hx, mul_zero]
  have hy' : ∑ i, y' i = 0 := by simp only [y', ← Finset.mul_sum, hy, mul_zero]
  have hXS (i : Fin 3) : (u i : A) ^ 2 = triangleEdgeProduct x' y' i := by
    rw [hSq]
    fin_cases i
    · change (x 1 - x 0) * (y 1 - y 0) = (S * x 1 - S * x 0) * (T * y 1 - T * y 0)
      rw [← mul_sub, ← mul_sub, hp]
    · change (x 2 - x 1) * (y 2 - y 1) = (S * x 2 - S * x 1) * (T * y 2 - T * y 1)
      rw [← mul_sub, ← mul_sub, hp]
    · change (x 0 - x 2) * (y 0 - y 2) = (S * x 0 - S * x 2) * (T * y 0 - T * y 2)
      rw [← mul_sub, ← mul_sub, hp]
  have hDmul (s : k) (v : A) : D (algebraMap k A s * v) = algebraMap k A s * D v := by
    rw [D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero]
  have hDmul₂ (s : k) (v : F) :
      Dtime (Dtime (algebraMap k F s * v)) = algebraMap k F s * Dtime (Dtime v) := by
    have he (x : F) : Dtime (algebraMap k F s * x) = algebraMap k F s * Dtime x := by
      rw [Dtime.leibniz, Dtime.map_algebraMap, smul_eq_mul, smul_zero, add_zero]
    rw [he, he]
  have hFmul (s : k) (v : A) : f (algebraMap k A s * v) = algebraMap k F s * f v := by
    rw [map_mul, f.commutes]
  have hFS (v : A) : f (S * v) = algebraMap k F s * f v := hFmul s v
  have hFT (v : A) : f (T * v) = algebraMap k F s⁻¹ * f v := hFmul s⁻¹ v
  have hDS (v : A) : D (S * v) = S * D v := hDmul s v
  have hDT (v : A) : D (T * v) = T * D v := hDmul s⁻¹ v
  have hForceX' (i : Fin 3) : Dtime (Dtime (f (x' i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x' i) + f (extX' i) := by
    simp only [x', extX', triangle_lifted_force_scaled, hFS, hDmul₂, hForX]
    ring
  have hCol (j : Fin 3) : 4 * (wMinus : A) - z ^ (2 * n) * y' j =
      T * (4 * b - z ^ (2 * n) * y j) := by rw [hB]; dsimp only [y']; ring
  have hForceY' (i : Fin 3) : Dtime (Dtime (f z ^ (2 * n) * f (y' i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y' i) +
        f (triangleCenteredExteriorForce (k := k) e (fun j => 4 * (wMinus : A) - z ^ (2 * n) * y' j) i) := by
    rw [show (fun j => 4 * (wMinus : A) - z ^ (2 * n) * y' j) =
      (fun j => T * (4 * b - z ^ (2 * n) * y j)) from funext hCol, triangle_centered_exterior_scaled]
    have he : (f z ^ (2 * n) * f (y' i)) = algebraMap k F s⁻¹ * (f z ^ (2 * n) * f (y i)) := by
      rw [show y' i = T * y i from rfl, hFT, mul_left_comm]
    rw [he, hDmul₂, hForY]
    simp only [y', triangle_lifted_force_scaled, hFT]
    change _ = _ + algebraMap k F s⁻¹ * f (extY i)
    ring
  have hInertia' : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * (∑ i, x' i * y' i) =
      algebraMap k A I := by
    simpa only [hA, hB, x', y', hp] using hI
  have hAngular' : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * (∑ i, (x' i * D (y' i) - D (x' i) * y' i)) = z ^ m * algebraMap k A L := by
    simpa only [hA, hB, x', y', hDS, hDT, hp] using hL
  have hRX (i : Fin 4) : Fin.cons (α := fun _ => A) (3 * (wPlus : A)) (fun j => x' j - ↑wPlus) i =
      S * X i := by
    rw [hA, hReprX]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ, x'] <;> ring
  have hRY (i : Fin 4) : Fin.cons (α := fun _ => A) (3 * (wMinus : A))
      (fun j => z ^ (2 * n) * y' j - ↑wMinus) i = T * Y i := by
    rw [hB, hReprY]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ, y'] <;> ring
  have hGeom' (j : Fin 3) : (e j : A) ^ 2 =
      (4 * (wPlus : A) - x' j) * (4 * (wMinus : A) - z ^ (2 * n) * y' j) := by
    rw [hExterior, hReprX, hReprY, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, Fin.cons_succ,
      hA, hB, show x' j = S * x j from rfl, show y' j = T * y j from rfl]
    calc
      _ = (4 * a - x j) * (4 * b - z ^ (2 * n) * y j) := by ring
      _ = (S * (4 * a - x j)) * (T * (4 * b - z ^ (2 * n) * y j)) := (hp _ _).symm
      _ = _ := by ring
  have hPot : (∑ i, (f z ^ n * f (u i : A))⁻¹) + (∑ j, (f (e j : A))⁻¹) =
      algebraMap k F U := by simpa only [hrF] using hPotential
  refine finite_triangle_horizontal_false (B := B) f hf Dtime D d hd hDim hz hDz m n hn
    hOrder hD u e x' y' extX' hx' hy' hXS hForceX' wPlus wMinus hForceY' (fun _ => hVar) I
    (∑ i, x' i * y' i) (∑ i, (x' i * D (y' i) - D (x' i) * y' i))
    (algebraMap k A L) (algebraMap k A U) hInertia' hAngular' ?_ w hw hOuterX hOuterY hGeom' U hPot
  simpa only [hRX, hRY, hDS, hDT, hp] using hE

end SaariVerification
