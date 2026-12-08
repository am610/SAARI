import SaariVerification.FiniteTriangleCenteredDynamics

namespace SaariVerification

open scoped BigOperators

universe u

set_option maxHeartbeats 4000000 in
/-- With an isolated nontrue triangle, physical time cannot preserve
the valuation ring. Both divided leading internal forces would vanish. -/
theorem finite_nontrue_triangle_physical_time_not_regular {k A F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    {z : A} (hz : Irreducible z)
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (r : Fin 3 → A) (hNonzero : ∀ i, r i ≠ 0)
    (hZero : ∀ i, IsLocalRing.residue A (r i) = 0)
    (hLarge : ∀ i j : Fin 3, i ≠ j → IsUnit (X i.succ - X j.succ))
    (hLengths : ∀ i, r i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i)
    (e : Fin 3 → Aˣ)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹)
    (h01 : W (Fin.succ 0) (Fin.succ 1) = (f (r 0))⁻¹)
    (h12 : W (Fin.succ 1) (Fin.succ 2) = (f (r 1))⁻¹)
    (h20 : W (Fin.succ 2) (Fin.succ 0) = (f (r 2))⁻¹)
    (hForceX : ∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3)
    (hForceY : ∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3)
    (U : k)
    (hPotential : (∑ i, (f (r i))⁻¹) + (∑ j, (f (e j : A))⁻¹) = algebraMap k F U)
    (hRegular : ∀ a, Dtime (f a) ∈ f.toRingHom.range) : False := by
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
  obtain ⟨n, u, x, y, hn, hu, _, _, hReprX, hReprY, hSq⟩ :=
    finite_nontrue_triangle_centered_coordinates (k := k) f.toRingHom hf hz X Y hX hY
      r hNonzero hZero hLarge hLengths hU
  change X = Fin.cons (α := fun _ => A) (3 * a) (fun j => x j - a) at hReprX
  change Y = Fin.cons (α := fun _ => A) (3 * b) (fun j => z ^ (2 * n) * y j - b) at hReprY
  have hrF (i : Fin 3) : f (r i) = f z ^ n * f (u i : A) := by rw [hu, map_mul, map_pow]
  have hXrep : X = Fin.cons (α := fun _ => A) (3 * a) (fun j => z ^ (0 : ℕ) * x j - a) := by
    simpa only [pow_zero, one_mul] using hReprX
  obtain ⟨_, hDX⟩ := finite_nontrue_triangle_centered_acceleration f Dtime hzF n 0 (by omega) u e
    X x a hXrep W hSym hExt (by rw [← hrF]; exact h01) (by rw [← hrF]; exact h12)
    (by rw [← hrF]; exact h20) hForceX
  obtain ⟨_, hDY⟩ := finite_nontrue_triangle_centered_acceleration f Dtime hzF n (2 * n) (by omega) u e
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
  have hAcc (a : A) : Dtime (Dtime (f a)) ∈ f.toRingHom.range := by
    obtain ⟨b, hb⟩ := hRegular a
    change f b = Dtime (f a) at hb
    rw [← hb]
    exact hRegular b
  have hVanishing (a force external : A) (p : ℕ) (hp : p ≠ 0)
      (he : Dtime (Dtime (f a)) = (f z ^ p)⁻¹ * f force + f external) : ρ force = 0 := by
    obtain ⟨b, hb⟩ := hAcc a
    change f b = Dtime (Dtime (f a)) at hb
    have hFactor : force = z ^ p * (b - external) := by
      apply hf
      rw [map_mul, map_pow, map_sub, hb, he, add_sub_cancel_right,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hzF), one_mul]
    rw [hFactor, map_mul, map_pow, hzR, zero_pow hp, zero_mul]
  letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hSquare (i : Fin 3) : β i ^ 2 = triangleEdgeProduct (ρ ∘ x) (ρ ∘ y) i := by
    simpa only [β, map_pow, map_triangle_edge_product] using congrArg ρ (hSq i)
  apply triangle_newton_force_kernel_false β (ρ ∘ x) (ρ ∘ y) hβ hSquare
  · intro i
    rw [← triangle_lifted_force_residue]
    exact hVanishing (x i) (triangleLiftedForce u x i) (extX i) (3 * n) (by omega) (hForX i)
  · intro i
    rw [← triangle_lifted_force_residue]
    apply hVanishing (z ^ (2 * n) * y i) (triangleLiftedForce u y i) (extY i) n hn.ne'
    simpa only [map_mul, map_pow] using hForY i

end SaariVerification
