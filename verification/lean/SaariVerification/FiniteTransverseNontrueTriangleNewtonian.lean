import SaariVerification.FiniteTransverseNontrueTriangleScaled
import SaariVerification.FiniteTriangleCenteredDynamics

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3500 in
set_option maxHeartbeats 5400000 in
/-- At a finite transverse nontrue triangle, the signed-length order is
half the physical-time order. The exact centered equations retain the
exterior forces and recover the original circular columns. -/
theorem finite_transverse_nontrue_triangle_centered_newtonian {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (c : K⟦X⟧ˣ) (X Y : Fin 4 → K⟦X⟧) (r : Fin 3 → K⟦X⟧)
    (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, IsLocalRing.residue K⟦X⟧ (r i) = 0)
    (hLarge : ∀ i j : Fin 3, i ≠ j → IsUnit (X i.succ - X j.succ))
    (hLengths : ∀ i, r i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i)
    (e : Fin 3 → K⟦X⟧ˣ) (W : Fin 4 → Fin 4 → K⸨X⸩) (hSym : ∀ i j, W i j = W j i) :
    let A := K⟦X⟧
    let F := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : F := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * f (c : A)) (0 : Derivation k K K)
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹) →
    W 1 2 = (f (r 0))⁻¹ → W 2 3 = (f (r 1))⁻¹ → W 3 1 = (f (r 2))⁻¹ →
    (∀ i, D (D (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, D (D (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    let wX := algebraMap k A (3 : k)⁻¹ * X 0
    let wY := algebraMap k A (3 : k)⁻¹ * Y 0
    ∃ (n : ℕ) (u : Fin 3 → Aˣ) (x y : Fin 3 → A), 0 < n ∧ 2 * n = N ∧
      (∀ i, r i = z ^ n * (u i : A)) ∧
      (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
      X = Fin.cons (α := fun _ => A) (3 * wX) (fun j => x j - wX) ∧
      Y = Fin.cons (α := fun _ => A) (3 * wY) (fun j => z ^ (2 * n) * y j - wY) ∧
      (∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) ∧
      (∀ i, D (D (f (x i))) = (t ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) +
        f (triangleCenteredExteriorForce (k := k) e (fun j => 4 * wX - x j) i)) ∧
      (∀ i, D (D (f (z ^ (2 * n) * y i))) = (t ^ n)⁻¹ * f (triangleLiftedForce u y i) +
        f (triangleCenteredExteriorForce (k := k) e (fun j => 4 * wY - z ^ (2 * n) * y j) i)) := by
  intro A F z f t D hPotential hExt h01 h12 h20 hForceX hForceY wX wY
  let g : A →ₐ[k] F := { toRingHom := f, commutes' := fun _ => rfl }
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hz : Irreducible z := PowerSeries.X_irreducible
  have ht : f z = t := PowerSeries.coe_X
  have htf : g z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  obtain ⟨n, u, x, y, hn, hr, hx, hy, hX', hY', hSquare⟩ :=
    finite_nontrue_triangle_centered_coordinates (k := k) f hf hz X Y hX hY r
      hNonzero hZero hLarge hLengths hPotential
  have hXRep : X = Fin.cons (α := fun _ => A) (3 * wX) (fun j => z ^ (0 : ℕ) * x j - wX) := by
    simpa only [pow_zero, one_mul] using hX'
  have hYRep : Y = Fin.cons (α := fun _ => A) (3 * wY) (fun j => z ^ (2 * n) * y j - wY) := hY'
  have hOp (i : Fin 3) : (f (r i))⁻¹ = (g z ^ n * g (u i : A))⁻¹ := by rw [hr i, map_mul f, map_pow f]; rfl
  have hXX := (finite_nontrue_triangle_centered_acceleration g D htf n 0 (Nat.zero_le _) u e
    X x wX hXRep W hSym hExt (h01.trans (hOp 0)) (h12.trans (hOp 1)) (h20.trans (hOp 2)) hForceX).2
  have hYY := (finite_nontrue_triangle_centered_acceleration g D htf n (2 * n) (by omega) u e
    Y y wY hYRep W hSym hExt (h01.trans (hOp 0)) (h12.trans (hOp 1)) (h20.trans (hOp 2)) hForceY).2
  let eX (i : Fin 3) := triangleCenteredExteriorForce (k := k) e (fun j => 4 * wX - z ^ (0 : ℕ) * x j) i
  let eY (i : Fin 3) := triangleCenteredExteriorForce (k := k) e (fun j => 4 * wY - z ^ (2 * n) * y j) i
  have ht' : g z = t := ht
  have hForceX' (i : Fin 3) : D (D (f (x i))) =
      (t ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (eX i) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero, ht', eX] using hXX i
  have hForceY' (i : Fin 3) : D (D (f (z ^ (2 * n) * y i))) =
      (t ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (eY i) := by
    have hSub : 3 * n - 2 * n = n := by omega
    rw [map_mul f (z ^ (2 * n)) (y i), map_pow f z (2 * n), ht]
    simpa only [ht', hSub] using hYY i
  have hPot : (∑ i, (f (z ^ n * (u i : A)))⁻¹) ∈ f.range := by simpa only [← hr] using hPotential
  exact ⟨n, u, x, y, hn,
    finite_transverse_nontrue_triangle_time_order_of_scaled_forces (k := k) N n hn
      c u x y eX eY hx hSquare hPot hForceX' hForceY',
    hr, hx, hy, hX', hY', hSquare,
    fun i => by simpa only [eX, pow_zero, one_mul] using hForceX' i, hForceY'⟩

/-- The signed-length orders of a finite transverse nontrue triangle. -/
theorem finite_transverse_nontrue_triangle_time_order_of_newtonian {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (c : K⟦X⟧ˣ) (X Y : Fin 4 → K⟦X⟧) (r : Fin 3 → K⟦X⟧)
    (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, IsLocalRing.residue K⟦X⟧ (r i) = 0)
    (hLarge : ∀ i j : Fin 3, i ≠ j → IsUnit (X i.succ - X j.succ))
    (hLengths : ∀ i, r i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i)
    (e : Fin 3 → K⟦X⟧ˣ) (W : Fin 4 → Fin 4 → K⸨X⸩) (hSym : ∀ i j, W i j = W j i) :
    let A := K⟦X⟧
    let F := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : F := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * f (c : A)) (0 : Derivation k K K)
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹) →
    W 1 2 = (f (r 0))⁻¹ → W 2 3 = (f (r 1))⁻¹ → W 3 1 = (f (r 2))⁻¹ →
    (∀ i, D (D (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, D (D (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    ∃ (n : ℕ) (u : Fin 3 → Aˣ), 0 < n ∧ 2 * n = N ∧ ∀ i, r i = z ^ n * (u i : A) := by
  intro A F z f t D hPotential hExt h01 h12 h20 hForceX hForceY
  obtain ⟨n, u, _, _, hn, hN, hr, _⟩ :=
    finite_transverse_nontrue_triangle_centered_newtonian (k := k) N c X Y r
      hX hY hNonzero hZero hLarge hLengths e W hSym hPotential hExt h01 h12 h20 hForceX hForceY
  exact ⟨n, u, hn, hN, hr⟩

end

end SaariVerification
