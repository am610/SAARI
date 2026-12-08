import SaariVerification.InfinityStarBalancedFrame
import SaariVerification.InfinityStarCovariantBalance
import SaariVerification.InfinityStarExactTime

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 11000000 in
/-- In the unbalanced circular coordinates of the local star chart, the
tangent order bound furnishes the angle for the exact horizontal exclusion. -/
theorem infinity_star_tangent_false_of_scaled_columns {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsFractionRing A F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : f.toRingHom = algebraMap A F)
    (D : Derivation k F F) (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (b : A) (m : ℤ) (n s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D₀ a) = f z ^ m * D (f a)) (hDz : D₀ z = z * b)
    (ω : F) (X Y : Fin 4 → A) (x y : Fin 3 → A) (p q : Aˣ) (u e : Fin 3 → Aˣ)
    (hX : X = Fin.cons (α := fun _ => A) (3 * (z ^ (2 * n) * (p : A)))
      (fun i => x i - z ^ (2 * n) * (p : A)))
    (hY : Y = Fin.cons (α := fun _ => A) (3 * (q : A))
      (fun i => z ^ (2 * (n + s)) * y i - (q : A)))
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (pivot : Fin 3)
    (hVar : ∃ i, d₀ (IsLocalRing.residue A (x i) / IsLocalRing.residue A (x pivot)) ≠ 0)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) (I J E U₀ : k) :
    let Z := f z
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    let U (i : Fin 4) := Z ^ (-(n : ℤ)) * f (X i)
    let V (i : Fin 4) := Z ^ (-(n : ℤ)) * f (Y i)
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 → W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, P (P (U i)) = ∑ j, (U j - U i) * W i j ^ 3) →
    (∀ i, M (M (V i)) = ∑ j, (V j - V i) * W i j ^ 3) →
    (∑ i, U i * V i) = algebraMap k F I →
    (∑ i, (U i * M (V i) - P (U i) * V i)) = algebraMap k F J →
    (∑ i, P (U i) * M (V i)) = algebraMap k F E →
    (∑ i, l i) + (∑ i, Z ^ n * f (e i : A)) = algebraMap k F U₀ → False := by
  intro Z P M U V l hOuter h01 h12 h20 hFX hFY hI hJ hE hU
  have hf' : Function.Injective f := by
    change Function.Injective f.toRingHom
    rw [hf]
    exact IsFractionRing.injective A F
  have hNZ : Z ≠ 0 := (map_ne_zero_iff f hf').mpr hz.ne_zero
  have hLog : Z ^ m * D Z / Z ∈ f.toRingHom.range := by
    change f z ^ m * D (f z) / f z ∈ f.toRingHom.range
    rw [← hD, hDz, map_mul, mul_comm, mul_div_cancel_right₀ _ hNZ]
    exact ⟨b, rfl⟩
  obtain ⟨⟨c, hc⟩, hOrder⟩ := infinity_star_tangent_order_in_regular_center_frame
    f hf D hz m n s hs ω X Y x y p q u e hX hY hSq W hSym
      (fun a => ⟨D₀ a, hD a⟩) hLog hOuter h01 h12 h20 hFX hFY
  let θ := ω + (n : F) * (D Z / Z)
  let a : ℤ := -(n : ℤ)
  let d : ℤ := n
  let m' := m.toNat
  have hm₀ : 0 < m := by omega
  have hm' : 0 < m' := by dsimp only [m']; omega
  have hCast : (m' : ℤ) = m := Int.toNat_of_nonneg hm₀.le
  have hD' (a : A) : f (D₀ a) = Z ^ m' * D (f a) := by rw [← zpow_natCast, hCast]; exact hD a
  have hAngle : f c = Z ^ m' * θ := by rw [← zpow_natCast, hCast]; exact hc
  let X' := Fin.cons (α := fun _ => F) (3 * f (p : A))
      (fun i => Z ^ (-(2 * (n : ℤ))) * f (x i) - f (p : A))
  let Y' := Fin.cons (α := fun _ => F) (3 * f (q : A))
      (fun i => Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y i) - f (q : A))
  have hCancel : Z ^ (-(2 * (n : ℤ))) * Z ^ (2 * n) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hNZ, show -(2 * (n : ℤ)) + ((2 * n : ℕ) : ℤ) = 0 by push_cast; omega, zpow_zero]
  have hXR (i : Fin 4) : Z ^ a * U i = X' i := by
    change Z ^ a * (Z ^ a * f (X i)) = _
    rw [← mul_assoc, ← zpow_add₀ hNZ, show a + a = -(2 * (n : ℤ)) by dsimp only [a]; omega, hX]
    refine Fin.cases ?_ (fun j => ?_) i
    · change Z ^ (-(2 * (n : ℤ))) * f (3 * (z ^ (2 * n) * (p : A))) = 3 * f (p : A)
      simp only [map_mul, map_pow, map_ofNat, ← show f z = Z from rfl]
      linear_combination 3 * f (p : A) * hCancel
    · change Z ^ (-(2 * (n : ℤ))) * f (x j - z ^ (2 * n) * (p : A)) =
        Z ^ (-(2 * (n : ℤ))) * f (x j) - f (p : A)
      simp only [map_sub, map_mul, map_pow, ← show f z = Z from rfl]
      linear_combination -(f (p : A)) * hCancel
  have hYR (i : Fin 4) : Z ^ d * V i = Y' i := by
    change Z ^ d * (Z ^ a * f (Y i)) = _
    rw [← mul_assoc, ← zpow_add₀ hNZ, show d + a = 0 by dsimp only [d, a]; omega, zpow_zero, one_mul, hY]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * (q : A)) = 3 * f (q : A)
      rw [map_mul, map_ofNat]
    · change f (z ^ (2 * (n + s)) * y j - (q : A)) = Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y j) - f (q : A)
      rw [show 2 * ((n : ℤ) + (s : ℤ)) = ((2 * (n + s) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, map_sub, map_mul, map_pow]
  have hForce (v w : Fin 4 → F) (j : ℤ) (κ : F)
      (hr : ∀ i, Z ^ j * v i = w i)
      (hF : ∀ i, D (D (v i) + κ * v i) + κ * (D (v i) + κ * v i) = ∑ l, (v l - v i) * W i l ^ 3) :
      let Q (a : F) := D a + (κ - (j : F) * (D Z / Z)) * a
      ∀ i, Q (Q (w i)) = ∑ l, (w l - w i) * W i l ^ 3 := by
    intro Q i
    have h := scaled_circular_acceleration D Z hNZ 0 j κ (v i)
    dsimp only at h
    simp only [zpow_zero, one_smul, one_mul, zero_mul, mul_zero, sub_zero, Int.cast_zero, zero_add] at h
    change Q (Q (Z ^ j * v i)) = Z ^ j * (D (D (v i) + κ * v i) + κ * (D (v i) + κ * v i)) at h
    rw [hr i] at h
    rw [h, hF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← hr l, ← hr i]
    ring
  obtain ⟨hI', hJ', hE'⟩ := infinity_star_covariant_balance D Z hNZ n ω U V
  let P' (v : F) := D v + θ * v
  let M' (v : F) := D v + (-θ) * v
  change (∑ i, (Z ^ a * U i) * (Z ^ d * V i)) = (∑ i, U i * V i) at hI'
  change (∑ i, ((Z ^ a * U i) * M' (Z ^ d * V i) - P' (Z ^ a * U i) * (Z ^ d * V i))) =
    (∑ i, (U i * M (V i) - P (U i) * V i)) at hJ'
  change (∑ i, P' (Z ^ a * U i) * M' (Z ^ d * V i)) = (∑ i, P (U i) * M (V i)) at hE'
  simp only [hXR, hYR] at hI' hJ' hE'
  refine infinity_star_tangent_false_in_balanced_frame (B₀ := B₀) f hf' D D₀ d₀ hd₀ hDim hz c b θ
    m' n s hm' hs hD' hDz hAngle p q u e x y hx hy hSq pivot hVar W hSym I J E U₀
    hOuter h01 h12 h20 ?_ ?_ (hI'.trans hI) (hJ'.trans hJ) (hE'.trans hE) hU
  · simpa only [a, θ, Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add] using hForce U X' a ω hXR hFX
  · have hNeg : -ω - (d : F) * (D Z / Z) = -θ := by dsimp only [d, θ]; push_cast; ring
    simpa only [hNeg] using hForce V Y' d (-ω) hYR hFY

end SaariVerification
