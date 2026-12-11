import SaariVerification.InfinityAdjacentExactTime
import SaariVerification.InfinityAdjacentTangentOrder

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 14700000 in
/-- On the oriented four-pole chart the force orders give the regular
rotation and positive time scale required by the exact horizontal
exclusion. -/
theorem infinity_adjacent_false_of_weighted_tangent_chart {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsFractionRing A F] [IsScalarTower k A F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (D : Derivation k F F) (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (b : A) (m : ℤ) (s n : ℕ) (hs : 0 < s) (hn : 0 < n)
    (ω : F) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → A) (u v : Aˣ) (r : Fin 4 → Aˣ)
    (U : k) (hU : U ≠ 0) (W : Fin 4 → Fin 4 → F) :
    let ρ := IsLocalRing.residue A
    let f := algebraMap A F
    let q := 2 * (s + n)
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ a, f (D₀ a) = f z ^ m * D (f a)) → D₀ z = z * b →
    IsUnit (x 1 - x 0) → IsUnit (y 2 - y 0) →
    (x 1 - x 0) * (y 1 - y 0) = z ^ q * (u : A) ^ 2 →
    (x 2 - x 0) * (y 2 - y 0) = z ^ q * (v : A) ^ 2 →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ (x i) * ρ (y i)) = 0 →
    (∀ i : Fin 4, let p := (![ (1, 2), (3, 0), (3, 1), (3, 2)] : Fin 4 → Fin 4 × Fin 4) i
      (r i : A) ^ 2 = (x p.1 - x p.2) * (y p.1 - y p.2)) →
    (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ s * (algebraMap k A U - z ^ n * (∑ i, (↑(r i)⁻¹ : A))) →
    w 0 1 = (↑u⁻¹ : A) → w 1 0 = w 0 1 → w 0 2 = (↑v⁻¹ : A) → w 2 0 = w 0 2 →
    (∀ i l, (i, l) ∉ ({(0, 1), (1, 0), (0, 2), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      z ^ (s + n) ∣ w i l) →
    (∃ i, d₀ (ρ (r i : A) / ρ (r 0 : A)) ≠ 0) →
    (∀ i l, W i l = f z ^ (-(s : ℤ)) * f (w i l)) →
    (∀ i, P (P (X i)) = ∑ l, (X l - X i) * W i l ^ 3) →
    (∀ i, M (M (Y i)) = ∑ l, (Y l - Y i) * W i l ^ 3) → False := by
  intro ρ f q X Y P M hD hDz hx₀ hy₀ hSq₀ hSq₁ hx hy hI hSqR hPot h01 h10 h02 h20 hWeak hVar hW hX hY
  letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
  obtain ⟨a, _, hA⟩ := infinity_adjacent_divided_small_component z _ _ q u hx₀ hSq₀
  obtain ⟨a', _, hA'⟩ := infinity_adjacent_divided_small_component z _ _ q v hy₀ (by rwa [mul_comm])
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
  have hq : q ≠ 0 := by dsimp [q]; omega
  have hY₁ : ρ (y 1) = ρ (y 0) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow hq, zero_mul] using congrArg ρ hA
  have hX₂ : ρ (x 2) = ρ (x 0) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow hq, zero_mul] using congrArg ρ hA'
  have hXdiff : ρ (x 1) - ρ (x 0) ≠ 0 := by
    rw [← map_sub]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hx₀
  have hYdiff : ρ (y 2) - ρ (y 0) ≠ 0 := by
    rw [← map_sub]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hy₀
  obtain ⟨_, hx₃, _⟩ := infinity_adjacent_relative_inertia (ρ ∘ x) (ρ ∘ y)
    (by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ hx)
    (by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ hy)
    hI hY₁ hX₂ hXdiff hYdiff
  have hReg (a : A) : f z ^ m * D (f a) ∈ f.range := ⟨D₀ a, hD a⟩
  have hTan : f z ^ m * D (f z) = f (z * b) := (hD z).symm.trans (congrArg f hDz)
  obtain ⟨⟨c, hc⟩, hTime⟩ := infinity_adjacent_tangent_order_of_weighted_newton D hz m s n hs hn b ω x w W
    a' u⁻¹ hReg hTan hA' hx₀ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hx₃) h01 h10 hWeak hW hX
  let m₀ := m.toNat
  have hm : (m₀ : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hOrder : 3 * s + q ≤ 2 * m₀ := by
    have he : ((3 * s + q : ℕ) : ℤ) ≤ ((2 * m₀ : ℕ) : ℤ) := by
      simpa only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hm] using hTime
    exact_mod_cast he
  let j := 2 * m₀ - (3 * s + q)
  have hj : 2 * m₀ = 3 * s + (j + q) := by dsimp only [j]; omega
  have hD' (a : A) : f (D₀ a) = f z ^ m₀ * D (f a) := by
    rw [← zpow_natCast, hm]
    exact hD a
  have hc' : f c = f z ^ m₀ * ω := by
    rw [← zpow_natCast, hm]
    exact hc
  have hWeak' (i l : Fin 4) (h : (i, l) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} :
      Finset (Fin 4 × Fin 4))) : z ^ (s + n) ∣ w i l := by
    apply hWeak
    intro he
    have hd : Disjoint ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} : Finset (Fin 4 × Fin 4))
        {(0, 1), (1, 0), (0, 2), (2, 0)} := by decide
    exact Finset.disjoint_left.mp hd h he
  exact infinity_adjacent_false_after_exact_time (B₀ := B₀) (IsScalarTower.toAlgHom k A F)
    (IsFractionRing.injective A F) D D₀ d₀ hd₀ hDim hz c b ω s n m₀ j hs hn hj hD' hDz hc'
    x y w u v r U hU W hx₀ hy₀ hSq₀ hSq₁ hx hy hI hSqR hPot h01 h10 h02 h20 hWeak' hVar hW hX hY

end SaariVerification
