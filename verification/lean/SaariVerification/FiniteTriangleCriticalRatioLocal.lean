import SaariVerification.FiniteTriangleCriticalLocalShape
import SaariVerification.FiniteTriangleCriticalMetric
import SaariVerification.FiniteTriangleCriticalRatioForce
import SaariVerification.FiniteTriangleCriticalTimeScale

/-!
Local exclusion of a varying signed-length ratio in the divided critical
triangle, using a transverse derivation with respect to that ratio.
-/
namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 4200000 in
/-- At a transverse place with zero ratio parameter and regular circular
    shape, the divided zero-energy Newtonian equations give a contradiction. -/
theorem critical_triangle_ratio_zero_local_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [CharZero F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (hGround : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap k F c)
    (D δ : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * δ (algebraMap A F a) ∈ (algebraMap A F).range)
    (d : Aˣ) (hTransverse : algebraMap A F z ^ m * δ (algebraMap A F z) = algebraMap A F (d : A))
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0) (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i)
    (p₀ r₀ : k) (hP₀ : algebraMap k F p₀ = ∑ i, D (x i) * y i)
    (hR₀ : algebraMap k F r₀ = ∑ i, x i * D (y i))
    (t X Y : A) (ht : IsLocalRing.residue A t = 0)
    (hRatio : algebraMap A F t = β 2 / β 0)
    (hX : algebraMap A F X = (x 2 - x 0) / (x 1 - x 0))
    (hY : algebraMap A F Y = (y 2 - y 0) / (y 1 - y 0))
    (hδ : δ (algebraMap A F t) = 1) (hD : D (algebraMap A F t) ≠ 0)
    (hTime : ∀ v, D v = D (algebraMap A F t) * δ v) : False := by
  let f := algebraMap A F
  let ρ := IsLocalRing.residue A
  let a := x 1 - x 0
  let b := y 1 - y 0
  let e := m + 1
  have hf : Function.Injective f := IsFractionRing.injective A F
  have htf : f t = β 2 / β 0 := hRatio
  have hXf : f X = (x 2 - x 0) / a := hX
  have hYf : f Y = (y 2 - y 0) / b := hY
  obtain ⟨ha, hb, hab, hProduct, hSum⟩ := triangle_circular_shape_equations β x y (hβ 0) hSq
  change a ≠ 0 at ha
  change b ≠ 0 at hb
  change a * b = β 0 ^ 2 at hab
  obtain ⟨-, hSigned⟩ := triangle_zero_potential_ratio β hβ hU
  change β 1 / β 0 = -(β 2 / β 0) / (1 + β 2 / β 0) at hSigned
  rw [← htf] at hSigned
  have hProdF : f X * f Y = f t ^ 2 := by rw [hXf, hYf, htf]; exact hProduct
  have hSumF : f X + f Y = 1 + f t ^ 2 - (f t / (1 + f t)) ^ 2 := by
    change (x 2 - x 0) / a + (y 2 - y 0) / b = 1 + (β 2 / β 0) ^ 2 - (β 1 / β 0) ^ 2 at hSum
    rw [← hXf, ← hYf, ← htf, hSigned, neg_div, neg_sq] at hSum
    exact hSum
  obtain ⟨hCases, hOne, -, uX, uY, hDX, hDY⟩ := critical_triangle_local_shape_at_ratio_zero
    f hf δ t X Y ht hδ hProdF hSumF
  change (ρ X = 1 ∧ ρ Y = 0) ∨ (ρ X = 0 ∧ ρ Y = 1) at hCases
  have htNonunit : ¬IsUnit t := fun hu => ((IsLocalRing.residue_ne_zero_iff_isUnit t).mpr hu) ht
  let invThree := algebraMap k A (1 / 3 : k)
  have hThreeK : (3 : k) ≠ 0 := by norm_num
  have hThreeF : (3 : F) ≠ 0 := by norm_num
  have hμ : f invThree = (3 : F)⁻¹ := by
    change algebraMap A F (algebraMap k A (1 / 3 : k)) = _
    rw [hGround, map_div₀, map_one, map_ofNat, one_div]
  let gNumer := 2 - X - Y + 2 * X * Y
  have hGNum : ρ gNumer = 1 := by
    rcases hCases with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      norm_num [gNumer, map_add, map_sub, map_mul, map_ofNat, hx, hy]
  have hG : IsUnit (gNumer * invThree) :=
    (((IsLocalRing.residue_ne_zero_iff_isUnit gNumer).mp (by rw [hGNum]; exact one_ne_zero))).mul
      ((isUnit_iff_ne_zero.mpr (div_ne_zero one_ne_zero hThreeK)).map (algebraMap k A))
  let G := hG.unit
  let CX := (2 * X - 1) * invThree
  let CY := (2 * Y - 1) * invThree
  have hGf : f (G : A) = (2 - f X - f Y + 2 * f X * f Y) / 3 := by
    rw [hG.unit_spec, div_eq_mul_inv]
    simp only [gNumer, map_mul, map_add, map_sub, map_ofNat, hμ]
  have hCX : f CX = (2 * f X - 1) / 3 := by
    rw [div_eq_mul_inv]
    simp only [CX, map_mul, map_sub, map_one, map_ofNat, hμ]
  have hCY : f CY = (2 * f Y - 1) / 3 := by
    rw [div_eq_mul_inv]
    simp only [CY, map_mul, map_sub, map_one, map_ofNat, hμ]
  let P := algebraMap k A p₀
  let R := algebraMap k A r₀
  have hPf : f P = ∑ i, D (x i) * y i := (hGround p₀).trans hP₀
  have hRf : f R = ∑ i, x i * D (y i) := (hGround r₀).trans hR₀
  obtain ⟨-, hP, hR, hK⟩ := triangle_centered_circular_invariants D x y hCenterX hCenterY ha hb
  have hPe : f P = D a * b * f (G : A) + a * b * f CY * D (f X) := by
    rw [hPf, hGf, hCY, hXf, hYf]
    exact hP
  have hRe : f R = a * D b * f (G : A) + a * b * f CX * D (f Y) := by
    rw [hRf, hGf, hCX, hXf, hYf]
    exact hR
  have hK₁ : -(f P * f R) = (a * b) ^ 2 * D (f X) * D (f Y) / 3 := by
    rw [hPf, hRf, hXf, hYf]
    simpa only [hT, mul_zero, zero_sub] using hK
  have hKf : (a * b) ^ 2 * D (f X) * D (f Y) = f (-3 * P * R) := by
    have heq := (eq_div_iff hThreeF).mp hK₁
    simp only [map_mul, map_neg, map_ofNat]
    linear_combination -heq
  have htF : f t ≠ 0 := by rw [htf]; exact div_ne_zero (hβ 2) (hβ 0)
  have hDer (U : Aˣ) (L : A) (hL : δ (f L) = f t * f (U : A)) : D (f L) ≠ 0 := by
    have hTime' (v : F) : D v = D (f t) * δ v := hTime v
    rw [hTime', hL]
    exact mul_ne_zero hD (mul_ne_zero htF (U.map f.toMonoidHom).ne_zero)
  have hK₀ : f (-3 * P * R) ≠ 0 := by
    rw [← hKf]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ha hb)) (hDer uX X hDX)) (hDer uY Y hDY)
  have hCmap : algebraMap k A (-3 * p₀ * r₀) = -3 * P * R := by
    simp only [P, R, map_mul, map_neg, map_ofNat]
  have hC : IsUnit (-3 * P * R) := by
    rw [← hCmap]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hK₀
    rw [← hCmap, h, map_zero, map_zero]
  obtain ⟨ut, ua, ub, c, hut, hua, hub, hDReg, hDTrans⟩ :=
    critical_triangle_scales_regular_and_time_order D δ hz m hRegular d hTransverse t X Y htNonunit hδ hTime
      uX uY hDX hDY a b ha hb G CX CY P R hC hPe hRe hKf
  have hUnitSq : β 0 ^ 2 = f (↑(ua * ub) : A) := by
    rw [← hab, hua, hub, Units.val_mul, map_mul]
  obtain ⟨u₀, hβ₀⟩ := discrete_valuation_unit_of_square_unit hz (β 0) (ua * ub) hUnitSq
  let w := hOne.unit
  have hw : f (w : A) = 1 + f t := by rw [hOne.unit_spec, map_add, map_one]
  have htMap : f t = f z ^ e * f (ut : A) := by rw [hut, map_mul, map_pow]
  let negUnit := -(u₀ * ut * w⁻¹)
  have hβ₁ : β 1 = f z ^ e * f (negUnit : A) := by
    calc
      _ = (-f t / (1 + f t)) * β 0 := ((eq_div_iff (hβ 0)).mp hSigned.symm).symm
      _ = _ := by
        rw [← hw, neg_div, div_eq_mul_inv, htMap, hβ₀]
        simp only [negUnit, Units.val_neg, map_neg, Units.val_mul, map_mul, map_units_inv]
        ring
  have hβ₂ : β 2 = f z ^ e * f (↑(u₀ * ut) : A) := by
    calc
      _ = f t * β 0 := ((eq_div_iff (hβ 0)).mp htf).symm
      _ = _ := by rw [htMap, hβ₀, Units.val_mul, map_mul]; ring
  have hSmallColumn (v : Fin 3 → F) (X' Y' : A) (hX' : IsUnit X')
      (hXY : f X' * f Y' = f t ^ 2) (b' : Aˣ) (hb' : v 1 - v 0 = f (b' : A))
      (hY' : f Y' = (v 2 - v 0) / (v 1 - v 0))
      (hForce : ∀ i, D (D (v i)) = triangleNewtonForce β v i) : False := by
    have hx₀ : f X' ≠ 0 := hX'.map f |>.ne_zero
    have hYsmall : f Y' = f t ^ 2 / f X' := (eq_div_iff hx₀).mpr (by rwa [mul_comm])
    have hb₀ : v 1 - v 0 ≠ 0 := by rw [hb']; exact (b'.map f.toMonoidHom).ne_zero
    let s := b' * ut ^ 2 * hX'.unit⁻¹
    have hs : v 2 - v 0 = f z ^ (2 * e) * f (s : A) := by
      calc
        _ = f Y' * (v 1 - v 0) := ((eq_div_iff hb₀).mp hY').symm
        _ = _ := by
          rw [hYsmall, htMap, hb', mul_pow, ← pow_mul, Nat.mul_comm e 2, div_eq_mul_inv]
          simp only [s, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv, hX'.unit_spec]
          ring
    exact critical_triangle_small_column_force_false D hz (m + e) e (by dsimp only [e]; omega)
      hDReg c.isUnit hDTrans β v u₀ negUnit (u₀ * ut) b' s hβ₀ hβ₁ hβ₂ hb' hs hForce
  rcases hCases with ⟨hx, _⟩ | ⟨_, hy⟩
  · have hxU := (IsLocalRing.residue_ne_zero_iff_isUnit X).mp (by rw [hx]; exact one_ne_zero)
    exact hSmallColumn y X Y hxU hProdF ub hub hYf hForceY
  · have hyU := (IsLocalRing.residue_ne_zero_iff_isUnit Y).mp (by rw [hy]; exact one_ne_zero)
    exact hSmallColumn x Y X hyU (by rwa [mul_comm]) ua hua hXf hForceX

end SaariVerification
