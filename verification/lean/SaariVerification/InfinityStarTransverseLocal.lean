import SaariVerification.InfinityStarTransverseCoefficients
import SaariVerification.InfinityStarStrongForce
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

open scoped LaurentSeries PowerSeries BigOperators

set_option synthInstance.maxHeartbeats 255000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 15500000 in
/-- The transverse Taylor expansion of the balanced star force
equations has incompatible leading circular multipliers. -/
theorem infinity_star_transverse_false_of_center_forces {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (τ : Aˣ)
    (n s : ℕ) (hn : 0 < n) (hs : 0 < s) (ω : F) (p q : Aˣ)
    (x y ex ey : Fin 3 → A) (ep eq : A) (u : Fin 3 → Aˣ)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : ∑ i, x i = 0) (hCenterY : ∑ i, y i = 0)
    (hU : ∑ i, (IsLocalRing.residue A (u i : A))⁻¹ = 0) :
    let f := algebraMap A F
    let Z := f z
    let T (θ : F) : F →ₗ[k] F := D.toLinearMap + θ • LinearMap.id
    let a : ℤ := -2 * (n : ℤ)
    let b : ℤ := 2 * ((n : ℤ) + (s : ℤ))
    (∀ v, Z ^ m * D (f v) ∈ f.range) → Z ^ m * D Z = f (τ : A) →
    T ω (T ω (f (p : A))) = Z ^ (n : ℤ) * f ep →
    T (-ω) (T (-ω) (f (q : A))) = Z ^ (3 * (n : ℤ)) * f eq →
    (∀ i, T ω (T ω (Z ^ a * f (x i))) =
      Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ (n : ℤ) * f (ex i)) →
    (∀ i, T (-ω) (T (-ω) (Z ^ b * f (y i))) =
      Z ^ b * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u y i)) + Z ^ (3 * (n : ℤ)) * f (ey i)) → False := by
  intro f Z T a b hReg hTrans hP hQ hX hY
  let ρ := IsLocalRing.residue A
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let f₀ := IsScalarTower.toAlgHom k A F
  have hf := IsFractionRing.injective A F
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.not_isUnit
  obtain ⟨R, g, hRz, hResidue, hMap, hD⟩ := exists_transverse_taylor_laurent_chart D hz m hReg τ hTrans
  let t : K⸨X⸩ := HahnSeries.single 1 1
  have hgz : g Z = t := by rw [hMap, hRz, PowerSeries.coe_X]
  let j := -(m + 1)
  let c : K⸨X⸩ := t ^ j * (R (τ : A) : K⸨X⸩)
  let E := scaledLaurentEuler c (0 : Derivation k K K)
  let P (v : K⸨X⸩) := E v + g ω * v
  let M (v : K⸨X⸩) := E v + (-g ω) * v
  have hPlus (v : F) : g (T ω v) = P (g v) := by
    change g (D v + ω * v) = E (g v) + g ω * g v
    rw [map_add, map_mul, hD]
    rfl
  have hMinus (v : F) : g (T (-ω) v) = M (g v) := by
    change g (D v + (-ω) * v) = E (g v) + (-g ω) * g v
    rw [map_add, map_mul, map_neg, hD]
    rfl
  have hExp (i : ℤ) (v : A) :
      (∀ l < i, (g (Z ^ i * f v)).coeff l = 0) ∧ (g (Z ^ i * f v)).coeff i = ρ v := by
    rw [map_mul, map_zpow₀, hgz, hMap]
    exact ⟨(laurent_zpow_mul_powerSeries_coeff i (R v)).1,
      (laurent_zpow_mul_powerSeries_coeff i (R v)).2.trans (hResidue v)⟩
  have hExpU (i : ℤ) (v : Aˣ) :
      (∀ l < i, (g (Z ^ i * f (v : A))).coeff l = 0) ∧ (g (Z ^ i * f (v : A))).coeff i ≠ 0 :=
    ⟨(hExp i (v : A)).1, (hExp i (v : A)).2 ▸ (v.map ρ.toMonoidHom).ne_zero⟩
  have hOrder (v : F) (i : ℤ) (h : HasUniformizerOrder f z v i) :
      (∀ l < i, (g v).coeff l = 0) ∧ (g v).coeff i ≠ 0 := by
    obtain ⟨w, rfl⟩ := h
    exact hExpU i w
  have hShift (w : ℤ) : Z ^ w * (Z ^ (3 * s))⁻¹ = Z ^ (w - 3 * (s : ℤ)) := by
    rw [← zpow_natCast Z (3 * s), ← zpow_neg, ← zpow_add₀ hz₀]
    push_cast
    rfl
  have hForceExp (i l : ℤ) (hi : i < l) (v e : A) :
      (∀ j < i, (g (Z ^ i * f v + Z ^ l * f e)).coeff j = 0) ∧
      (g (Z ^ i * f v + Z ^ l * f e)).coeff i = ρ v := by
    rw [map_add]
    constructor
    · intro j hj
      rw [HahnSeries.coeff_add, (hExp i v).1 j hj, (hExp l e).1 j (hj.trans hi), zero_add]
    · rw [HahnSeries.coeff_add, (hExp i v).2, (hExp l e).1 i hi, add_zero]
  let X (i : Fin 3) := g (Z ^ a * f (x i))
  let Y (i : Fin 3) := g (Z ^ b * f (y i))
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hXp (i : Fin 3) : (X i).coeff a = ρ (x i) := (hExp a (x i)).2
  have hYp (i : Fin 3) : (Y i).coeff b = ρ (y i) := (hExp b (y i)).2
  have ha : a - 3 * (s : ℤ) < n := by dsimp [a]; omega
  have hb : b - 3 * (s : ℤ) < 3 * (n : ℤ) := by dsimp [b]; omega
  have hXForce (i : Fin 3) : (∀ l < a - 3 * (s : ℤ), (P (P (X i))).coeff l = 0) ∧
      (P (P (X i))).coeff (a - 3 * (s : ℤ)) = triangleNewtonForce β (ρ ∘ x) i := by
    dsimp only [X]
    rw [← hPlus, ← hPlus, hX, ← mul_assoc, hShift]
    exact ⟨(hForceExp _ _ ha _ _).1, (hForceExp _ _ ha _ _).2.trans (triangle_lifted_force_residue u x i)⟩
  have hYForce (i : Fin 3) :
      (M (M (Y i))).coeff (b - 3 * (s : ℤ)) = triangleNewtonForce β (ρ ∘ y) i := by
    dsimp only [Y]
    rw [← hMinus, ← hMinus, hY, ← mul_assoc, hShift]
    exact (hForceExp _ _ hb _ _).2.trans (triangle_lifted_force_residue u y i)
  obtain ⟨hc, hc'⟩ := laurent_zpow_mul_powerSeries_coeff j (R (τ : A))
  have hc₀ : c.coeff j ≠ 0 := by
    change (t ^ j * (R (τ : A) : K⸨X⸩)).coeff j ≠ 0
    rw [hc', hResidue]
    exact (τ.map ρ.toMonoidHom).ne_zero
  have hCenter (v : Aˣ) := hExpU 0 v
  have hp : (∀ l < 0, (g (f (p : A))).coeff l = 0) ∧ (g (f (p : A))).coeff 0 ≠ 0 := by
    simpa only [zpow_zero, one_mul] using hCenter p
  have hq : (∀ l < 0, (g (f (q : A))).coeff l = 0) ∧ (g (f (q : A))).coeff 0 ≠ 0 := by
    simpa only [zpow_zero, one_mul] using hCenter q
  refine infinity_star_transverse_leading_false (k := k) c (g ω) (g (f (p : A))) (g (f (q : A)))
    j n s (by omega) (by omega) hc hc₀ hp.1 hp.2 hq.1 hq.2 X Y β hβ hU ?_ ?_ ?_
    (fun i l hl => (hExp a (x i)).1 l hl) (fun i l hl => (hExp b (y i)).1 l hl)
    (fun i => (hXForce i).1) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    change (P (P (g (f (p : A))))).coeff l = 0
    rw [← hPlus, ← hPlus, hP]
    exact (hExp (n : ℤ) ep).1 l (by omega)
  · intro l hl
    change (M (M (g (f (q : A))))).coeff l = 0
    rw [← hMinus, ← hMinus, hQ]
    exact (hExp (3 * (n : ℤ)) eq).1 l (by omega)
  · rcases infinity_star_inner_force_separation (k := k) u x y hSq with ⟨i, l, hUnit, hForce⟩ | ⟨i, l, hUnit, hForce⟩
    · have h := infinity_star_strong_acceleration_order f₀ (T ω) hz₀ hzM a n s ha x ex u i l hForce hX
      have hLead := hOrder _ _ h
      have hPos := hExpU a hUnit.unit
      rw [hUnit.unit_spec] at hPos
      exact Or.inl ⟨g (Z ^ a * f (x i - x l)), a, hPos.1, hPos.2,
        by simpa only [hPlus] using hLead.1, by simpa only [hPlus] using hLead.2⟩
    · have h := infinity_star_strong_acceleration_order f₀ (T (-ω)) hz₀ hzM b (3 * (n : ℤ)) s hb y ey u i l hForce hY
      have hLead := hOrder _ _ h
      have hPos := hExpU b hUnit.unit
      rw [hUnit.unit_spec] at hPos
      exact Or.inr ⟨g (Z ^ b * f (y i - y l)), b, hPos.1, hPos.2,
        by simpa only [hMinus] using hLead.1, by simpa only [hMinus] using hLead.2⟩
  · intro i
    change (P (P (X i))).coeff (a - 3 * (s : ℤ)) = triangleNewtonForce β (fun l => (X l).coeff a) i
    simpa only [hXp, Function.comp_apply] using (hXForce i).2
  · intro i
    change (M (M (Y i))).coeff (b - 3 * (s : ℤ)) = triangleNewtonForce β (fun l => (Y l).coeff b) i
    simpa only [hYp, Function.comp_apply] using hYForce i
  · intro i
    change β i ^ 2 = triangleEdgeProduct (fun j => (X j).coeff a) (fun j => (Y j).coeff b) i
    simp only [hXp, hYp]
    simpa only [β, map_pow, map_triangle_edge_product, Function.comp_apply] using congrArg ρ (hSq i)
  · change ∑ i, (X i).coeff a = 0
    simp only [hXp]
    rw [← map_sum, hCenterX, map_zero]
  · change ∑ i, (Y i).coeff b = 0
    simp only [hYp]
    rw [← map_sum, hCenterY, map_zero]

end SaariVerification
