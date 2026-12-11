import SaariVerification.FiniteAlternatingPathInfinityPlace
import SaariVerification.FiniteCurveConstantExtension
import SaariVerification.FiniteAlternatingPathCritical

/-!
Over a curve of differential constants the original residue equations
embed into the algebraically closed ground field used at infinity.
-/

namespace SaariVerification

open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

universe u

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 4000000 in
/-- The critical path equations are incompatible with curve dimension
over the differential constants. -/
theorem finite_alternating_path_critical_false_over_curve {k B F : Type u}
    [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Field F] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1)
    (p q h a d c u v w : F)
    (hGap : h ≠ 0) (hSlope : D p ≠ 0) (hRate : D (D p) = 0)
    (hConst : D h = 0) (hShift : D (q - p) = 0)
    (hU : u ≠ 0) (hV : v ≠ 0) (hW : w ≠ 0) (hSum : a + c ≠ 0)
    (hSqU : u ^ 2 = p * a) (hSqV : v ^ 2 = h * d) (hSqW : w ^ 2 = q * c)
    (hPotential : u⁻¹ + v⁻¹ + w⁻¹ = 0)
    (hForceA : D (D a) = -h * (v⁻¹) ^ 3)
    (hForceC : D (D c) = h * (v⁻¹) ^ 3)
    (hForceD : D (D d) = -p * (u⁻¹) ^ 3 + q * (w⁻¹) ^ 3) : False := by
  obtain ⟨E, hClosed, s, hs, i, δ, _, hiD, hiDim, hiConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) D hDim
  let C := derivationConstantSubfield E
  letI : IsAlgClosed C := hClosed
  let kC : k →+* C := (algebraMap k (AlgebraicClosure F)).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := kC.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  let B' := Algebra.adjoin C s
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨gap, hg⟩ := hiConst h hConst
  obtain ⟨slope, hr⟩ := hiConst (D p) hRate
  obtain ⟨shift, ht⟩ := hiConst (q - p) hShift
  have hGap' : gap ≠ 0 := fun he => ((map_ne_zero_iff i i.injective).mpr hGap) (by simpa [he] using hg.symm)
  have hSlope' : slope ≠ 0 := fun he => ((map_ne_zero_iff i i.injective).mpr hSlope) (by simpa [he] using hr.symm)
  refine finite_alternating_path_critical_residue_curve_impossible (R := B') hiDim δ
    (i p) (i q) (i h) (i a) (i d) (i c) (i u) (i v) (i w) gap shift slope hGap' hSlope'
    ((hiD p).trans hr.symm) hg.symm (by rw [← map_sub, ht])
    ((map_ne_zero_iff i i.injective).mpr hU) ((map_ne_zero_iff i i.injective).mpr hV) ((map_ne_zero_iff i i.injective).mpr hW)
    (by rw [← map_add]; exact (map_ne_zero_iff i i.injective).mpr hSum) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_pow, hSqU, map_mul]
  · rw [← map_pow, hSqV, map_mul]
  · rw [← map_pow, hSqW, map_mul]
  · rw [← map_inv₀, ← map_inv₀, ← map_inv₀, ← map_add, ← map_add, hPotential, map_zero]
  · rw [hiD, hiD, hForceA, map_mul, map_neg, map_pow, map_inv₀]
  · rw [hiD, hiD, hForceC, map_mul, map_pow, map_inv₀]
  · rw [hiD, hiD, hForceD, map_add, map_mul, map_mul, map_neg, map_pow, map_pow, map_inv₀, map_inv₀]

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 4500000 in
/-- Equal orders for the three vanishing path lengths are impossible
on a horizontal Newtonian chart of curve dimension over its constants. -/
theorem finite_alternating_path_equal_order_false_on_residue_curve {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0)
    (u e : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹)
    (h13 : W 1 3 = (f (e 2 : A))⁻¹) :
    let r (i : Fin 3) := z ^ s * (u i : A)
    W 0 1 = (f (r 0))⁻¹ → W 1 2 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3) →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    ∀ I U : k, I ≠ 0 → (∑ i, X i * Y i) = algebraMap k A I →
    (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U →
    let x := alternatingPathDifferences X
    let y := alternatingPathDifferences Y
    let ρ := IsLocalRing.residue A
    (∀ i, r i ^ 2 = x i * y i) →
    (e 0 : A) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2) →
    (e 1 : A) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3) →
    (e 2 : A) ^ 2 = (X 1 - X 3) * (Y 1 - Y 3) →
    ρ (X 0) = ρ (X 1) → ρ (X 2) = ρ (X 3) → ρ (Y 1) = ρ (Y 2) →
    ρ (y 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    (∃ i, d (ρ (e i : A)) ≠ 0) →
    False := by
  intro r h01 h12 h23 hForceX hForceY I U hI hInertia hPotential x y ρ hSq
    hE₀ hE₁ hE₂ hX₁ hX₃ hY₂ hp hh hq hVar
  obtain ⟨_, hRate, hMove, hConst, hShift, _, hPot, v, _, _, _, hSqU, hSqV, hSqW,
      hForceA, hForceD, hForceC, _, hSum⟩ :=
    finite_alternating_path_equal_order_critical f hf Dtime D d hd hz hDz m s hs hD X Y hX
      u e W hSym h02 h03 h13 h01 h12 h23 hForceX hForceY I U hI hInertia hPotential
      hSq hE₀ hE₁ hE₂ hX₁ hX₃ hY₂ hp hh hq hVar
  have hUnit (i : Fin 3) : ρ (u i : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  exact finite_alternating_path_critical_false_over_curve (B := B) d hDim
    (ρ (y 0)) (ρ (y 2)) (ρ (x 1)) (ρ (v 0 : A)) (ρ (v 1 : A)) (ρ (v 2 : A))
    (ρ (u 0 : A)) (ρ (u 1 : A)) (ρ (u 2 : A)) hh hMove hRate hConst hShift
    (hUnit 0) (hUnit 1) (hUnit 2) hSum hSqU hSqV hSqW hPot hForceA hForceC hForceD

end SaariVerification
