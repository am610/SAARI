import SaariVerification.InfinityAdjacentGroundCoefficient
import SaariVerification.InfinityAdjacentSelectedCoefficient
import SaariVerification.FiniteCurveConstantExtension

namespace SaariVerification

open Polynomial
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

universe u

set_option synthInstance.maxHeartbeats 265000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 15000000 in
/-- The oriented affine four-pole residues and exact horizontal
potential and force jets cannot occur on a curve over the differential
constants. -/
theorem infinity_adjacent_false_over_residue_curve {k A B : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s n : ℕ) (hs : 0 < s)
    (p : Fin 6 → A) (b : Fin 2 → Aˣ) (r : Fin 4 → (IsLocalRing.ResidueField A)) (ext : A) (U : k)
    (hSq₀ : (b 0 : A) ^ 2 = p 0 * p 4) (hSq₁ : (b 1 : A) ^ 2 = p 1 * p 5) :
    let ρ := IsLocalRing.residue A
    let h := ρ (p 0)
    let l := ρ (p 1)
    let x := ρ (p 2)
    let y := ρ (p 3)
    let a := ρ (p 4)
    let c := 3 * x - h
    let N := s + n + 1
    let force (j : Fin 6) :=
      if j = 4 then z ^ s * (0 - p 1 * (↑(b 1)⁻¹ : A) ^ 3)
      else if j = 5 then z ^ s * (0 - p 0 * (↑(b 0)⁻¹ : A) ^ 3)
      else 0
    d h ≠ 0 → (∀ j, d (d (ρ (p j))) = 0) → ρ (b 1 : A) = -ρ (b 0 : A) →
    l ≠ 0 → a ≠ 0 → c ≠ 0 → d l = 0 → d a = 0 → d c = 0 →
    (3 * y - l) * c = 4 * h * l →
    (∀ j, r j ≠ 0) →
    (∀ j, r j ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → IsLocalRing.ResidueField A) j) →
    ρ ext = ∑ j, (r j)⁻¹ →
    (∀ j, z ^ N ∣ D (D (p j)) - force j) →
    z ^ N ∣ p 0 * p 4 - p 1 * p 5 -
      z ^ s * (((b 0 : A) - (b 1 : A)) * (b 0 : A) * (b 1 : A) * (algebraMap k A U - z ^ n * ext)) → False := by
  intro ρ h l x y a c N force hMove hAff hOpp hl ha hc hDl hDa hDc hY hr hSq hExt hAcc hPot
  let K := IsLocalRing.ResidueField A
  obtain ⟨E, hClosed, S, hS, i₀, dC, hi₀, hiD, hCurve, hConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) d hDim
  let L := AlgebraicClosure K
  let C := derivationConstantSubfield E
  let F := IntermediateField.adjoin C S
  letI : IsAlgClosed C := hClosed
  letI : Algebra C F := Subalgebra.algebra F.toSubalgebra
  letI : Module F F := Semiring.toModule
  let kC : k →+* C := (algebraMap k L).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := kC.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  letI : Algebra k F := ((algebraMap C F).comp (algebraMap k C)).toAlgebra
  letI : IsScalarTower k C F := IsScalarTower.of_algebraMap_eq' rfl
  let i : K →ₐ[k] F :=
    { toRingHom := i₀
      commutes' := fun t => by
        apply Subtype.ext
        change (i₀ (algebraMap k K t) : L) = algebraMap k L t
        rw [hi₀, ← IsScalarTower.algebraMap_apply k K L] }
  let B' := Algebra.adjoin C S
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨S, hS, rfl⟩)
  let β := i (ρ (b 0 : A))
  let r' := i ∘ r
  have hi (t : K) : dC (i t) = i (d t) := hiD t
  have hMove' : dC (i h) ≠ 0 := by rw [hi]; exact (map_ne_zero_iff i i.injective).mpr hMove
  have hAff' : dC (dC (i h)) = 0 := by rw [hi, hi, show d (d h) = 0 from hAff 0, map_zero]
  obtain ⟨c₀, hc₀⟩ := hConst c hDc
  obtain ⟨l₀, hl₀⟩ := hConst l hDl
  obtain ⟨a₀, ha₀⟩ := hConst a hDa
  change algebraMap C F c₀ = i c at hc₀
  change algebraMap C F l₀ = i l at hl₀
  change algebraMap C F a₀ = i a at ha₀
  have hNZ {t : C} {v : K} (ht : algebraMap C F t = i v) (hv : v ≠ 0) : t ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ht
    exact (map_ne_zero_iff i i.injective).mpr hv ht.symm
  have hX' : 3 * i x - i h = algebraMap C F c₀ := by
    rw [hc₀]
    change 3 * i x - i h = i (3 * x - h)
    simp only [map_sub, map_mul, map_ofNat]
  have hY' : (3 * i y - algebraMap C F l₀) * algebraMap C F c₀ = 4 * i h * algebraMap C F l₀ := by
    simpa only [hl₀, hc₀, map_mul, map_sub, map_ofNat] using congrArg i hY
  have hB' : β ^ 2 = i h * algebraMap C F a₀ := by
    rw [ha₀]
    change i (ρ (b 0 : A)) ^ 2 = i (ρ (p 0)) * i (ρ (p 4))
    rw [← map_mul, ← map_mul, ← hSq₀, map_pow, map_pow]
  have hr' (j : Fin 4) : r' j ≠ 0 := (map_ne_zero_iff i i.injective).mpr (hr j)
  have hSq' (j : Fin 4) : r' j ^ 2 =
      (![ -(i h * algebraMap C F l₀), i x * i y, (i x - i h) * i y, i x * (i y - algebraMap C F l₀)] : Fin 4 → F) j := by
    change i (r j) ^ 2 = _
    rw [← map_pow, hSq, hl₀]
    fin_cases j <;> simp [map_mul, map_neg, map_sub]
  obtain ⟨dParameter, rate, hRate, hPlace⟩ := infinity_adjacent_ground_exterior_place (B := B')
    dC hCurve (i h) (i x) (i y) β hMove' hAff' c₀ l₀ a₀ (hNZ hc₀ hc) (hNZ hl₀ hl) (hNZ ha₀ ha)
    hX' hY' hB' r' hr' hSq'
  let evalu : C[X] →ₐ[C] F := aeval (i h)
  letI : Algebra C[X] F := evalu.toRingHom.toAlgebra
  letI : IsScalarTower C C[X] F := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap C F t = aeval (i h) (algebraMap C C[X] t)
    rw [Polynomial.algebraMap_apply, aeval_C]
    rfl
  have hExt' : i (ρ ext) = ∑ j, (r' j)⁻¹ := by
    rw [hExt, map_sum]
    simp only [r', Function.comp_apply, map_inv₀]
  exact infinity_adjacent_false_at_selected_coefficient_place D d hd hDim hz hDz s n hs
    p b ext U hSq₀ hSq₁ dC dParameter hCurve i hi rate hRate c₀ r'
    hMove hAff hOpp (aeval_X _) hExt' hAcc hPot hPlace

end SaariVerification
