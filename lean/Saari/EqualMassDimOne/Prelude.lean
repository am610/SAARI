import Saari.EqualMassJetFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Expand

/-!
# Equal-Mass `d = 1`: algebraic prelude (`0 sorry`)

The trajectory-free declarations of the differential-field and curve interface modules that the
algebraic dimension-one core uses: the complexified jet polynomials (`jetFlow17C`, `jetPos1C`,
`jetPos2C`, `jetVel1C`, `jetVel2C`, `jetSqDistC`, `jetEdgeRecipIdx`, `jetAngMomSum6`), the
quotient-rule extension `fractionRingDerivation` of a derivation to the fraction field, and the
formal derivative `derivPS` / `derivFracPS` on power series. The import list is the union of
the Mathlib imports of those two interface modules, so that later modules see the same Mathlib
environment.
-/

open scoped BigOperators NNReal Polynomial nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

noncomputable def jetFlow17C (k : Fin 17) : MvPolynomial (Fin 17) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (jetFlow17 k)

private noncomputable def fracDerivFun {κ A : Type*} [CommRing κ] [CommRing A] [IsDomain A]
    [Algebra κ A] (D : Derivation κ A A) (z : FractionRing A) : FractionRing A :=
  let p := Classical.choose (IsLocalization.surj (nonZeroDivisors A) z)
  let ι := algebraMap A (FractionRing A)
  (ι (D p.1) * ι (p.2 : A) - ι p.1 * ι (D (p.2 : A))) / (ι (p.2 : A)) ^ 2

private lemma fracDerivFun_spec {κ A : Type*} [CommRing κ] [CommRing A] [IsDomain A]
    [Algebra κ A] (D : Derivation κ A A) {z : FractionRing A} {r s : A}
    (hs : s ≠ 0) (hz : z * algebraMap A (FractionRing A) s = algebraMap A (FractionRing A) r) :
    let ι := algebraMap A (FractionRing A)
    fracDerivFun D z = (ι (D r) * ι s - ι r * ι (D s)) / (ι s) ^ 2 := by
  intro ι
  unfold fracDerivFun
  set p := Classical.choose (IsLocalization.surj (nonZeroDivisors A) z)
  have hp : z * ι (p.2 : A) = ι p.1 :=
    Classical.choose_spec (IsLocalization.surj (nonZeroDivisors A) z)
  have hp2_ne : (p.2 : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.2.2
  have hinj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  have hιs_ne : ι s ≠ 0 := (map_ne_zero_iff ι hinj).mpr hs
  have hιp_ne : ι (p.2 : A) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hp2_ne
  have hab_L : ι (p.1 * s) = ι (r * (p.2 : A)) := by
    rw [map_mul, map_mul, ← hp, mul_assoc, mul_comm (ι (p.2 : A)) (ι s), ← mul_assoc, hz]
  have hab : p.1 * s = r * (p.2 : A) := hinj hab_L
  have hD_ab := congrArg D hab
  simp only [D.leibniz, smul_eq_mul] at hD_ab
  rw [div_eq_div_iff (pow_ne_zero 2 hιp_ne) (pow_ne_zero 2 hιs_ne)]
  have hpoly : (D p.1 * (p.2 : A) - p.1 * D (p.2 : A)) * s ^ 2 =
      (D r * s - r * D s) * (p.2 : A) ^ 2 := by
    linear_combination (p.2 : A) * s * hD_ab - ((p.2 : A) * D s + s * D (p.2 : A)) * hab
  simpa only [map_sub, map_mul, map_pow] using congrArg ι hpoly

section FracDeriv

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Unique quotient-rule extension of a `κ`-derivation `D : Derivation κ A A` on a domain `A`
to its fraction field `FractionRing A` (`0 sorry`). -/
noncomputable def fractionRingDerivation {κ A : Type*} [CommRing κ] [CommRing A] [IsDomain A]
    [Algebra κ A] (D : Derivation κ A A) :
    Derivation κ (FractionRing A) (FractionRing A) where
  toFun := fracDerivFun D
  map_add' z1 z2 := by
    let ι := algebraMap A (FractionRing A)
    have hinj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
    obtain ⟨⟨r1, s1⟩, hz1⟩ := IsLocalization.surj (nonZeroDivisors A) z1
    obtain ⟨⟨r2, s2⟩, hz2⟩ := IsLocalization.surj (nonZeroDivisors A) z2
    have hs1 : (s1 : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s1.2
    have hs2 : (s2 : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s2.2
    have hι1 : ι (s1 : A) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hs1
    have hι2 : ι (s2 : A) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hs2
    have hz12 : (z1 + z2) * ι ((s1 : A) * (s2 : A)) = ι (r1 * (s2 : A) + r2 * (s1 : A)) := by
      simp only [map_add, map_mul]
      calc (z1 + z2) * (ι (s1 : A) * ι (s2 : A))
          = (z1 * ι (s1 : A)) * ι (s2 : A) + (z2 * ι (s2 : A)) * ι (s1 : A) := by ring
        _ = ι r1 * ι (s2 : A) + ι r2 * ι (s1 : A) := by rw [hz1, hz2]
    rw [fracDerivFun_spec D hs1 hz1, fracDerivFun_spec D hs2 hz2,
        fracDerivFun_spec D (mul_ne_zero hs1 hs2) hz12]
    simp only [map_add, map_mul, D.leibniz, smul_eq_mul]
    field_simp [hι1, hι2]
    ring
  map_smul' c z := by
    let ι := algebraMap A (FractionRing A)
    have hinj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hs : (s : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    have hιs : ι (s : A) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hs
    have hcz : (c • z) * ι (s : A) = ι (c • r) := by
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply κ A (FractionRing A),
          mul_assoc, hz, map_mul]
    dsimp only [RingHom.id_apply]
    rw [fracDerivFun_spec D hs hz, fracDerivFun_spec D hs hcz, D.map_smul]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply κ A (FractionRing A), map_mul]
    field_simp [hιs]
  map_one_eq_zero' := by
    change fracDerivFun D 1 = 0
    have h1 : (1 : FractionRing A) * algebraMap A (FractionRing A) 1 =
        algebraMap A (FractionRing A) 1 := by simp
    rw [fracDerivFun_spec D one_ne_zero h1, D.map_one_eq_zero, map_zero]
    simp
  leibniz' z1 z2 := by
    change fracDerivFun D (z1 * z2) = z1 • fracDerivFun D z2 + z2 • fracDerivFun D z1
    let ι := algebraMap A (FractionRing A)
    have hinj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
    obtain ⟨⟨r1, s1⟩, hz1⟩ := IsLocalization.surj (nonZeroDivisors A) z1
    obtain ⟨⟨r2, s2⟩, hz2⟩ := IsLocalization.surj (nonZeroDivisors A) z2
    have hs1 : (s1 : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s1.2
    have hs2 : (s2 : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s2.2
    have hι1 : ι (s1 : A) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hs1
    have hι2 : ι (s2 : A) ≠ 0 := (map_ne_zero_iff ι hinj).mpr hs2
    have hz1_eq : z1 = ι r1 / ι (s1 : A) := (eq_div_iff hι1).mpr hz1
    have hz2_eq : z2 = ι r2 / ι (s2 : A) := (eq_div_iff hι2).mpr hz2
    have hz12 : (z1 * z2) * ι ((s1 : A) * (s2 : A)) = ι (r1 * r2) := by
      simp only [map_mul]
      calc (z1 * z2) * (ι (s1 : A) * ι (s2 : A))
          = (z1 * ι (s1 : A)) * (z2 * ι (s2 : A)) := by ring
        _ = ι r1 * ι r2 := by rw [hz1, hz2]
    simp only [smul_eq_mul]
    rw [fracDerivFun_spec D hs1 hz1, fracDerivFun_spec D hs2 hz2,
        fracDerivFun_spec D (mul_ne_zero hs1 hs2) hz12, hz1_eq, hz2_eq]
    simp only [D.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [hι1, hι2]
    ring

@[simp]
lemma fractionRingDerivation_algebraMap {κ A : Type*} [CommRing κ] [CommRing A] [IsDomain A]
    [Algebra κ A] (D : Derivation κ A A) (a : A) :
    fractionRingDerivation D (algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (D a) := by
  have ha : algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) 1 =
      algebraMap A (FractionRing A) a := by simp
  change fracDerivFun D (algebraMap A (FractionRing A) a) = _
  rw [fracDerivFun_spec D one_ne_zero ha, D.map_one_eq_zero]
  simp

end FracDeriv

private noncomputable def derivPSFun {κ : Type*} [CommRing κ] (f : PowerSeries κ) : PowerSeries κ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : κ) * PowerSeries.coeff (n + 1) f

/-- Formal derivative `d/dX` on `PowerSeries κ` as a `κ`-derivation. -/
noncomputable def derivPS {κ : Type*} [CommRing κ] :
    Derivation κ (PowerSeries κ) (PowerSeries κ) where
  toFun := derivPSFun
  map_add' f g := by
    ext n
    simp only [derivPSFun, map_add, PowerSeries.coeff_mk, mul_add]
  map_smul' c f := by
    ext n
    simp only [derivPSFun, RingHom.id_apply, PowerSeries.coeff_mk, LinearMap.map_smul, smul_eq_mul]
    ring
  map_one_eq_zero' := by
    ext n
    simp [derivPSFun, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  leibniz' f g := by
    ext n
    change PowerSeries.coeff n (derivPSFun (f * g)) =
      PowerSeries.coeff n (f * derivPSFun g + g * derivPSFun f)
    simp only [derivPSFun, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) (n + 1),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i f * (((j + 1 : ℕ) : κ) * PowerSeries.coeff (j + 1) g)) n,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i g * (((j + 1 : ℕ) : κ) * PowerSeries.coeff (j + 1) f)) n]
    have hsum_f : (∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i g * (((n - i + 1 : ℕ) : κ) * PowerSeries.coeff (n - i + 1) f)) =
        ∑ k ∈ Finset.range (n + 2),
          ((k : ℕ) : κ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by
      symm
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [← Finset.sum_flip]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hidx2 : n + 1 - (n - i + 1) = i := by omega
      rw [hidx2]; ring
    have hsum_g : (∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i f * (((n - i + 1 : ℕ) : κ) * PowerSeries.coeff (n - i + 1) g)) =
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1 - k : ℕ) : κ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by
      symm
      rw [Finset.sum_range_succ _ (n + 1)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hidx : n + 1 - i = n - i + 1 := by omega
      rw [hidx]; ring
    rw [hsum_g, hsum_f, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : (((n + 1 - k : ℕ) : κ) + ((k : ℕ) : κ)) = ((n + 1 : ℕ) : κ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hk_le]
    symm
    calc (((n + 1 - k : ℕ) : κ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g +
            ((k : ℕ) : κ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g)
        = (((n + 1 - k : ℕ) : κ) + ((k : ℕ) : κ)) *
            (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by ring
      _ = ((n + 1 : ℕ) : κ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by
          rw [hcast]

@[simp]
lemma coeff_derivPS {κ : Type*} [CommRing κ] (f : PowerSeries κ) (n : ℕ) :
    PowerSeries.coeff n (derivPS f) = ((n + 1 : ℕ) : κ) * PowerSeries.coeff (n + 1) f := by
  change PowerSeries.coeff n (derivPSFun f) = _
  exact PowerSeries.coeff_mk n _

@[simp]
lemma derivPS_X {κ : Type*} [CommRing κ] :
    derivPS (PowerSeries.X : PowerSeries κ) = 1 := by
  ext n
  rw [coeff_derivPS, PowerSeries.coeff_X, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

@[simp]
lemma derivPS_C {κ : Type*} [CommRing κ] (c : κ) :
    derivPS (PowerSeries.C c : PowerSeries κ) = 0 := by
  ext n
  simp [coeff_derivPS]

section DvrPowerSeries

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Quotient-rule extension of `derivPS` to `FractionRing (PowerSeries κ)` (`κ` a domain). -/
noncomputable abbrev derivFracPS {κ : Type*} [CommRing κ] [IsDomain κ] :
    Derivation κ (FractionRing (PowerSeries κ)) (FractionRing (PowerSeries κ)) :=
  fractionRingDerivation (derivPS (κ := κ))
/-- Rotating-frame total angular-momentum observable `4 * L` in `ℝ[X₀..X₁₆]`. -/
noncomputable def jetAngMomSum6 : MvPolynomial (Fin 17) ℝ :=
  ∑ e : Fin 6,
    ((jetPos1 (sqDistPair e).2 - jetPos1 (sqDistPair e).1) *
        (jetVel2 (sqDistPair e).2 - jetVel2 (sqDistPair e).1) -
      (jetPos2 (sqDistPair e).2 - jetPos2 (sqDistPair e).1) *
        (jetVel1 (sqDistPair e).2 - jetVel1 (sqDistPair e).1))

noncomputable def jetPos1C (i : Fin 4) : MvPolynomial (Fin 17) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (jetPos1 i)

noncomputable def jetPos2C (i : Fin 4) : MvPolynomial (Fin 17) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (jetPos2 i)

noncomputable def jetVel1C (i : Fin 4) : MvPolynomial (Fin 17) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (jetVel1 i)

noncomputable def jetVel2C (i : Fin 4) : MvPolynomial (Fin 17) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (jetVel2 i)

noncomputable def jetSqDistC (e : Fin 6) : MvPolynomial (Fin 17) ℂ :=
  (jetPos1C (sqDistPair e).2 - jetPos1C (sqDistPair e).1) ^ 2 +
    (jetPos2C (sqDistPair e).2 - jetPos2C (sqDistPair e).1) ^ 2

noncomputable def jetEdgeRecipIdx (e : Fin 6) : Fin 17 :=
  jetRecipIdx (sqDistPair e).1 (sqDistPair e).2

end DvrPowerSeries

end Saari.EqualMass
