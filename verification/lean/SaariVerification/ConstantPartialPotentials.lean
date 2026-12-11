import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import SaariVerification.PairSumObstruction

/-!
Constant complementary partial potentials make the signed-distance
field algebraic over the two rational parameters of the pair-sum
quadric. In dimension two or higher, those parameters would then
be algebraically independent, contradicting Gram parity.
-/
namespace SaariVerification

noncomputable section

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

universe v

private theorem integral_pair_length {F K : Type*} [Field F] [Field K] [Algebra F K]
    {r b : K} {s c : F} (hs : r + b = algebraMap F K s)
    (hp : r * b = algebraMap F K c * (r + b)) : IsIntegral F r := by
  use X ^ 2 - (C s * X - C (c * s))
  constructor
  · apply monic_X_pow_sub
    have h₁ : degree (C s * X) < (2 : WithBot ℕ) :=
      (degree_C_mul_X_le s).trans_lt (by norm_num)
    have h₂ : degree (C (c * s)) < (2 : WithBot ℕ) := degree_C_le.trans_lt (by norm_num)
    exact (degree_sub_le _ _).trans_lt (max_lt h₁ h₂)
  · change aeval r (X ^ 2 - (C s * X - C (c * s))) = 0
    simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C]
    rw [← hs]
    linear_combination -hp

private theorem quadric_pair_sums_mem {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (H : IntermediateField ℂ K) {x y z : K} {c₁ c₂ c₃ I : ℝ}
    (hQ : (x - algebraMap ℂ K c₁) ^ 2 + (y - algebraMap ℂ K c₂) ^ 2 +
      (z - algebraMap ℂ K c₃) ^ 2 = algebraMap ℂ K ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ))
    (hx : x ∈ H)
    (hu : y - algebraMap ℂ K c₂ + algebraMap ℂ K Complex.I * (z - algebraMap ℂ K c₃) ∈ H)
    (hu₀ : y - algebraMap ℂ K c₂ + algebraMap ℂ K Complex.I * (z - algebraMap ℂ K c₃) ≠ 0) :
    y ∈ H ∧ z ∈ H := by
  let i := algebraMap ℂ K Complex.I
  let a := y - algebraMap ℂ K c₂
  let b := z - algebraMap ℂ K c₃
  let Q := algebraMap ℂ K ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ)
  change (x - algebraMap ℂ K c₁) ^ 2 + a ^ 2 + b ^ 2 = Q at hQ
  change a + i * b ∈ H at hu
  change a + i * b ≠ 0 at hu₀
  have hi : i ^ 2 = -1 := by
    dsimp [i]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hiMem : i ∈ H := H.algebraMap_mem _
  have hi₀ : i ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr Complex.I_ne_zero
  have hv : a - i * b = (Q - (x - algebraMap ℂ K c₁) ^ 2) / (a + i * b) := by
    apply (eq_div_iff hu₀).mpr
    linear_combination hQ - b ^ 2 * hi
  have hvMem : a - i * b ∈ H := by
    rw [hv]
    exact H.div_mem (H.sub_mem (H.algebraMap_mem _) (H.toSubalgebra.pow_mem
      (H.sub_mem hx (H.algebraMap_mem _)) 2)) hu
  have hTwo : (2 : K) ∈ H := by simpa only [map_ofNat] using H.algebraMap_mem (2 : ℂ)
  have ha : a = ((a + i * b) + (a - i * b)) / 2 := by ring
  have hb : b = ((a + i * b) - (a - i * b)) / (2 * i) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hi₀)).mpr
    ring
  have hA : a ∈ H := ha ▸ H.div_mem (H.add_mem hu hvMem) hTwo
  have hB : b ∈ H := hb ▸ H.div_mem (H.sub_mem hu hvMem) (H.mul_mem hTwo hiMem)
  have hy : y = a + algebraMap ℂ K c₂ := by dsimp [a]; ring
  have hz : z = b + algebraMap ℂ K c₃ := by dsimp [b]; ring
  exact ⟨hy ▸ H.add_mem hA (H.algebraMap_mem _), hz ▸ H.add_mem hB (H.algebraMap_mem _)⟩

/-- Constant complementary partial potentials are impossible in a
    signed-distance field of transcendence degree at least two, provided
    the circular quadric parameter is nonzero. -/
theorem pairSumQuadric_trdeg_lt_two {K : Type v} [Field K] [CharZero K] [Algebra ℂ K]
    {c₁ c₂ c₃ I : ℝ} (hc₁ : c₁ ≠ 0) (r₁ r₂ r₃ b₁ b₂ b₃ : K)
    (h₁ : r₁ * b₁ = algebraMap ℂ K c₁ * (r₁ + b₁))
    (h₂ : r₂ * b₂ = algebraMap ℂ K c₂ * (r₂ + b₂))
    (h₃ : r₃ * b₃ = algebraMap ℂ K c₃ * (r₃ + b₃))
    (hg : doubledGram (r₁ ^ 2) (r₂ ^ 2) (r₃ ^ 2) (b₃ ^ 2) (b₂ ^ 2) (b₁ ^ 2) = 0)
    (hQ : (r₁ + b₁ - algebraMap ℂ K c₁) ^ 2 + (r₂ + b₂ - algebraMap ℂ K c₂) ^ 2 +
      (r₃ + b₃ - algebraMap ℂ K c₃) ^ 2 = algebraMap ℂ K ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ))
    (hu₀ : r₂ + b₂ - algebraMap ℂ K c₂ +
      algebraMap ℂ K Complex.I * (r₃ + b₃ - algebraMap ℂ K c₃) ≠ 0)
    (hgen : IntermediateField.adjoin ℂ (Set.range ![r₁, r₂, r₃, b₃, b₂, b₁]) = ⊤) :
    Algebra.trdeg ℂ K < 2 := by
  by_contra! hdim
  let x := r₁ + b₁
  let u := r₂ + b₂ - algebraMap ℂ K c₂ +
    algebraMap ℂ K Complex.I * (r₃ + b₃ - algebraMap ℂ K c₃)
  let f : PUnit.{v+1} → K := fun _ => u
  let e : Option PUnit.{v+1} → K := fun o => o.elim x f
  let H := IntermediateField.adjoin ℂ (Set.range e)
  have hx : x ∈ H := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self none)
  have hu : u ∈ H := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (some PUnit.unit))
  obtain ⟨hy, hz⟩ := quadric_pair_sums_mem H hQ hx hu hu₀
  have hPair (r b : K) (c : ℂ)
      (hp : r * b = algebraMap ℂ K c * (r + b)) (hs : r + b ∈ H) :
      IsIntegral H r ∧ IsIntegral H b := by
    let s : H := ⟨r + b, hs⟩
    let c' : H := algebraMap ℂ H c
    have he : r + b = algebraMap H K s := rfl
    have hp' : r * b = algebraMap H K c' * (r + b) := by
      rw [← IsScalarTower.algebraMap_apply ℂ H K c]
      exact hp
    exact ⟨integral_pair_length he hp',
      integral_pair_length (by rwa [add_comm] : b + r = algebraMap H K s)
        (by rw [mul_comm b r, add_comm b r]; exact hp')⟩
  obtain ⟨hr₁, hb₁⟩ := hPair r₁ b₁ c₁ h₁ hx
  obtain ⟨hr₂, hb₂⟩ := hPair r₂ b₂ c₂ h₂ hy
  obtain ⟨hr₃, hb₃⟩ := hPair r₃ b₃ c₃ h₃ hz
  let A := (algebraicClosure H K).restrictScalars ℂ
  have hA : A = ⊤ := by
    apply top_unique
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact mem_algebraicClosure_iff'.mpr hr₁
    · exact mem_algebraicClosure_iff'.mpr hr₂
    · exact mem_algebraicClosure_iff'.mpr hr₃
    · exact mem_algebraicClosure_iff'.mpr hb₃
    · exact mem_algebraicClosure_iff'.mpr hb₂
    · exact mem_algebraicClosure_iff'.mpr hb₁
  letI : Algebra.IsAlgebraic H K := ⟨fun w => mem_algebraicClosure_iff.mp
    (show w ∈ A from hA.symm ▸ IntermediateField.mem_top)⟩
  letI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range e)) K :=
    Algebra.IsAlgebraic.trans _ H _
  have he : AlgebraicIndependent ℂ e := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    ℂ e (by simpa [Cardinal.mk_option] using hdim)).1
  have hxu := AlgebraicIndependent.option_iff.mp he
  let F := IntermediateField.adjoin ℂ (Set.range f)
  let U : F := ⟨u, IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self PUnit.unit)⟩
  have hU : Transcendental ℂ U := by
    apply (he.transcendental (some PUnit.unit)).of_ringHom_of_comp_eq (RingHom.id ℂ)
      (algebraMap F K)
    · exact fun _ _ h => h
    · exact (IsScalarTower.algebraMap_eq ℂ F K).symm
  have hX : Transcendental F x :=
    (Algebra.IsAlgebraic.transcendental_iff (Algebra.adjoin ℂ (Set.range f)) F).mp hxu.2
  exact pairSumQuadric_gram_obstruction hU hc₁ r₁ r₂ r₃ b₁ b₂ b₃ h₁ h₂ h₃ hg hX hQ rfl

end
end SaariVerification
