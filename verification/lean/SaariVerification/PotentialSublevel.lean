import SaariVerification.Newtonian
import Mathlib.Topology.Order.Compact

namespace SaariVerification

open scoped BigOperators
open Set

variable {ι : Type*} [Fintype ι]

/-- The potential bounds the reciprocal of each positive distance.
The two ordered occurrences of that edge account for the factor of two. -/
theorem inverse_distance_le_potential (x y : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (newtonDistance x y i j)⁻¹ ≤ newtonPotential x y := by
  classical
  let w (i j : ι) := (newtonDistance x y i j)⁻¹
  let R (i : ι) := ∑ j, w i j
  have hN (i j : ι) : 0 ≤ w i j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRow (i j : ι) : w i j ≤ R i :=
    Finset.single_le_sum (fun l _ => hN i l) (Finset.mem_univ j)
  have hTop : R i + R j ≤ ∑ k, R k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => Finset.sum_nonneg fun l _ => hN k l)
  have h := add_le_add (hRow i j) (hRow j i)
  have hs : w j i = w i j := by
    change (newtonDistance x y j i)⁻¹ = (newtonDistance x y i j)⁻¹
    rw [newtonDistance_comm]
  rw [hs] at h
  change w i j ≤ (∑ k, R k) / 2
  linarith only [h.trans hTop]

/-- The centered unit-inertia sphere, including collision configurations. -/
def centeredUnitInertiaSphere (ι : Type*) [Fintype ι] : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | (∑ i, p.1 i) = 0 ∧ (∑ i, p.2 i) = 0 ∧ inertia p.1 p.2 = 1}

theorem isClosed_centeredUnitInertiaSphere : IsClosed (centeredUnitInertiaSphere ι) := by
  let E := (ι → ℝ) × (ι → ℝ)
  let sx (p : E) := ∑ i, p.1 i
  let sy (p : E) := ∑ i, p.2 i
  let I (p : E) := inertia p.1 p.2
  have hx : Continuous sx := by dsimp only [sx, E]; fun_prop
  have hy : Continuous sy := by dsimp only [sy, E]; fun_prop
  have hI : Continuous I := by dsimp only [I, E, inertia]; fun_prop
  exact (isClosed_eq hx continuous_const).inter
    ((isClosed_eq hy continuous_const).inter (isClosed_eq hI continuous_const))

theorem isCompact_centeredUnitInertiaSphere : IsCompact (centeredUnitInertiaSphere ι) := by
  let box : Set (ι → ℝ) := Set.pi univ (fun _ => Icc (-1) 1)
  have hBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine (hBox.prod hBox).of_isClosed_subset isClosed_centeredUnitInertiaSphere ?_
  intro p hp
  have hBound (i : ι) : p.1 i ^ 2 + p.2 i ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ j, (p.1 j ^ 2 + p.2 j ^ 2) := Finset.single_le_sum
        (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
      _ = 1 := hp.2.2
  constructor <;> intro i _
  · have h := (le_add_of_nonneg_right (sq_nonneg (p.2 i))).trans (hBound i)
    constructor <;> nlinarith only [h]
  · have h := (le_add_of_nonneg_left (sq_nonneg (p.1 i))).trans (hBound i)
    constructor <;> nlinarith only [h]

/-- A bounded potential sublevel of centered, unit-inertia Cartesian
configurations is compact. A positive lower bound on every distance
separates this set from the collision locus. -/
theorem isCompact_centered_unit_potential_sublevel (c : ℝ) (hc : 0 < c) :
    IsCompact ({p : (ι → ℝ) × (ι → ℝ) |
      (∑ i, p.1 i) = 0 ∧ (∑ i, p.2 i) = 0 ∧ inertia p.1 p.2 = 1 ∧
      (∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)) ∧
      newtonPotential p.1 p.2 ≤ c}) := by
  classical
  let E := (ι → ℝ) × (ι → ℝ)
  let d (i j : ι) (p : E) := newtonDistance p.1 p.2 i j
  let U (p : E) := newtonPotential p.1 p.2
  let G (i j : ι) : Set E := {p | i ≠ j → c⁻¹ ≤ d i j p}
  let H : Set E := centeredUnitInertiaSphere ι
  let T := H ∩ ⋂ i, ⋂ j, G i j
  have hContD (i j : ι) : Continuous (d i j) := by
    dsimp only [d, E, newtonDistance, squaredDistance]
    fun_prop
  have hG (i j : ι) : IsClosed (G i j) := by
    by_cases h : i = j
    · simp [G, h]
    · have he : G i j = {p | c⁻¹ ≤ d i j p} := by ext p; simp [G, h]
      rw [he]
      exact isClosed_le continuous_const (hContD i j)
  have hT : IsClosed T := isClosed_centeredUnitInertiaSphere.inter (isClosed_iInter fun i => isClosed_iInter (hG i))
  have hCompact : IsCompact T := isCompact_centeredUnitInertiaSphere.of_isClosed_subset hT inter_subset_left
  have hGap {p : E} (hp : p ∈ T) (i j : ι) (hij : i ≠ j) : c⁻¹ ≤ d i j p :=
    (mem_iInter.mp (mem_iInter.mp hp.2 i) j) hij
  have hRec (i j : ι) : ContinuousOn (fun p => (d i j p)⁻¹) T := by
    by_cases h : i = j
    · subst j
      simpa only [d, newtonDistance_self, inv_zero] using (continuousOn_const :
        ContinuousOn (fun _ : E => (0 : ℝ)) T)
    · exact (hContD i j).continuousOn.inv₀
        (fun p hp => (lt_of_lt_of_le (inv_pos.mpr hc) (hGap hp i j h)).ne')
  have hU : ContinuousOn U T := by
    exact (continuousOn_finset_sum _ (fun i _ =>
      continuousOn_finset_sum _ (fun j _ => hRec i j))).div_const 2
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hCompact
  have hClosedSub : IsClosed ({p : T | U p.val ≤ c}) :=
    isClosed_le (continuousOn_iff_continuous_restrict.mp hU) continuous_const
  have hImage := hClosedSub.isCompact.image continuous_subtype_val
  convert hImage using 1
  ext p
  constructor
  · rintro ⟨hx, hy, hI, hDistinct, hLow⟩
    have hp : p ∈ T := by
      refine ⟨⟨hx, hy, hI⟩, mem_iInter.mpr fun i => mem_iInter.mpr fun j hij => ?_⟩
      exact (inv_le_comm₀ hc (newtonDistance_pos p.1 p.2 i j (hDistinct i j hij))).mpr
        ((inverse_distance_le_potential p.1 p.2 hij).trans hLow)
    exact ⟨⟨p, hp⟩, hLow, rfl⟩
  · rintro ⟨p, hLow, rfl⟩
    refine ⟨p.property.1.1, p.property.1.2.1, p.property.1.2.2, ?_, hLow⟩
    intro i j hij h
    have he : d i j p.val = 0 := by
      dsimp only [d, newtonDistance]
      rw [h]
      simp [squaredDistance]
    exact (lt_of_lt_of_le (inv_pos.mpr hc) (hGap p.property i j hij)).ne' he

/-- The Newtonian potential is continuous on collision-free shapes. -/
theorem continuousOn_newtonPotential_collisionFree :
    ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) => newtonPotential p.1 p.2)
      {p | ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)} := by
  classical
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p | ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)}
  have hRec (i j : ι) : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) =>
      (newtonDistance p.1 p.2 i j)⁻¹) S := by
    by_cases h : i = j
    · subst j
      simpa only [newtonDistance_self, inv_zero] using (continuousOn_const : ContinuousOn (fun _ => (0 : ℝ)) S)
    · have hD : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => newtonDistance p.1 p.2 i j) := by
        unfold newtonDistance squaredDistance
        fun_prop
      exact hD.continuousOn.inv₀ (fun p hp => (newtonDistance_pos _ _ _ _ (hp i j h)).ne')
  exact (continuousOn_finset_sum _ (fun i _ =>
    continuousOn_finset_sum _ (fun j _ => hRec i j))).div_const 2

end SaariVerification
