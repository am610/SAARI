import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import SaariVerification.Newtonian

/-!
The constant-distance case of the planar problem. Dividing by a fixed
labelled edge recovers the centered shape up to an overall rotation.
The sign of each normalized imaginary coordinate is fixed on the
connected time interval, including the collinear case.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open Filter

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

private def position (t : ℝ) (i : ι) : ℂ :=
  Complex.equivRealProdCLM.symm (q.x t i, q.y t i)

private def velocity (t : ℝ) (i : ι) : ℂ :=
  Complex.equivRealProdCLM.symm (q.vx t i, q.vy t i)

@[simp] private theorem position_re (t : ℝ) (i : ι) : (q.position t i).re = q.x t i := by
  simp [position, Complex.equivRealProdCLM_symm_apply, Complex.mul_re]

@[simp] private theorem position_im (t : ℝ) (i : ι) : (q.position t i).im = q.y t i := by
  simp [position, Complex.equivRealProdCLM_symm_apply, Complex.mul_im]

@[simp] private theorem velocity_re (t : ℝ) (i : ι) : (q.velocity t i).re = q.vx t i := by
  simp [velocity, Complex.equivRealProdCLM_symm_apply, Complex.mul_re]

@[simp] private theorem velocity_im (t : ℝ) (i : ι) : (q.velocity t i).im = q.vy t i := by
  simp [velocity, Complex.equivRealProdCLM_symm_apply, Complex.mul_im]

private theorem hasDerivAt_position {t : ℝ} (ht : t ∈ times) (i : ι) :
    HasDerivAt (fun τ => q.position τ i) (q.velocity t i) t := by
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((q.dx t ht i).prodMk (q.dy t ht i))

private theorem normSq_sub_position (t : ℝ) (i j : ι) :
    Complex.normSq (q.position t i - q.position t j) =
      newtonDistance (q.x t) (q.y t) i j ^ 2 := by
  rw [newtonDistance_sq]
  simp [Complex.normSq_apply, squaredDistance, pow_two]

private theorem position_ne {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    q.position t i ≠ q.position t j := by
  intro h
  apply q.distinct t ht i j hij
  exact Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)

/-- A differentiable real function with constant square is constant on
    an open connected interval. -/
theorem const_of_sq (ho : IsOpen times) (hc : IsPreconnected times)
    {f : ℝ → ℝ} {t₀ : ℝ} (h₀ : t₀ ∈ times)
    (hf : ∀ t ∈ times, DifferentiableAt ℝ f t)
    (hsq : ∀ t ∈ times, f t ^ 2 = f t₀ ^ 2) (t : ℝ) (ht : t ∈ times) :
    f t = f t₀ := by
  by_cases hbase : f t₀ = 0
  · rw [hbase]
    have h := hsq t ht
    simpa [hbase] using h
  have hne (τ : ℝ) (hτ : τ ∈ times) : f τ ≠ 0 := by
    intro hn
    have h := hsq τ hτ
    rw [hn, zero_pow (by decide : 2 ≠ 0)] at h
    exact hbase (pow_eq_zero h.symm)
  refine ho.is_const_of_deriv_eq_zero hc
    (fun τ hτ => (hf τ hτ).differentiableWithinAt) ?_ ht h₀
  intro τ hτ
  have hz : HasDerivAt (fun t => f t ^ 2) 0 τ := by
    apply (hasDerivAt_const τ (f t₀ ^ 2)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hτ] with ν hν
    exact hsq ν hν
  have he := ((hf τ hτ).hasDerivAt.pow 2).unique hz
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (hne τ hτ))

/-- For a centered planar solution with constant mutual distances, the
    orientation relative to one fixed edge is constant. -/
private theorem fixed_edge_shape [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) {t₀ : ℝ} (h₀ : t₀ ∈ times)
    (hD : ∀ t ∈ times, ∀ i j,
      newtonDistance (q.x t) (q.y t) i j ^ 2 =
        newtonDistance (q.x t₀) (q.y t₀) i j ^ 2)
    (i j : ι) (hij : j ≠ i) :
    ∃ c : ι → ℂ, ∀ t ∈ times, ∀ k,
      q.position t k = c k * (q.position t j - q.position t i) := by
  let edge (t : ℝ) := q.position t j - q.position t i
  have hedge (t : ℝ) (ht : t ∈ times) : edge t ≠ 0 := sub_ne_zero.mpr (q.position_ne ht hij)
  let a (k : ι) (t : ℝ) := (q.position t k - q.position t i) / edge t
  have hnorm (k : ι) (t : ℝ) (ht : t ∈ times) :
      Complex.normSq (a k t) = Complex.normSq (a k t₀) := by
    simp only [a, edge, Complex.normSq_div, q.normSq_sub_position, hD t ht]
  have hsub (k : ι) (t : ℝ) (ht : t ∈ times) :
      a k t - 1 = (q.position t k - q.position t j) / edge t := by
    dsimp only [a]
    field_simp [hedge t ht]
    dsimp only [edge]
    ring
  have hnorm₁ (k : ι) (t : ℝ) (ht : t ∈ times) :
      Complex.normSq (a k t - 1) = Complex.normSq (a k t₀ - 1) := by
    rw [hsub k t ht, hsub k t₀ h₀]
    simp only [edge, Complex.normSq_div, q.normSq_sub_position, hD t ht]
  have hre (k : ι) (t : ℝ) (ht : t ∈ times) : (a k t).re = (a k t₀).re := by
    have h := hnorm₁ k t ht
    simp only [Complex.normSq_sub, map_one, mul_one] at h
    linarith only [h, hnorm k t ht]
  have ha (k : ι) (t : ℝ) (ht : t ∈ times) : a k t = a k t₀ := by
    apply Complex.ext (hre k t ht)
    apply const_of_sq ho hc h₀ _ _ t ht
    · intro τ hτ
      exact Complex.imCLM.differentiableAt.comp τ
        (((q.hasDerivAt_position hτ k).sub (q.hasDerivAt_position hτ i)).div
          ((q.hasDerivAt_position hτ j).sub (q.hasDerivAt_position hτ i))
          (hedge τ hτ)).differentiableAt
    · intro τ hτ
      have he := hnorm k τ hτ
      simp only [Complex.normSq_apply, hre k τ hτ] at he
      nlinarith only [he]
  have htranslate (k : ι) (t : ℝ) (ht : t ∈ times) :
      q.position t k = a k t₀ * edge t + q.position t i := by
    rw [← ha k t ht, ← sub_eq_iff_eq_add]
    exact (div_mul_cancel₀ _ (hedge t ht)).symm
  let mean := (∑ k, a k t₀) / (Fintype.card ι : ℂ)
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun k => a k t₀ - mean, fun t ht k => ?_⟩
  have hsum : ∑ k, q.position t k = 0 := by
    apply Complex.ext
    · simpa only [Complex.re_sum, position_re, Complex.zero_re] using (hcenter t ht).1
    · simpa only [Complex.im_sum, position_im, Complex.zero_im] using (hcenter t ht).2
  have hsum' : ∑ l, (a l t₀ * edge t + q.position t i) = 0 := by
    calc
      _ = ∑ l, q.position t l := Finset.sum_congr rfl (fun l _ => (htranslate l t ht).symm)
      _ = 0 := hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum'
  have hshift : q.position t i = -mean * edge t := by
    dsimp only [mean]
    field_simp [hcard]
    linear_combination hsum'
  calc
    q.position t k = a k t₀ * edge t + q.position t i := htranslate k t ht
    _ = (a k t₀ - mean) * edge t := by rw [hshift]; ring

/-- A collision-free centered planar Newtonian solution with constant
    mutual distances is a uniform rigid rotation. -/
theorem rigid_of_constant_distances [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) {t₀ : ℝ} (h₀ : t₀ ∈ times)
    (hD : ∀ t ∈ times, ∀ i j,
      newtonDistance (q.x t) (q.y t) i j ^ 2 =
        newtonDistance (q.x t₀) (q.y t₀) i j ^ 2) :
    q.IsRigidRotation := by
  obtain ⟨j, i, hij⟩ := exists_pair_ne ι
  obtain ⟨c, hshape⟩ := q.fixed_edge_shape ho hc hcenter h₀ hD i j hij
  let edge (t : ℝ) := q.position t j - q.position t i
  let w := q.velocity t₀ j - q.velocity t₀ i
  have hedgederiv : HasDerivAt edge w t₀ :=
    (q.hasDerivAt_position h₀ j).sub (q.hasDerivAt_position h₀ i)
  have hconstant (t : ℝ) (ht : t ∈ times) :
      Complex.normSq (edge t) = Complex.normSq (edge t₀) := by
    simp only [edge, q.normSq_sub_position, hD t ht]
  have hedge : edge t₀ ≠ 0 := sub_ne_zero.mpr (q.position_ne h₀ hij)
  have hI (t : ℝ) (ht : t ∈ times) : q.moment t = q.moment t₀ := by
    unfold moment inertia
    apply Finset.sum_congr rfl
    intro k _
    have he : Complex.normSq (q.position t k) = Complex.normSq (q.position t₀ k) := by
      rw [hshape t ht k, hshape t₀ h₀ k, map_mul, map_mul]
      exact congrArg (fun d : ℝ => Complex.normSq (c k) * d) (hconstant t ht)
    simpa [Complex.normSq_apply, pow_two] using he
  let μ := w / edge t₀
  have hv (k : ι) : q.velocity t₀ k = μ * q.position t₀ k := by
    have hd := (hedgederiv.const_mul (c k)).congr_of_eventuallyEq
      (f₁ := fun τ => q.position τ k) (by
        filter_upwards [ho.mem_nhds h₀] with τ hτ
        exact hshape τ hτ k)
    rw [(q.hasDerivAt_position h₀ k).unique hd, hshape t₀ h₀ k]
    change c k * w = w / edge t₀ * (c k * edge t₀)
    field_simp [hedge]
    ring
  have hμ : μ.re = 0 := by
    have dre : HasDerivAt (fun t => (edge t).re) w.re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hedgederiv
    have dim : HasDerivAt (fun t => (edge t).im) w.im t₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hedgederiv
    have hz : HasDerivAt (fun t => (edge t).re ^ 2 + (edge t).im ^ 2) 0 t₀ := by
      apply (hasDerivAt_const t₀ (Complex.normSq (edge t₀))).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds h₀] with τ hτ
      simpa [Complex.normSq_apply, pow_two] using hconstant τ hτ
    have he := ((dre.pow 2).add (dim.pow 2)).unique hz
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
    have hdot : w.re * (edge t₀).re + w.im * (edge t₀).im = 0 := by
      nlinarith only [he]
    dsimp only [μ]
    rw [Complex.div_re, ← add_div, hdot, zero_div]
  let ω := μ.im
  have hvxy (k : ι) :
      q.vx t₀ k = -ω * q.y t₀ k ∧ q.vy t₀ k = ω * q.x t₀ k := by
    constructor
    · simpa [Complex.mul_re, hμ, ω, neg_mul] using congrArg Complex.re (hv k)
    · simpa [Complex.mul_im, hμ, ω, mul_comm] using congrArg Complex.im (hv k)
  have hL : q.angular t₀ = ω * q.moment t₀ := by
    unfold angular angularMomentum moment inertia
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [(hvxy k).1, (hvxy k).2]; ring)
  have hT : q.twiceKinetic t₀ = ω ^ 2 * q.moment t₀ := by
    unfold twiceKinetic speedSquared moment inertia
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [(hvxy k).1, (hvxy k).2]; ring)
  apply q.rigid_of_angular_equality ho hc h₀ hI
  rw [hL, ← q.virial_of_constant_inertia ho h₀ hI, hT]
  ring

/-- All ordered squared distances. The diagonal entries are zero and the two
    orientations of an edge agree. -/
def squaredDistanceProfile (t : ℝ) (ij : ι × ι) : ℝ :=
  squaredDistance (q.x t ij.1, q.y t ij.1) (q.x t ij.2, q.y t ij.2)

/-- Finiteness of the distance image suffices for rigid rotation. This is the
    real dynamical implication used once the algebraic reduction gives a
    finite set of distance profiles. -/
theorem rigid_of_finite_distance_image [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) {t₀ : ℝ} (h₀ : t₀ ∈ times)
    (hfinite : (q.squaredDistanceProfile '' times).Finite) : q.IsRigidRotation := by
  apply q.rigid_of_constant_distances ho hc hcenter h₀
  intro t ht i j
  let f (τ : ℝ) := q.squaredDistanceProfile τ (i, j)
  have hf : (f '' times).Finite := by
    simpa only [Set.image_image, Function.comp_def] using
      hfinite.image (fun p : ι × ι → ℝ => p (i, j))
  have hcont : ContinuousOn f times := by
    intro τ hτ
    unfold f squaredDistanceProfile squaredDistance
    exact ((((q.dx τ hτ i).sub (q.dx τ hτ j)).pow 2).add
      (((q.dy τ hτ i).sub (q.dy τ hτ j)).pow 2)).continuousAt.continuousWithinAt
  have hconn := (hc.image f hcont).ordConnected
  have ht' : f t ∈ f '' times := Set.mem_image_of_mem f ht
  have h₀' : f t₀ ∈ f '' times := Set.mem_image_of_mem f h₀
  rw [newtonDistance_sq, newtonDistance_sq]
  change f t = f t₀
  by_contra he
  rcases lt_or_gt_of_ne he with h | h
  · exact Set.Icc_infinite h (hf.subset (hconn.out ht' h₀'))
  · exact Set.Icc_infinite h (hf.subset (hconn.out h₀' ht'))

end
end SaariVerification.NewtonianTrajectory
