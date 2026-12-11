import SaariVerification.SignedDistances
import Mathlib.Topology.Connected.Basic

namespace SaariVerification

private theorem subset_of_unique_closed_component {X κ : Type*} [TopologicalSpace X] [Finite κ]
    (S : Set X) (C : κ → Set X) (hS : IsPreconnected S) (hC : ∀ i, IsClosed (C i))
    (hCover : ∀ x ∈ S, ∃! i, x ∈ C i) {x₀ : X} (hx₀ : x₀ ∈ S)
    (i₀ : κ) (hi₀ : x₀ ∈ C i₀) : S ⊆ C i₀ := by
  classical
  let T := ⋃ i : {i : κ // i ≠ i₀}, C i.val
  have hT : IsClosed T := isClosed_iUnion_of_finite fun i => hC i.val
  have hUnion : S ⊆ C i₀ ∪ T := by
    intro x hx
    obtain ⟨i, hi, _⟩ := hCover x hx
    by_cases he : i = i₀
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, he⟩, hi⟩)
  intro x hx
  by_contra hNot
  have hxT := (hUnion hx).resolve_left hNot
  obtain ⟨y, hy, hy₀, hyT⟩ := isPreconnected_closed_iff.mp hS (C i₀) T
    (hC i₀) hT hUnion ⟨x₀, hx₀, hi₀⟩ ⟨x, hx, hxT⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyT
  obtain ⟨j, _, hj⟩ := hCover y hy
  exact i.property ((hj i.val hi).trans (hj i₀ hy₀).symm)

namespace NewtonianTrajectory

noncomputable section

variable {ι : Type*}

/-- Complex points cut out by an ideal of signed-distance polynomials. -/
def signedDistanceZeroSet (I : Ideal (DistancePolynomial ι)) : Set ((ι × ι) → ℂ) :=
  {r | ∀ p ∈ I, MvPolynomial.aeval r p = 0}

private theorem continuous_distancePolynomial_eval (p : DistancePolynomial ι) :
    Continuous (fun r : (ι × ι) → ℂ => MvPolynomial.aeval r p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using continuous_const (y := a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (continuous_apply i)

theorem isClosed_signedDistanceZeroSet (I : Ideal (DistancePolynomial ι)) :
    IsClosed (signedDistanceZeroSet I) := by
  have he : signedDistanceZeroSet I = ⋂ p : I, {r | MvPolynomial.aeval r (p : DistancePolynomial ι) = 0} := by
    ext r
    constructor
    · intro h
      exact Set.mem_iInter.mpr fun p => h p.val p.property
    · intro h p hp
      exact Set.mem_iInter.mp h ⟨p, hp⟩
  rw [he]
  exact isClosed_iInter fun p => isClosed_eq (continuous_distancePolynomial_eval p.val) continuous_const

variable [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- If a connected set meets only one component at each point, a
single component contains the entire set. An orbit point selects its
own signed-distance closure among those components. -/
theorem signedDistance_point_of_component_family {κ : Type*} [Finite κ]
    (S : Set ((ι × ι) → ℂ)) (I : κ → Ideal (DistancePolynomial ι)) (k : κ)
    (hI : I k = q.signedDistanceIdeal) (hS : IsPreconnected S)
    (hCover : ∀ r ∈ S, ∃! i, r ∈ signedDistanceZeroSet (I i))
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hAnchor : (fun e => (q.signedDistanceProfile t₀ e : ℂ)) ∈ S)
    (r : (ι × ι) → ℂ) (hr : r ∈ S) :
    ∃ ev : q.SignedDistanceCoordinateRing →ₐ[ℂ] ℂ, ∀ e, ev (q.signedCoordinate e) = r e := by
  have hAnchor' : (fun e => (q.signedDistanceProfile t₀ e : ℂ)) ∈ signedDistanceZeroSet (I k) := by
    rw [hI]
    intro p hp
    exact RingHom.mem_ker.mp ((Ideal.mem_iInf.mp hp) ⟨t₀, ht₀⟩)
  have hSubset := subset_of_unique_closed_component S (fun i => signedDistanceZeroSet (I i)) hS
    (fun i => isClosed_signedDistanceZeroSet (I i)) hCover hAnchor k hAnchor'
  have h : r ∈ signedDistanceZeroSet (I k) := hSubset hr
  rw [hI] at h
  let ev := Ideal.Quotient.liftₐ q.signedDistanceIdeal (MvPolynomial.aeval r) h
  refine ⟨ev, fun e => ?_⟩
  change MvPolynomial.aeval r (MvPolynomial.X e) = r e
  rw [MvPolynomial.aeval_X]

end

end NewtonianTrajectory
end SaariVerification
