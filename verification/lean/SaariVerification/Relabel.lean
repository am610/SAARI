import Mathlib.Algebra.MvPolynomial.Rename
import SaariVerification.DistanceAlgebra

/-!
Permuting the equal-mass labels preserves the trajectory equations and the
Krull dimension of the ordered squared-distance closure.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

theorem acceleration_relabel (x y c : ι → ℝ) (e : Equiv.Perm ι) (i : ι) :
    newtonAcceleration (x ∘ e) (y ∘ e) (c ∘ e) i = newtonAcceleration x y c (e i) := by
  unfold newtonAcceleration
  exact Equiv.sum_comp e (fun j => (c j - c (e i)) / newtonDistance x y (e i) j ^ 3)

theorem newtonPotential_relabel (x y : ι → ℝ) (e : Equiv.Perm ι) :
    newtonPotential (x ∘ e) (y ∘ e) = newtonPotential x y := by
  change (∑ i, ∑ j, (newtonDistance x y (e i) (e j))⁻¹) / 2 =
    (∑ i, ∑ j, (newtonDistance x y i j)⁻¹) / 2
  congr 1
  calc
    _ = ∑ i, ∑ j, (newtonDistance x y (e i) j)⁻¹ :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp e (fun j => (newtonDistance x y (e i) j)⁻¹))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, (newtonDistance x y i j)⁻¹)

/-- Interpret new label `i` as old label `e i`. -/
def relabel (e : Equiv.Perm ι) : NewtonianTrajectory ι times where
  x t := q.x t ∘ e
  y t := q.y t ∘ e
  vx t := q.vx t ∘ e
  vy t := q.vy t ∘ e
  distinct t ht i j h := q.distinct t ht (e i) (e j) (e.injective.ne h)
  dx t ht i := q.dx t ht (e i)
  dy t ht i := q.dy t ht (e i)
  dvx t ht i := by
    rw [acceleration_relabel]
    exact q.dvx t ht (e i)
  dvy t ht i := by
    rw [acceleration_relabel]
    exact q.dvy t ht (e i)

theorem relabel_moment (e : Equiv.Perm ι) (t : ℝ) :
    (q.relabel e).moment t = q.moment t := by
  unfold moment inertia
  exact Equiv.sum_comp e (fun i => (q.x t i) ^ 2 + (q.y t i) ^ 2)

theorem relabel_centered (e : Equiv.Perm ι) (h : q.IsCentered) : (q.relabel e).IsCentered := by
  intro t ht
  change (∑ i, q.x t (e i)) = 0 ∧ (∑ i, q.y t (e i)) = 0
  rw [Equiv.sum_comp e (q.x t), Equiv.sum_comp e (q.y t)]
  exact h t ht

theorem relabel_rigid_iff (e : Equiv.Perm ι) : (q.relabel e).IsRigidRotation ↔ q.IsRigidRotation := by
  constructor
  · rintro ⟨ω, h⟩
    refine ⟨ω, fun t₀ ht₀ t ht i => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h t₀ ht₀ t ht j
  · rintro ⟨ω, h⟩
    exact ⟨ω, fun t₀ ht₀ t ht i => h t₀ ht₀ t ht (e i)⟩

private theorem relabel_distanceIdeal (e : Equiv.Perm ι) :
    (q.relabel e).distanceIdeal =
      q.distanceIdeal.comap (MvPolynomial.renameEquiv ℂ (e.prodCongr e)).toRingEquiv.toRingHom := by
  ext p
  change _ ↔ MvPolynomial.rename (e.prodCongr e) p ∈ q.distanceIdeal
  simp only [distanceIdeal, Ideal.mem_iInf, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  have he (t : ℝ) :
      q.distanceEvaluation t (MvPolynomial.rename (e.prodCongr e) p) =
        (q.relabel e).distanceEvaluation t p := by
    unfold distanceEvaluation
    rw [MvPolynomial.aeval_rename]
    rfl
  simp only [he]

/-- Relabeling induces an algebra isomorphism of squared-distance closures. -/
def relabel_distanceRingEquiv (e : Equiv.Perm ι) :
    (q.relabel e).DistanceCoordinateRing ≃ₐ[ℂ] q.DistanceCoordinateRing := by
  let f := MvPolynomial.renameEquiv ℂ (e.prodCongr e)
  refine Ideal.quotientEquivAlg (q.relabel e).distanceIdeal (J := q.distanceIdeal) f ?_
  change q.distanceIdeal = (q.relabel e).distanceIdeal.map f.toRingEquiv.toRingHom
  rw [q.relabel_distanceIdeal e]
  exact (Ideal.map_comap_of_surjective f.toRingEquiv.toRingHom f.surjective _).symm

private theorem krullDim_le_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (f : S ≃+* R) :
    ringKrullDim R ≤ ringKrullDim S := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f.toRingHom)
  intro p r h
  exact lt_of_le_of_ne
    ((Ideal.comap_le_comap_iff_of_surjective f.toRingHom f.surjective _ _).mpr h.le)
    (fun he => (not_le_of_gt h)
      ((Ideal.comap_le_comap_iff_of_surjective f.toRingHom f.surjective _ _).mp he.ge))

theorem relabel_distanceRing_krullDim (e : Equiv.Perm ι) :
    ringKrullDim (q.relabel e).DistanceCoordinateRing = ringKrullDim q.DistanceCoordinateRing := by
  let f := (q.relabel_distanceRingEquiv e).toRingEquiv
  exact le_antisymm (krullDim_le_of_ringEquiv f.symm) (krullDim_le_of_ringEquiv f)

end
end SaariVerification.NewtonianTrajectory
