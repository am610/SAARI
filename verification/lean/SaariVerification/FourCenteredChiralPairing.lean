import SaariVerification.FiniteTriangleCenteredInvariants

namespace SaariVerification

open scoped BigOperators

/-- The two circular position-velocity pairings are separately
constant by the inertia and angular momentum identities. -/
theorem four_centered_chiral_pairings {k F : Type*} [Field k] [Field F] [Algebra k F]
    (D : Derivation k F F) (x y : Fin 3 → F) (p q : F) (I J : k)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    let X := Fin.cons (α := fun _ => F) (3 * p) (fun i => x i - p)
    let Y := Fin.cons (α := fun _ => F) (3 * q) (fun i => y i - q)
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * D (Y i) - D (X i) * Y i)) = algebraMap k F J →
    2 * (12 * (p * D q) + ∑ i, x i * D (y i)) = algebraMap k F J ∧
      2 * (12 * (D p * q) + ∑ i, D (x i) * y i) = -(algebraMap k F J) := by
  intro X Y hMoment hAngular
  let u := ∑ i, X i * D (Y i)
  let v := ∑ i, D (X i) * Y i
  have hDiff : u - v = algebraMap k F J := by
    rw [Finset.sum_sub_distrib] at hAngular
    exact hAngular
  have hSum : u + v = 0 := by
    have h := congrArg D hMoment
    rw [D.map_algebraMap, map_sum] at h
    have he : (∑ i, D (X i * Y i)) = u + v := by
      simp only [D.leibniz, smul_eq_mul, Finset.sum_add_distrib, u, v, mul_comm (Y _) (D (X _))]
    exact he ▸ h
  have hDx : ∑ i, (D ∘ x) i = 0 := by
    change (∑ i, D (x i)) = 0
    rw [← map_sum D, hx, map_zero]
  have hDy : ∑ i, (D ∘ y) i = 0 := by
    change (∑ i, D (y i)) = 0
    rw [← map_sum D, hy, map_zero]
  have hu : u = 12 * (p * D q) + ∑ i, x i * D (y i) := by
    change (∑ i, X i * (D ∘ Y) i) = _
    rw [show D ∘ Y = Fin.cons (α := fun _ => F) (3 * D q) (fun j => D (y j) - D q) from
      derivation_four_centered_column D y q]
    exact four_centered_pairing x (D ∘ y) p (D q) hx hDy
  have hv : v = 12 * (D p * q) + ∑ i, D (x i) * y i := by
    change (∑ i, (D ∘ X) i * Y i) = _
    rw [show D ∘ X = Fin.cons (α := fun _ => F) (3 * D p) (fun j => D (x j) - D p) from
      derivation_four_centered_column D x p]
    exact four_centered_pairing (D ∘ x) y (D p) q hDx hy
  rw [← hu, ← hv]
  exact ⟨by linear_combination hSum + hDiff, by linear_combination hSum - hDiff⟩

end SaariVerification
