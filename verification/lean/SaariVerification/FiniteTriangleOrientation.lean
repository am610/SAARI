import SaariVerification.FiniteTriangleOrders

namespace SaariVerification

private theorem triangle_injective_circular_column {K : Type*} [Field K]
    (x y : Fin 3 → K) (hDistinct : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j)
    (hSquare : ∀ i j, (x i - x j) * (y i - y j) = 0)
    (h01 : x 0 ≠ x 1) : Function.Injective x := by
  have hY01 : y 0 = y 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp (hSquare 0 1)).resolve_left (sub_ne_zero.mpr h01))
  have hY (i : Fin 3) : y i = y 0 := by
    by_contra h
    have h₀ : x i = x 0 := sub_eq_zero.mp
      ((mul_eq_zero.mp (hSquare i 0)).resolve_right (sub_ne_zero.mpr h))
    have h₁ : x i = x 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (hSquare i 1)).resolve_right (sub_ne_zero.mpr (hY01 ▸ h)))
    exact h01 (h₀.symm.trans h₁)
  intro i j h
  by_contra hij
  exact ((hDistinct i j hij).resolve_left (fun he => he h)) ((hY i).trans (hY j).symm)

/-- When all three signed length residues vanish and each edge has a
nonzero separation, all three unit differences belong to one circular
column. -/
theorem nontrue_triangle_unit_circular_column {A : Type*} [CommRing A] [IsLocalRing A]
    (x y : Fin 3 → A)
    (hDistinct : ∀ i j, i ≠ j → IsUnit (x i - x j) ∨ IsUnit (y i - y j))
    (hSquare : ∀ i j, IsLocalRing.residue A ((x i - x j) * (y i - y j)) = 0) :
    (∀ i j, i ≠ j → IsUnit (x i - x j)) ∨ (∀ i j, i ≠ j → IsUnit (y i - y j)) := by
  let ρ := IsLocalRing.residue A
  let p := ρ ∘ x
  let q := ρ ∘ y
  have hDifference {a b : A} (h : IsUnit (a - b)) : ρ a ≠ ρ b := by
    apply sub_ne_zero.mp
    rw [← map_sub]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h
  have hDistinct' (i j : Fin 3) (hij : i ≠ j) : p i ≠ p j ∨ q i ≠ q j := by
    exact (hDistinct i j hij).imp hDifference hDifference
  have hSquare' (i j : Fin 3) : (p i - p j) * (q i - q j) = 0 := by
    simpa only [p, q, Function.comp_apply, map_mul, map_sub] using hSquare i j
  have hUnit (v : Fin 3 → A) (hv : Function.Injective (ρ ∘ v)) (i j : Fin 3) (hij : i ≠ j) :
      IsUnit (v i - v j) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, sub_ne_zero]
    exact fun he => hij (hv he)
  rcases hDistinct' 0 1 (by decide) with hp | hq
  · exact Or.inl (hUnit x (triangle_injective_circular_column p q hDistinct' hSquare' hp))
  · have hInjective := triangle_injective_circular_column q p
      (fun i j h => (hDistinct' i j h).symm)
      (fun i j => (mul_comm _ _).trans (hSquare' i j)) hq
    exact Or.inr (hUnit y hInjective)

end SaariVerification
