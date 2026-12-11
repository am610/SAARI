import SaariVerification.InfinityAdjacentCircularColumns

namespace SaariVerification

/-- A divided signed length and a unit large component determine the
divided small component of an adjacent zero edge. -/
theorem infinity_adjacent_divided_small_component {A : Type*} [CommRing A] [IsDomain A]
    (z h x : A) (n : ℕ) (u : Aˣ) (hh : IsUnit h)
    (hSq : h * x = z ^ n * (u : A) ^ 2) :
    ∃ a : A, (u : A) ^ 2 = h * a ∧ x = z ^ n * a := by
  let v := hh.unit
  let a := (↑v⁻¹ : A) * (u : A) ^ 2
  have ha : h * a = (u : A) ^ 2 := by
    rw [show h = (v : A) from hh.unit_spec.symm, show a = (↑v⁻¹ : A) * (u : A) ^ 2 from rfl,
      ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨a, ha.symm, ?_⟩
  apply mul_left_cancel₀ hh.ne_zero
  rw [hSq, mul_left_comm, ha]

end SaariVerification
