import SaariVerification.FiniteBoundaryGraph

namespace SaariVerification

/-- A constant coordinate on the plane section of a sphere forces
both other coordinates to be constant. -/
theorem conic_other_coordinates_constant {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (x y z : K) (S Q : k) (hS : x + y + z = algebraMap k K S)
    (hQ : x ^ 2 + y ^ 2 + z ^ 2 = algebraMap k K Q)
    (hx : x ∈ (algebraMap k K).range) :
    y ∈ (algebraMap k K).range ∧ z ∈ (algebraMap k K).range := by
  let m := algebraMap k K
  obtain ⟨a, ha⟩ := hx
  let d := S - a
  have hd : y + z = m d := by
    dsimp only [d]
    rw [map_sub, ha, ← hS]
    ring
  have hdif : (y - z) ^ 2 = m (2 * (Q - a ^ 2) - d ^ 2) := by
    rw [map_sub, map_mul, map_sub, map_pow, map_pow, map_ofNat, ha, ← hd, ← hQ]
    ring
  obtain ⟨b, hb⟩ := in_groundField_of_square_in_groundField (k := k) ⟨_, hdif.symm⟩
  have hTwo : (2 : K) ≠ 0 := by norm_num
  constructor
  · refine ⟨(d + b) / 2, ?_⟩
    rw [map_div₀, map_add, map_ofNat, ← hd, hb, div_eq_iff hTwo]
    ring
  · refine ⟨(d - b) / 2, ?_⟩
    rw [map_div₀, map_sub, map_ofNat, ← hd, hb, div_eq_iff hTwo]
    ring

/-- On the same conic, two equal coordinates must be constant. -/
theorem conic_equal_coordinate_constant {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (x y z : K) (S Q : k) (hS : x + y + z = algebraMap k K S)
    (hQ : x ^ 2 + y ^ 2 + z ^ 2 = algebraMap k K Q)
    (hEq : x = y) : x ∈ (algebraMap k K).range := by
  let m := algebraMap k K
  rw [← hEq] at hS hQ
  have hz : z = m S - 2 * x := by linear_combination hS
  have he : (6 * x - 2 * m S) ^ 2 = m (6 * Q - 2 * S ^ 2) := by
    rw [map_sub, map_mul, map_mul, map_ofNat, map_ofNat, map_pow, ← hQ, hz]
    ring
  obtain ⟨a, ha⟩ := in_groundField_of_square_in_groundField (k := k) ⟨_, he.symm⟩
  refine ⟨(a + 2 * S) / 6, ?_⟩
  rw [map_div₀, map_add, map_mul, map_ofNat, map_ofNat, div_eq_iff (by norm_num : (6 : K) ≠ 0)]
  linear_combination ha

/-- A signed pair with normalized product equal to its sum has both
entries constant if its sum is constant. -/
theorem normalized_pair_constants_of_constant_sum {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (r b : K) (hProd : r * b = r + b) (hSum : r + b ∈ (algebraMap k K).range) :
    r ∈ (algebraMap k K).range ∧ b ∈ (algebraMap k K).range := by
  let m := algebraMap k K
  obtain ⟨a, ha⟩ := hSum
  have he : (r - b) ^ 2 = m (a ^ 2 - 4 * a) := by
    rw [map_sub, map_pow, map_mul, map_ofNat, ha]
    linear_combination -4 * hProd
  obtain ⟨d, hd⟩ := in_groundField_of_square_in_groundField (k := k) ⟨_, he.symm⟩
  have hTwo : (2 : K) ≠ 0 := by norm_num
  refine ⟨⟨(a + d) / 2, ?_⟩, ⟨(a - d) / 2, ?_⟩⟩
  · rw [map_div₀, map_add, map_ofNat, ha, hd, div_eq_iff hTwo]
    ring
  · rw [map_div₀, map_sub, map_ofNat, ha, hd, div_eq_iff hTwo]
    ring

end SaariVerification
