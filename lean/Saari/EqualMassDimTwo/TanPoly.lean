import Mathlib

/-!
# Equal-Mass (`no_dim_two`): polynomial multiplicity / square-class cores (`0 sorry`)

Pure polynomial algebra extracted from `saari_equal_mass.tex` Section 4 (tangential divisors).
Each lemma is the algebraic core of one step; the analytic set-up (flow box, orders, leading
polynomials) is supplied by the caller. Everything is over an arbitrary field of characteristic
zero (`Field K`, `CharZero K`), matching `Saari.EqualMassDimTwo.TanAlgebra.lean` style.

* `cube_eq_fourth_natDegree`, `cube_eq_fourth_deg_le_two_false` (4.5, `sec:d2-tangent-adjacent`): at a
  critical adjacent binary, `j < n` would give `B³ ∝ T⁴` for `T` a product of affine factors and
  `B` of degree `≤ 2`; a nonconstant `T` of degree `≤ 2` has root multiplicity `1` or `2`, both
  incompatible with that identity. Here the incompatibility is the degree identity
  `3·deg B = 4·deg T`, which has no solution with `deg B ≤ 2` and `1 ≤ deg T ≤ 2`.
* `eq_one_or_sq_add_add_one_of_cube_eq_one`, `primitive_cube_root_properties`,
  `rootMultiplicity_primitive_cube_root` (4.12, `sec:d2-tangent-finite-triangle`; cube-root phases): the cube
  roots of unity are `1, ω, ω²` with `ω² + ω + 1 = 0`, pairwise distinct, and `ω` is a simple
  root of `X³ - 1`.
* `even_add_rootMultiplicity_of_mul_eq_sq`, `not_mul_eq_sq_of_odd_even_rootMultiplicity`
  (4.14, `sec:d2-tangent-path`): equal square class forces root multiplicities of the same parity at
  every point; an odd multiplicity and an even multiplicity cannot occur together.
* `not_mul_eq_sq_two_simple_roots_deg_le_one` (4.14, `sec:d2-tangent-path`): a quadratic with two
  simple roots `B ∝ pk` cannot share a square class with a polynomial `R` of degree `≤ 1`
  (parity at both roots would force two distinct roots of `R`).
* `not_linear_mul_eq_sq_of_ne` (4.14, `sec:d2-tangent-path`): `B ∝ p` (one simple root) cannot share
  a square class with `R` divisible by `k` whose root differs from that of `p` (odd multiplicity
  at the root of `p`, even — indeed zero — multiplicity for `R` there).
-/

namespace Saari.EqualMass
namespace DimTwoTan

open Polynomial

section Poly

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **Degree identity behind `B³ ∝ T⁴`** (4.5, `sec:d2-tangent-adjacent`). If `B³ = c·T⁴` with `c ≠ 0`,
then `3·deg B = 4·deg T`. -/
theorem cube_eq_fourth_natDegree {B T : K[X]} {c : K} (hc : c ≠ 0)
    (h : B ^ 3 = C c * T ^ 4) : 3 * B.natDegree = 4 * T.natDegree := by
  have hdeg := congrArg natDegree h
  simp only [natDegree_pow, natDegree_C_mul hc] at hdeg
  omega

omit [CharZero K] in
/-- **`B³ ∝ T⁴` is impossible in degree `≤ 2` with nonconstant `T`** (4.5, `sec:d2-tangent-adjacent`:
"the multiplicity of a finite root of a nonconstant product `T` of affine factors is one or
two, both incompatible with that identity"). -/
theorem cube_eq_fourth_deg_le_two_false {B T : K[X]} {c : K} (hc : c ≠ 0)
    (hB : B.natDegree ≤ 2) (hT0 : 1 ≤ T.natDegree) (hT : T.natDegree ≤ 2)
    (h : B ^ 3 = C c * T ^ 4) : False := by
  have hdeg := cube_eq_fourth_natDegree hc h
  omega

omit [CharZero K] in
/-- **Cube roots factor** (4.12, `sec:d2-tangent-finite-triangle`). Every cube root of unity is `1` or a
primitive cube root of unity. -/
theorem eq_one_or_sq_add_add_one_of_cube_eq_one {a : K} (h : a ^ 3 = 1) :
    a = 1 ∨ a ^ 2 + a + 1 = 0 := by
  have hfac : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr h2

/-- **Primitive cube roots are distinct and nonzero** (4.12, `sec:d2-tangent-finite-triangle`: "up to scale and
permutation its entries are the cube roots of unity, which are nonzero and distinct"). -/
theorem primitive_cube_root_properties {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧ ω ^ 3 = 1 := by
  have h0 : ω ≠ 0 := by
    rintro rfl
    norm_num at hω
  have h1 : ω ≠ 1 := by
    intro h
    rw [h] at hω
    norm_num at hω
  have hω2 : ω ^ 2 ≠ 1 := by
    intro h2
    have hωeq : ω = -2 := by linear_combination hω - h2
    rw [hωeq] at hω
    norm_num at hω
  have hne : ω ^ 2 ≠ ω := by
    intro h2
    apply h1
    have : ω * ω = ω * 1 := by linear_combination h2
    exact mul_left_cancel₀ h0 this
  exact ⟨h0, h1, hω2, hne, by linear_combination (ω - 1) * hω⟩

omit [CharZero K] in
/-- **`X³ - 1` factors over any field** (4.12, `sec:d2-tangent-finite-triangle`). -/
theorem X_pow_three_sub_one_factor :
    (X ^ 3 - 1 : K[X]) = (X - 1) * (X ^ 2 + X + 1) := by
  ring

/-- **A primitive cube root is a simple root of `X³ - 1`** (cube-root multiplicity core of
4.12). The multiplicity is `1`: at least `1` since `ω` is a root, and not `≥ 2` since the
derivative `3X²` does not vanish at `ω` (since `ω ≠ 0`). -/
theorem rootMultiplicity_primitive_cube_root {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    (X ^ 3 - 1 : K[X]).rootMultiplicity ω = 1 := by
  have hprops := primitive_cube_root_properties hω
  have hne : (X ^ 3 - 1 : K[X]) ≠ 0 := by
    have hdeg : (X ^ 3 - 1 : K[X]).natDegree = 3 := by compute_degree!
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hroot : (X ^ 3 - 1 : K[X]).IsRoot ω := by
    rw [X_pow_three_sub_one_factor]
    simp [IsRoot.def, eval_mul, hω]
  have hge : 1 ≤ (X ^ 3 - 1 : K[X]).rootMultiplicity ω :=
    (rootMultiplicity_pos hne).mpr hroot
  have hnot : ¬ (1 < (X ^ 3 - 1 : K[X]).rootMultiplicity ω) := by
    intro hlt
    have hder := (one_lt_rootMultiplicity_iff_isRoot hne).mp hlt
    have hderiv : derivative (X ^ 3 - 1 : K[X]) = C 3 * X ^ 2 := by
      simp [derivative_sub, derivative_pow, derivative_X, derivative_one]
    have hval : (3 : K) * ω ^ 2 = 0 := by
      have := hder.2
      rw [hderiv] at this
      simp only [IsRoot.def, eval_mul, eval_C, eval_pow, eval_X] at this
      linear_combination this
    have hω0 : ω = 0 := by
      rcases mul_eq_zero.mp hval with h3 | h2
      · norm_num at h3
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    exact hprops.1 hω0
  omega

/-- **Root multiplicity of a power** (helper for the parity lemmas). -/
theorem rootMultiplicity_pow_eq {p : K[X]} (hp : p ≠ 0) (a : K) (n : ℕ) :
    (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
    ring

/-- **Parity of root multiplicities of a product that is a square** (4.14, `sec:d2-tangent-path`:
equal square class forces the same parity at every root). If `P·Q = S²` then
`mult_a P + mult_a Q` is even. -/
theorem even_add_rootMultiplicity_of_mul_eq_sq {P Q S : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : P * Q = S ^ 2) (a : K) :
    Even (P.rootMultiplicity a + Q.rootMultiplicity a) := by
  have hmul : (P * Q).rootMultiplicity a
      = P.rootMultiplicity a + Q.rootMultiplicity a :=
    rootMultiplicity_mul (mul_ne_zero hP hQ)
  have hS : S ≠ 0 := by
    intro hS0
    apply mul_ne_zero hP hQ
    rw [h, hS0]
    simp
  rw [h, rootMultiplicity_pow_eq hS a 2] at hmul
  exact ⟨S.rootMultiplicity a, by rw [← hmul]; ring⟩

/-- **Odd/even parity obstruction to a product being a square** (4.14, `sec:d2-tangent-path`).
If `mult_a P` is odd and `mult_a Q` is even, `P·Q` is not a square. -/
theorem not_mul_eq_sq_of_odd_even_rootMultiplicity {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {a : K} (hodd : Odd (P.rootMultiplicity a)) (heven : Even (Q.rootMultiplicity a)) :
    ¬ ∃ S : K[X], P * Q = S ^ 2 := by
  rintro ⟨S, hS⟩
  have hpar := even_add_rootMultiplicity_of_mul_eq_sq hP hQ hS a
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨n, hn⟩ := heven
  obtain ⟨k, hk⟩ := hpar
  omega

/-- **A quadratic with two simple roots shares no square class with a degree-`≤1`
polynomial** (4.14, `sec:d2-tangent-path`: "equal square classes of `B, R`, impossible with two
simple roots of `B` and degree at most one of `R`"). Parity at both roots `a, b` would force
`R` to vanish at both, contradicting `deg R ≤ 1` and `R ≠ 0`. -/
theorem not_mul_eq_sq_two_simple_roots_deg_le_one {a b : K} (hab : a ≠ b)
    {R S : K[X]} (hR : R ≠ 0) (hdeg : R.natDegree ≤ 1)
    (h : (X - C a) * (X - C b) * R = S ^ 2) : False := by
  classical
  have hXa : (X - C a : K[X]) ≠ 0 := X_sub_C_ne_zero a
  have hXb : (X - C b : K[X]) ≠ 0 := X_sub_C_ne_zero b
  have hP : ((X - C a) * (X - C b) : K[X]) ≠ 0 := mul_ne_zero hXa hXb
  have hpar_a := even_add_rootMultiplicity_of_mul_eq_sq hP hR h a
  have hpar_b := even_add_rootMultiplicity_of_mul_eq_sq hP hR h b
  have hmult_a : ((X - C a) * (X - C b) : K[X]).rootMultiplicity a = 1 := by
    rw [rootMultiplicity_mul hP, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_X_sub_C, ite_eq_right hab, add_zero]
  have hmult_b : ((X - C a) * (X - C b) : K[X]).rootMultiplicity b = 1 := by
    rw [rootMultiplicity_mul hP, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_X_sub_C, ite_eq_right (Ne.symm hab), zero_add]
  obtain ⟨ka, hka⟩ := hpar_a
  obtain ⟨kb, hkb⟩ := hpar_b
  rw [hmult_a] at hka
  rw [hmult_b] at hkb
  have hpos_a : 0 < R.rootMultiplicity a := by omega
  have hpos_b : 0 < R.rootMultiplicity b := by omega
  have hroot_a : R.IsRoot a := (rootMultiplicity_pos hR).mp hpos_a
  have hroot_b : R.IsRoot b := (rootMultiplicity_pos hR).mp hpos_b
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot).mpr hroot_a
  have hQb : Q.IsRoot b := by
    rw [hQ] at hroot_b
    simp only [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hroot_b
    rcases mul_eq_zero.mp hroot_b with h1 | h2
    · exfalso; exact (sub_ne_zero_of_ne (Ne.symm hab)) h1
    · exact h2
  obtain ⟨Q', hQ'⟩ := (dvd_iff_isRoot).mpr hQb
  have hdvd : (X - C a) * (X - C b) ∣ R := by
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']
    ring
  have hle := natDegree_le_of_dvd hdvd hR
  have hdeg2 : ((X - C a) * (X - C b) : K[X]).natDegree = 2 := by
    rw [natDegree_mul hXa hXb, natDegree_X_sub_C, natDegree_X_sub_C]
  omega

/-- **One simple root against a polynomial not vanishing there: no common square class**
(4.14, `sec:d2-tangent-path`: "`R` … cannot have both an even multiplicity at the root of `k` and
the required odd multiplicity at the root of `p`"). If `R` does not vanish at `a`, its
multiplicity there is `0` (even), while `X - C a` has multiplicity `1` (odd) there. -/
theorem not_linear_mul_eq_sq_of_ne {a : K} {R : K[X]} (hR : R ≠ 0)
    (ha : ¬ R.IsRoot a) : ¬ ∃ S : K[X], (X - C a) * R = S ^ 2 := by
  classical
  apply not_mul_eq_sq_of_odd_even_rootMultiplicity (X_sub_C_ne_zero a) hR
    (a := a) (by rw [rootMultiplicity_X_sub_C_self]; exact odd_one)
  rw [rootMultiplicity_eq_zero ha]
  exact ⟨0, rfl⟩

end Poly

end DimTwoTan
end Saari.EqualMass
