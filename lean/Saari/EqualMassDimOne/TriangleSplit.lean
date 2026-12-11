import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod

open Polynomial
open scoped Polynomial

namespace Saari.EqualMass

/-- A common root kills the fixed-size resultant even when specialization
lowers one or both degrees. -/
theorem triangle_resultant_vanishes {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (u : K) (F G : R[X]) {m n : ℕ}
    (hf : F.natDegree ≤ m) (hg : G.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hu : F.eval₂ φ u = 0) (hv : G.eval₂ φ u = 0) :
    φ (F.resultant G m n) = 0 := by
  obtain ⟨A, B, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant F G hf hg hmn
  have he := congrArg (eval₂RingHom φ u) h
  simpa [coe_eval₂RingHom, eval₂_add, eval₂_mul, hu, hv] using he.symm

/-- If the first leading coefficient survives, an upper bound for the second
degree suffices in the modular coprimality test. -/
theorem triangle_resultant_ne_zero {K : Type*} [Field K] (F G : K[X]) {m n : ℕ}
    (hf : F.natDegree = m) (hlc : F.coeff m ≠ 0) (hg : G.natDegree ≤ n)
    (hcop : IsCoprime F G) : F.resultant G m n ≠ 0 := by
  subst m
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (pow_ne_zero _ hlc) (resultant_ne_zero F G hcop)

/-- Reduction at a split prime excludes a common root in every field of
characteristic zero. The outer variable of F and G is the conic parameter;
their coefficients are integer polynomials in the profile root. -/
theorem triangle_no_common_root_of_split_prime
    {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (r : ι → ZMod p)
    (P : ℤ[X]) (F G : (ℤ[X])[X]) {m n : ℕ}
    (hp : P.Monic) (hdeg : P.natDegree ≠ 0)
    (hsplit : P.map (Int.castRingHom (ZMod p)) = ∏ i ∈ s, (X - C (r i)))
    (hf : F.natDegree ≤ m) (hg : G.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hmod : ∀ i ∈ s,
      let e := eval₂RingHom (Int.castRingHom (ZMod p)) (r i)
      (F.map e).natDegree = m ∧ (F.map e).coeff m ≠ 0 ∧ IsCoprime (F.map e) (G.map e))
    {K : Type*} [Field K] [CharZero K] (a u : K)
    (ha : P.eval₂ (Int.castRingHom K) a = 0)
    (hFu : F.eval₂ (eval₂RingHom (Int.castRingHom K) a) u = 0)
    (hGu : G.eval₂ (eval₂RingHom (Int.castRingHom K) a) u = 0) : False := by
  classical
  let H := F.resultant G m n
  let red := Int.castRingHom (ZMod p)
  have hH : H.eval₂ (Int.castRingHom K) a = 0 :=
    triangle_resultant_vanishes _ u F G hf hg hmn hFu hGu
  have hz : P.resultant H = 0 := by
    apply (Int.cast_injective (α := K))
    rw [Int.cast_zero]
    exact triangle_resultant_vanishes _ a P H le_rfl le_rfl (Or.inl hdeg) ha hH
  have hn : (H.map red).natDegree ≤ H.natDegree := natDegree_map_le
  have hval (i : ι) (hi : i ∈ s) : (H.map red).eval (r i) ≠ 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hmod i hi
    rw [← eval₂_eq_eval_map]
    change eval₂RingHom red (r i) (F.resultant G m n) ≠ 0
    let e := eval₂RingHom red (r i)
    rw [← resultant_map_map F G m n e]
    have hG : (G.map e).natDegree ≤ n := (natDegree_map_le (f := e) (p := G)).trans hg
    exact triangle_resultant_ne_zero (F.map e) (G.map e) (m := m) (n := n) h₁ h₂ hG h₃
  have hz' := congrArg red hz
  rw [map_zero, ← resultant_map_map P H P.natDegree H.natDegree red, ← hp.natDegree_map red] at hz'
  change P.map red = _ at hsplit
  rw [hsplit, resultant_prod_left _ _ _ _ (by simp) hn] at hz'
  apply (Finset.prod_ne_zero_iff.mpr ?_) hz'
  intro i hi
  simpa only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn] using hval i hi

end Saari.EqualMass
