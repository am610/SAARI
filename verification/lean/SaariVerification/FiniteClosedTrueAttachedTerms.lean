import SaariVerification.FiniteClosedTrueAttachedForces
import SaariVerification.FiniteClosedPathOrders
import SaariVerification.MonomialTimeResonantTerm

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

/-- The local coordinates of an attached triangle with a true pair.
The edge orders `s,m,n,d` refer to signed lengths, and `a,b` are
the two orders of the true-pair position difference. -/
structure ClosedTrueAttachedTerms (k K : Type*) [Field k] [Field K] [Algebra k K] where
  N : ℤ
  timeFactor : K
  time_positive : 0 < N
  time_nonzero : timeFactor ≠ 0
  a : ℤ
  b : ℤ
  s : ℤ
  m : ℤ
  n : ℤ
  d : ℤ
  a_positive : 0 < a
  b_positive : 0 < b
  s_positive : 0 < s
  m_positive : 0 < m
  n_positive : 0 < n
  d_positive : 0 < d
  n_le_m : n ≤ m
  true_orders : a + b = 2 * s
  X : Fin 3 → K⸨X⸩
  Y : Fin 3 → K⸨X⸩
  E : Fin 3 → K⸨X⸩
  H : Fin 3 → K⸨X⸩
  r : Fin 4 → K⸨X⸩
  x : Fin 3 → K
  y : Fin 3 → K
  yz : K
  β : Fin 4 → K
  x_nonzero : ∀ i, x i ≠ 0
  y_nonzero : ∀ i, y i ≠ 0
  yz_nonzero : yz ≠ 0
  β_nonzero : ∀ i, β i ≠ 0
  X₀ : LaurentTermAt (X 0) a (x 0)
  X₁ : LaurentTermAt (X 1) 0 (x 1)
  X₂ : LaurentTermAt (X 2) (2 * d) (x 2)
  Y₀ : LaurentTermAt (Y 0) b (y 0)
  Y₁ : LaurentTermAt (Y 1) (2 * m) (y 1)
  Y₂ : LaurentTermAt (Y 2) 0 (y 2)
  Ydiff : LaurentTermAt (Y 1 - Y 0) (2 * n) yz
  length_term : ∀ i, LaurentTermAt (r i) (![s, m, n, d] i) (β i)
  regular_E : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0)
  regular_H : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0)
  true_square : X 0 * Y 0 = r 0 ^ 2
  matched_square : X 1 * Y 1 = r 1 ^ 2
  potential : let U := ∑ i, (r i)⁻¹; LaurentTermAt U 0 (U.coeff 0)
  force_plus :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C timeFactor) (0 : Derivation k K K)
    ∀ i, D (D (X i)) = trueAttachedTriangleForce X (fun i => (r i)⁻¹ ^ 3) i + E i
  force_minus :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C timeFactor) (0 : Derivation k K K)
    ∀ i, D (D (Y i)) = trueAttachedTriangleForce Y (fun i => (r i)⁻¹ ^ 3) i + H i

namespace ClosedTrueAttachedTerms

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

abbrev weight (S : ClosedTrueAttachedTerms k K) (i : Fin 4) : K⸨X⸩ := (S.r i)⁻¹ ^ 3

abbrev weightCoeff (S : ClosedTrueAttachedTerms k K) (i : Fin 4) : K := (S.β i)⁻¹ ^ 3

abbrev derivative (S : ClosedTrueAttachedTerms k K) :
    @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  scaledLaurentEuler ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ (-S.N) * HahnSeries.C S.timeFactor)
    (0 : Derivation k K K)

abbrev accelCoeff (S : ClosedTrueAttachedTerms k K) (l : ℤ) : K :=
  S.timeFactor ^ 2 * (l : K) * ((l : K) - (S.N : K))

theorem weight_term (S : ClosedTrueAttachedTerms k K) (i : Fin 4) :
    LaurentTermAt (S.weight i) (-3 * ![S.s, S.m, S.n, S.d] i) (S.weightCoeff i) := by
  simpa only [mul_neg, neg_mul] using ((S.length_term i).inv (S.β_nonzero i)).cube

theorem weight_coeff_nonzero (S : ClosedTrueAttachedTerms k K) (i : Fin 4) : S.weightCoeff i ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (S.β_nonzero i))

theorem accel_term (S : ClosedTrueAttachedTerms k K) {P : K⸨X⸩} {l : ℤ} {v : K} (h : LaurentTermAt P l v) :
    LaurentTermAt (S.derivative (S.derivative P)) (l - 2 * S.N) (S.accelCoeff l * v) :=
  h.monomial_time_acceleration (k := k) S.N S.timeFactor

theorem accel_coeff_nonzero [CharZero K] (S : ClosedTrueAttachedTerms k K) {l : ℤ}
    (h₀ : l ≠ 0) (hN : l ≠ S.N) : S.accelCoeff l ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.time_nonzero) (Int.cast_ne_zero.mpr h₀))
    (sub_ne_zero.mpr (Int.cast_injective.ne hN))

theorem smaller_order_le_true_minus (S : ClosedTrueAttachedTerms k K) : 2 * S.n ≤ S.b := by
  apply le_of_not_gt
  intro h
  have hM : S.b < 2 * S.m := by have := S.n_le_m; omega
  have h0 := (S.Ydiff.earlier h).coeff
  rw [HahnSeries.coeff_sub, (S.Y₁.earlier hM).coeff, S.Y₀.coeff, zero_sub, neg_eq_zero] at h0
  exact S.y_nonzero 0 h0

set_option maxHeartbeats 6800000 in
/-- Regular potential requires every maximal vanishing length order
to be attained by another signed length. -/
theorem largest_order_not_unique (S : ClosedTrueAttachedTerms k K) (i : Fin 4)
    (h : ∀ j, j ≠ i → (![S.s, S.m, S.n, S.d] : Fin 4 → ℤ) j < (![S.s, S.m, S.n, S.d] : Fin 4 → ℤ) i) : False := by
  classical
  let n : Fin 4 → ℤ := ![S.s, S.m, S.n, S.d]
  have hn (j : Fin 4) : 0 < n j := by
    fin_cases j
    · exact S.s_positive
    · exact S.m_positive
    · exact S.n_positive
    · exact S.d_positive
  let b (j : Fin 4) := if j = i then (S.β i)⁻¹ else 0
  have hr (j : Fin 4) : LaurentTermAt (S.r j)⁻¹ (-n i) (b j) := by
    by_cases he : j = i
    · subst j
      simpa only [b, if_pos rfl] using (S.length_term i).inv (S.β_nonzero i)
    · simpa only [b, if_neg he] using ((S.length_term j).inv (S.β_nonzero j)).earlier
        (neg_lt_neg (h j he))
  have hSum := LaurentTermAt.finset_sum Finset.univ (fun j _ => hr j)
  have he : (∑ j, b j) = (S.β i)⁻¹ := by simp [b]
  rw [he] at hSum
  exact inv_ne_zero (S.β_nonzero i) (hSum.coeff.symm.trans (S.potential.earlier (neg_lt_zero.mpr (hn i))).coeff)

end ClosedTrueAttachedTerms

end

end SaariVerification
