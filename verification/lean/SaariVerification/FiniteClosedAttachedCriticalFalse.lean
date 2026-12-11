import SaariVerification.FiniteClosedAttachedChiralJet
import SaariVerification.FiniteClosedAttachedExteriorChiral
import SaariVerification.FiniteClosedAttachedCriticalReferences
import SaariVerification.FiniteClosedAttachedCriticalCoefficients

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

set_option maxRecDepth 5000 in
set_option maxHeartbeats 19200000 in
/-- The critical attached nontrue triangle is impossible in the
centered Laurent equations. The chiral identity and the paired force
equation require different coefficients at the same degree. -/
theorem closed_attached_critical_centered_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s d : ℤ) (hd : 0 < d) (hInner : 3 * d = s) (hTime : 2 * N = 3 * s)
    (a : K) (ha : a ≠ 0) (X Y E H : Fin 3 → K⸨X⸩) (x y e β : Fin 3 → K)
    (p q rA U : K⸨X⸩) (r : Fin 3 → K⸨X⸩) (A B βA η : K) (hβA : βA ≠ 0)
    (hβ : ∀ i, β i ≠ 0) (hR : ∀ i, LaurentTermAt (r i) s (β i))
    (hX : ∀ i, LaurentTermAt (X i) 0 (x i)) (hY : ∀ i, LaurentTermAt (Y i) (2 * s) (y i))
    (hCenter : ∑ i, X i = 0) (hSq : ∀ i, triangleEdgeProduct X Y i = (r i) ^ 2)
    (hRA : LaurentTermAt rA d βA) (hSqA : A * B = βA ^ 2)
    (hP : LaurentTermAt p 0 (p.coeff 0)) (hQ : LaurentTermAt q 0 (B / 4))
    (hA : LaurentTermAt (4 * p - X 0) (2 * d) A) (hE : ∀ i, LaurentTermAt (E i) (-d) (e i))
    (hU : LaurentTermAt U 0 (U.coeff 0)) (hPotential : U = (∑ i, (r i)⁻¹) + rA⁻¹) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 3) := (r i)⁻¹ ^ 3
    let c := B * βA⁻¹ ^ 3
    let v : Fin 3 → K := ![2 / 3, -1 / 3, -1 / 3]
    LaurentTermAt (D (D p)) (-d) (-(A * βA⁻¹ ^ 3) / 3) →
    LaurentTermAt (D (D q)) (-s) (-c / 3) →
    (∀ i, LaurentTermAt (H i) (-s) (c * v i)) →
    (∀ i, D (D (X i)) = triangleWeightedForce W X i + E i) →
    (∀ i, D (D (Y i)) = triangleWeightedForce W Y i + H i) →
    12 * (D p * q) + ∑ i, Y i * D (X i) = HahnSeries.single 0 η → False := by
  intro t D W c v hAccP hAccQ hH hFX hFY hChiral
  let j := 2 * d
  let ell (l : ℤ) := a ^ 2 * (l : K) * ((l : K) - (N : K))
  let ξ (i : Fin 3) := (X i).coeff j
  let w (i : Fin 3) := (β i)⁻¹ ^ 3
  let Xₑ := triangleCircularDifferences X
  let Yₑ := triangleCircularDifferences Y
  let xₑ := triangleCircularDifferences x
  let yₑ := triangleCircularDifferences y
  let ξₑ := triangleCircularDifferences ξ
  have hj : 0 < j := by dsimp only [j]; omega
  have hEIdx : -3 * s + j < -d := by dsimp only [j]; omega
  have hJIdx : j - 2 * N = -3 * s + j := by omega
  have hEx {Z : Fin 3 → K⸨X⸩} {z : Fin 3 → K} {n : ℤ}
      (hz : ∀ i, LaurentTermAt (Z i) n (z i)) (i : Fin 3) :
      LaurentTermAt (triangleCircularDifferences Z i) n (triangleCircularDifferences z i) := by
    fin_cases i
    · exact (hz 1).sub (hz 0)
    · exact (hz 2).sub (hz 1)
    · exact (hz 0).sub (hz 2)
  have hXE (i : Fin 3) : LaurentTermAt (Xₑ i) 0 (xₑ i) := hEx hX i
  have hYE (i : Fin 3) : LaurentTermAt (Yₑ i) (2 * s) (yₑ i) := hEx hY i
  have hS (i : Fin 3) : triangleEdgeProduct x y i = (β i) ^ 2 := by
    have h := ((hXE i).mul (hYE i)).coeff
    change (triangleCircularDifferences X i * triangleCircularDifferences Y i).coeff (0 + 2 * s) = _ at h
    rw [zero_add, ← triangle_edge_product_eq_circular_differences, hSq, (hR i).sq.coeff,
      ← triangle_edge_product_eq_circular_differences] at h
    exact h.symm
  have hSn (i : Fin 3) : xₑ i * yₑ i ≠ 0 := by
    change triangleCircularDifferences x i * triangleCircularDifferences y i ≠ 0
    rw [← triangle_edge_product_eq_circular_differences, hS]
    exact pow_ne_zero 2 (hβ i)
  have hy : y 1 ≠ y 2 := by
    intro he
    have h : yₑ 1 = 0 := by change y 2 - y 1 = 0; rw [he, sub_self]
    exact right_ne_zero_of_mul (hSn 1) h
  obtain ⟨hp', hG⟩ := closed_attached_critical_exterior_chiral (k := k) N s d hd hInner hTime
    a ha p q A B βA hβA hSqA hP hQ hAccP hAccQ
  have hfour : LaurentTermAt (4 : K⸨X⸩) 0 (4 : K) := by
    simpa only [← HahnSeries.C_apply, map_ofNat] using LaurentTermAt.const (4 : K)
  have hInc (l : ℤ) (hl : 0 < l) (hld : l ≤ 2 * d) : (X 0).coeff l = -((4 * p - X 0).coeff l) := by
    have h := ((hfour.mul hp').earlier (by omega : l < 0 + (2 * d + 1))).coeff
    have he : (4 : K⸨X⸩) * (p - HahnSeries.single 0 (p.coeff 0)) =
        4 * p - HahnSeries.single 0 (4 * p.coeff 0) := by
      have h : (4 : K⸨X⸩) = HahnSeries.single 0 (4 : K) := by rw [← HahnSeries.C_apply, map_ofNat]
      rw [mul_sub, h, HahnSeries.single_mul_single, zero_add]
    rw [he, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hl.ne', sub_zero] at h
    rw [HahnSeries.coeff_sub, h, zero_sub, neg_neg]
  have hIncEarly (l : ℤ) (hl : 0 < l) (hld : l < 2 * d) : (X 0).coeff l = 0 := by
    rw [hInc l hl hld.le, (hA.earlier hld).coeff, neg_zero]
  have hXi : ξ 0 = -A := by
    change (X 0).coeff (2 * d) = -A
    rw [hInc _ (by omega) le_rfl, hA.coeff]
  obtain ⟨hX', hChir⟩ := closed_attached_critical_chiral_jet (k := k) N s d hd hInner hTime a ha X Y x y
    hX hY hCenter hy hIncEarly (12 * (D p * q)) η _ hG hChiral
  have hM : a ^ 2 * (j : K) * ((N - d : ℤ) : K) * (∑ i, y i * ξ i) = βA⁻¹ := by
    have h := hChir
    change a * (j : K) * (∑ i, y i * ξ i) = -(-(βA⁻¹ / (a * ((N - d : ℤ) : K)))) at h
    rw [neg_neg] at h
    have h' := (eq_div_iff (mul_ne_zero ha (Int.cast_ne_zero.mpr (by omega : N - d ≠ 0)))).mp h
    linear_combination h'
  have hXEg (i : Fin 3) : LaurentTermAt (Xₑ i - HahnSeries.single 0 (xₑ i)) j (ξₑ i) := by
    have hF (b c : Fin 3) :
        LaurentTermAt (X b - X c - HahnSeries.single 0 (x b - x c)) j (ξ b - ξ c) := by
      have he : (HahnSeries.single 0 (x b - x c) : K⸨X⸩) =
          HahnSeries.single 0 (x b) - HahnSeries.single 0 (x c) :=
        map_sub (HahnSeries.single.addMonoidHom 0) _ _
      rw [he]
      convert (hX' b).sub (hX' c) using 1 <;> abel
    fin_cases i
    · exact hF 1 0
    · exact hF 2 1
    · exact hF 0 2
  have hDX (i : Fin 3) : LaurentTermAt (D (D (X i))) (-3 * s + j) (ell j * ξ i) := by
    have he := (hX' i).monomial_time_acceleration (k := k) N a
    change LaurentTermAt (D (D (X i - HahnSeries.single 0 (x i)))) (j - 2 * N) _ at he
    rw [map_sub D, monomial_time_derivative_single_zero (k := k) N a, sub_zero, hJIdx] at he
    exact he
  have hFX1 (i : Fin 3) : LaurentTermAt (triangleWeightedForce W X i) (-3 * s + j) (ell j * ξ i) := by
    have he := (hDX i).sub ((hE i).earlier hEIdx)
    rw [hFX, add_sub_cancel_right, sub_zero] at he
    exact he
  have hW (i : Fin 3) : LaurentTermAt (W i) (-3 * s) (w i) := by
    simpa only [mul_neg, neg_mul] using ((hR i).inv (hβ i)).cube
  have hLead (i : Fin 3) : triangleWeightedForce w x i = 0 := by
    have he := triangle_weighted_force_laurent_term 0 (-3 * s) X W x w hX hW i
    rw [zero_add] at he
    exact he.coeff.symm.trans ((hFX1 i).earlier (by omega : -3 * s < -3 * s + j)).coeff
  have hFG (i : Fin 3) : ∃ b : K, LaurentTermAt (Xₑ i * (r i)⁻¹ ^ 3 - Xₑ 0 * (r 0)⁻¹ ^ 3) (-3 * s + j) b := by
    fin_cases i
    · refine ⟨0, ?_⟩
      change LaurentTermAt (Xₑ 0 * (r 0)⁻¹ ^ 3 - Xₑ 0 * (r 0)⁻¹ ^ 3) _ 0
      rw [sub_self]
      exact ⟨by simp, by simp⟩
    · exact ⟨_, by
        change LaurentTermAt ((X 2 - X 1) * (r 1)⁻¹ ^ 3 - (X 1 - X 0) * (r 0)⁻¹ ^ 3) _ _
        convert hFX1 1 using 1
        change (X 2 - X 1) * (r 1)⁻¹ ^ 3 - (X 1 - X 0) * (r 0)⁻¹ ^ 3 =
          (X 0 - X 1) * (r 0)⁻¹ ^ 3 + (X 2 - X 1) * (r 1)⁻¹ ^ 3
        ring⟩
    · exact ⟨_, by
        change LaurentTermAt ((X 0 - X 2) * (r 2)⁻¹ ^ 3 - (X 1 - X 0) * (r 0)⁻¹ ^ 3) _ _
        convert (hFX1 0).neg using 1
        change (X 0 - X 2) * (r 2)⁻¹ ^ 3 - (X 1 - X 0) * (r 0)⁻¹ ^ 3 =
          -((X 1 - X 0) * (r 0)⁻¹ ^ 3 + (X 2 - X 0) * (r 2)⁻¹ ^ 3)
        ring⟩
  choose b hb using hFG
  have hPot : (∑ i, (β i)⁻¹) = 0 := by
    have hF := LaurentTermAt.finset_sum Finset.univ (fun i _ => (hR i).inv (hβ i))
    have h := (hF.add ((hRA.inv hβA).earlier (by omega : -s < -d))).coeff
    rw [← hPotential, (hU.earlier (by omega : -s < 0)).coeff, add_zero] at h
    exact h.symm
  obtain ⟨hg, hSumG, hScale, δ, hGap⟩ := closed_attached_critical_reference_lengths s j hj r Xₑ β xₑ ξₑ b
    hβ (fun i => left_ne_zero_of_mul (hSn i)) hR hXE hPot hXEg hb
  let g (i : Fin 3) := HahnSeries.C (β i / β 0) * r 0
  let w₁ (i : Fin 3) := -(3 / 2 : K) * (β i)⁻¹ ^ 5 * δ i
  have hFXc (i : Fin 3) : ell j * ξ i = triangleWeightedForce w ξ i + triangleWeightedForce w₁ x i := by
    have h := attached_critical_inner_force_coefficient s j X r g x ξ β δ hβ hX hX' hR hg hGap _ hScale hLead i
    exact (hFX1 i).coeff.symm.trans h.coeff
  have hFYc (i : Fin 3) : ell (2 * s) * y i = triangleWeightedForce w y i + c * v i := by
    have h := (hY i).monomial_time_acceleration (k := k) N a
    change LaurentTermAt (D (D (Y i))) (2 * s - 2 * N) (ell (2 * s) * y i) at h
    rw [hFY, show 2 * s - 2 * N = -s by omega] at h
    have he := triangle_weighted_force_laurent_term (2 * s) (-3 * s) Y W y w hY hW i
    rw [show 2 * s + -3 * s = -s by omega] at he
    exact h.coeff.symm.trans (he.add (hH i)).coeff
  have hPotc := attached_critical_inner_potential_coefficient s d j hd hj (by dsimp only [j]; omega)
    r g β δ hβ hR hg hGap hSumG rA U βA hβA hRA hU hPotential
  have hξ : ∑ i, ξ i = 0 := by
    have h := congrArg (fun P : K⸨X⸩ => P.coeff j) hCenter
    simpa only [ξ, Fin.sum_univ_three, HahnSeries.coeff_add, HahnSeries.coeff_zero] using h
  have hPair := closed_attached_critical_force_pairing w β δ x y ξ
    (ell (2 * s)) (ell j) A B βA hβ hβA hS hSqA hξ hXi hPotc hFYc hFXc
  exact closed_attached_critical_pairing_false N s d hInner hTime a (∑ i, y i * ξ i) βA⁻¹
    (inv_ne_zero hβA) hM hPair

end

end SaariVerification
