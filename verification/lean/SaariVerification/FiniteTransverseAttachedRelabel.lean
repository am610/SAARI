import SaariVerification.FiniteLaurentNewtonianRelabel
import SaariVerification.FiniteTransverseAttachedExclusion

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 13000000 in
/-- The finite transverse attached triangle is impossible in an exact
inertial system with varying signed-length residues, for any body order. -/
theorem attached_triangle_false {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) (hI : I ≠ 0) (p : Equiv.Perm (Fin 4)) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := PowerSeries.constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨true, false, false, false, false, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨false, false, false, true, true, true⟩ →
      (∃ e, ρ (S.edge e) ∉ (algebraMap k K).range) →
      False := by
  intro L t D ρ S hX hY hVar
  let A := K⟦X⟧
  let T := S.reindex p
  let f := HahnSeries.ofPowerSeries ℤ K
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  let r₀ (e : Fin 6) := ρ (S.edge e)
  have hSq (e : Fin 6) : r₀ e ^ 2 =
      ((ρ ∘ S.x) (fourPairs e).1 - (ρ ∘ S.x) (fourPairs e).2) *
      ((ρ ∘ S.y) (fourPairs e).1 - (ρ ∘ S.y) (fourPairs e).2) := by
    simpa only [map_mul, map_sub, map_pow] using
      (congrArg ρ (S.length_sq (fourPairs e).1 (fourPairs e).2)).symm
  obtain ⟨hX₀, hY₂, hY₃, hA, hB, hC, hD, hInner, hOuter⟩ :=
    attached_triangle_reindexed_data p (ρ ∘ S.x) (ρ ∘ S.y) r₀ hSq hX hY
  let r (i : Fin 4) := T.edge (![3, 4, 5, 0] i)
  let q (i : Fin 2) := T.edge (![1, 2] i)
  have hNZ (i : Fin 4) : r i ≠ 0 := by
    fin_cases i
    · exact T.length_ne_zero 1 2 (by decide)
    · exact T.length_ne_zero 1 3 (by decide)
    · exact T.length_ne_zero 2 3 (by decide)
    · exact T.length_ne_zero 0 1 (by decide)
  have hR₀ (i : Fin 4) : ρ (r i) = 0 := by
    change ρ ((S.reindex p).edge (![3, 4, 5, 0] i)) = 0
    rw [edge_reindex]
    exact hInner i
  have hQ (i : Fin 2) : IsUnit (q i) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change ρ ((S.reindex p).edge (![1, 2] i)) ≠ 0
    rw [edge_reindex]
    exact hOuter i
  let e (i : Fin 2) := (hQ i).unit
  have he (i : Fin 2) : (e i : A) = q i := (hQ i).unit_spec
  let x := attachedTriangleDifferences T.x
  let y := attachedTriangleDifferences T.y
  have hUnit (d : A) (h : ρ d ≠ 0) : IsUnit d :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have hx₀ : IsUnit (x 0) := hUnit _ (by change ρ (T.x 2 - T.x 1) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hA.symm)
  have hx₁ : IsUnit (x 1) := hUnit _ (by change ρ (T.x 3 - T.x 1) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hB.symm)
  have hx₂ : IsUnit (x 1 - x 0) := hUnit _ (by
    change ρ ((T.x 3 - T.x 1) - (T.x 2 - T.x 1)) ≠ 0
    rw [sub_sub_sub_cancel_right, map_sub]
    exact sub_ne_zero.mpr hC.symm)
  have hy₂ : IsUnit (y 2) := hUnit _ (by change ρ (T.y 0 - T.y 1) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hD)
  have hOuterVar : ρ (q 0) ∉ (algebraMap k K).range ∨ ρ (q 1) ∉ (algebraMap k K).range := by
    obtain ⟨v, hv⟩ := hVar
    have hHere (d : Fin 6) (hd : fourEdgeOrder p d = v) : ρ (T.edge d) ∉ (algebraMap k K).range := by
      change ρ ((S.reindex p).edge d) ∉ (algebraMap k K).range
      rwa [edge_reindex, hd]
    have hSelect (d : Fin 6) (hd : ρ (T.edge d) ∉ (algebraMap k K).range) :
        ρ (q 0) ∉ (algebraMap k K).range ∨ ρ (q 1) ∉ (algebraMap k K).range := by
      have hZ : (0 : K) ∈ (algebraMap k K).range := (algebraMap k K).range.zero_mem
      fin_cases d
      · exact (hd ((hR₀ 3).symm ▸ hZ)).elim
      · exact Or.inl hd
      · exact Or.inr hd
      · exact (hd ((hR₀ 0).symm ▸ hZ)).elim
      · exact (hd ((hR₀ 1).symm ▸ hZ)).elim
      · exact (hd ((hR₀ 2).symm ▸ hZ)).elim
    exact hSelect _ (hHere _ ((fourEdgeOrder p).apply_symm_apply v))
  have hCenter : (∑ i, ρ (T.x i)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ T.centered_x
  have hMoment : (∑ i, ρ (T.x i) * ρ (T.y i)) = algebraMap k K I := by
    have hI' : (∑ i, T.x i * T.y i) = algebraMap k A I := by
      apply hf
      simpa only [map_sum f, map_mul f] using T.moment
    have h : ρ (algebraMap k A I) = algebraMap k K I := by rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    simpa only [map_sum, map_mul, h] using congrArg ρ hI'
  have hRatio : ρ (x 0) / ρ (x 1) ∉ (algebraMap k K).range := by
    obtain ⟨hProd, hG₀, hG₁⟩ :=
      attached_triangle_inertia_and_exterior_squares (ρ ∘ T.x) (ρ ∘ T.y) hCenter hX₀ hY₂ hY₃
    have hProd' : ρ (y 2) * (ρ (x 0) + ρ (x 1)) = algebraMap k K (-4 * I) := by
      have he : ((ρ ∘ T.y) 0 - (ρ ∘ T.y) 1) *
          (((ρ ∘ T.x) 2 - (ρ ∘ T.x) 1) + ((ρ ∘ T.x) 3 - (ρ ∘ T.x) 1)) =
          -4 * ∑ i, ρ (T.x i) * ρ (T.y i) := hProd
      rw [hMoment] at he
      simpa only [x, y, map_sub, map_mul, map_neg, map_ofNat] using he
    have hSq₀ : ρ (q 0) ^ 2 = -ρ (x 0) * ρ (y 2) := by
      have h := (congrArg ρ (T.length_sq 0 2)).symm
      calc
        _ = ((ρ ∘ T.x) 0 - (ρ ∘ T.x) 2) * ((ρ ∘ T.y) 0 - (ρ ∘ T.y) 2) := by
          simpa only [map_mul, map_sub, map_pow] using h
        _ = _ := by simpa only [x, y, map_sub] using hG₀
    have hSq₁ : ρ (q 1) ^ 2 = -ρ (x 1) * ρ (y 2) := by
      have h := (congrArg ρ (T.length_sq 0 3)).symm
      calc
        _ = ((ρ ∘ T.x) 0 - (ρ ∘ T.x) 3) * ((ρ ∘ T.y) 0 - (ρ ∘ T.y) 3) := by
          simpa only [map_mul, map_sub, map_pow] using h
        _ = _ := by simpa only [x, y, map_sub] using hG₁
    exact attached_triangle_ratio_not_ground_of_exterior_variation (ρ (x 0)) (ρ (x 1)) (ρ (y 2))
      (ρ (q 0)) (ρ (q 1)) (hx₁.map ρ).ne_zero I hI (by norm_num) hProd' hSq₀ hSq₁ hOuterVar
  have hPot : (∑ i, (f (r i))⁻¹) ∈ f.range := by
    have hAll := T.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hAll
    change (f (r 3))⁻¹ + ((f (q 0))⁻¹ + ((f (q 1))⁻¹ + ((f (r 0))⁻¹ +
      ((f (r 1))⁻¹ + (f (r 2))⁻¹)))) = algebraMap k L U at hAll
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    rw [map_sub f, map_sum f]
    simp only [map_units_inv, he, Fin.sum_univ_two, Fin.sum_univ_four]
    change algebraMap k L U - ((f (q 0))⁻¹ + (f (q 1))⁻¹) =
      (f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹ + (f (r 3))⁻¹
    linear_combination -hAll
  have hQ₂ : (x 1 - x 0) * (y 1 - y 0) = r 2 ^ 2 := by
    change ((T.x 3 - T.x 1) - (T.x 2 - T.x 1)) * ((T.y 3 - T.y 1) - (T.y 2 - T.y 1)) = _
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact (T.length_sq 3 2).trans (congrArg (fun v : A => v ^ 2) (T.length_symm 3 2))
  let W (i j : Fin 4) := (f (T.length i j))⁻¹
  have hW (i j : Fin 4) : W i j = W j i := congrArg (fun d : A => (f d)⁻¹) (T.length_symm i j)
  let exterior (d : Fin 4 → A) := attachedTriangleExteriorForce d (fun j => (↑(e j)⁻¹ : A) ^ 3)
  have hForce (d : Fin 4 → A)
      (h : ∀ i, D (D (f (d i))) = ∑ j, (f (d j) - f (d i)) * W i j ^ 3) :=
    attached_triangle_exact_relative_accelerations g D d r e W hW rfl rfl rfl rfl
      (by rw [he]; rfl) (by rw [he]; rfl) h
  exact finite_transverse_attached_false_of_relative_equations (k := k) N a ha r x y
    (exterior T.x) (exterior T.y) hx₀ hx₁ hx₂ hy₂ hNZ hR₀ hRatio
    ((T.length_sq 2 1).trans (congrArg (fun v : A => v ^ 2) (T.length_symm 2 1)))
    ((T.length_sq 3 1).trans (congrArg (fun v : A => v ^ 2) (T.length_symm 3 1)))
    hQ₂ ((mul_comm _ _).trans (T.length_sq 0 1)) hPot
    (hForce T.x T.acceleration_x) (hForce T.y T.acceleration_y)

end

end SaariVerification.FiniteLaurentNewtonianSystem
