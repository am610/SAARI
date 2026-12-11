import SaariVerification.SaariFiniteClosedReduction
import SaariVerification.FiniteClosedBoundaryTriangles
import SaariVerification.FiniteTriangleCanonicalPhysicalSeed
import SaariVerification.FiniteTrueTripleNormalizedChart

namespace SaariVerification

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

/-- The remaining noncubic obstruction in the exterior conic slope
coordinates. Only the four required potential coefficients are used. -/
def NoncubicTriangleJetObstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (x y ζ : Fin 3 → K) (s h ℓ : K),
    IsNormalizedNoncubicTriangle x y ζ →
    let c := (x 2 - x 0) / (x 2 - x 1)
    let u := (2 * c * s - c * s ^ 2 - 1) / (1 - c * s ^ 2)
    let v := (1 + c * s ^ 2 - 2 * s) / (1 - c * s ^ 2)
    let b := (u ^ 2 - 1) / (x 2 - x 0)
    let a := x 2 + b⁻¹
    h ≠ 0 → 1 - c * s ^ 2 ≠ 0 → u ≠ 0 → v ≠ 0 → b ≠ 0 → a ≠ 0 →
    TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 →
    (∀ j : ℕ, 2 ≤ j → j ≤ 5 → TriangleJetCoefficients.potentialCoeff
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ s h ℓ) (j + 1)) j = 0) → False

/-- For the physical reduction the proportional case needs only the
canonical golden edge order. -/
def CanonicalNoncubicTriangleJetObstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (x y ζ : Fin 3 → K) (s h ℓ : K),
    IsCanonicalNoncubicTriangle x y ζ →
    let c := (x 2 - x 0) / (x 2 - x 1)
    let u := (2 * c * s - c * s ^ 2 - 1) / (1 - c * s ^ 2)
    let v := (1 + c * s ^ 2 - 2 * s) / (1 - c * s ^ 2)
    let b := (u ^ 2 - 1) / (x 2 - x 0)
    let a := x 2 + b⁻¹
    h ≠ 0 → 1 - c * s ^ 2 ≠ 0 → u ≠ 0 → v ≠ 0 → b ≠ 0 → a ≠ 0 →
    TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 →
    (∀ j : ℕ, 2 ≤ j → j ≤ 5 → TriangleJetCoefficients.potentialCoeff
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ s h ℓ) (j + 1)) j = 0) → False

theorem NoncubicTriangleJetObstruction.canonical (h : NoncubicTriangleJetObstruction) :
    CanonicalNoncubicTriangleJetObstruction := by
  intro K _ _ x y ζ s e ℓ hProfile
  exact h K x y ζ s e ℓ hProfile.isNormalized

noncomputable section

set_option maxRecDepth 4700 in
set_option maxHeartbeats 12000000 in
private theorem nontrue_triangle_false_of_jets
    (hObstruction : CanonicalNoncubicTriangleJetObstruction)
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (Jc : ℂ) (hJc : Jc ^ 2 = (-2 * Complex.I * (q.angular t₀ : ℂ)) ^ 2)
    {K : Type} [Field K] [CharZero K] [Algebra ℂ K] [DecidableEq K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (p : Equiv.Perm (Fin 4)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation ℂ K K)
    ∀ S : FiniteLaurentNewtonianSystem ℂ K D (q.moment t₀ : ℂ)
      Jc (q.potential t₀ : ℂ),
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨false, false, false, false, false, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨false, false, false, true, true, true⟩ → False := by
  intro t ρ D S hX hY
  let T := S.reindex p
  let r (i : Fin 6) := ρ (S.edge i)
  have hSq (i : Fin 6) : r i ^ 2 =
      ((ρ ∘ S.y) (fourPairs i).1 - (ρ ∘ S.y) (fourPairs i).2) *
      ((ρ ∘ S.x) (fourPairs i).1 - (ρ ∘ S.x) (fourPairs i).2) := by
    have he := (congrArg ρ (S.length_sq (fourPairs i).1 (fourPairs i).2)).symm
    simpa only [map_mul, map_sub, map_pow, mul_comm] using he
  obtain ⟨hZeros, hUnits, hInj⟩ := isolated_nontrue_triangle_reindexed_data p (ρ ∘ S.y) (ρ ∘ S.x) r hSq hY hX
  have hZero (i : Fin 3) : ρ (T.edge (![3, 5, 4] i)) = 0 := by
    change ρ ((S.reindex p).edge (![3, 5, 4] i)) = 0
    rw [S.edge_reindex]
    exact hZeros i
  have hExt (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    have h : ρ (T.edge (![0, 1, 2] i)) ≠ 0 := by
      change ρ ((S.reindex p).edge (![0, 1, 2] i)) ≠ 0
      rw [S.edge_reindex]
      exact hUnits i
    fin_cases i <;> exact h
  have hInner (i j : Fin 3) (hij : i ≠ j) : ρ (T.length i.succ j.succ) = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hZero 0
    · exact hZero 2
    · exact (congrArg ρ (T.length_symm _ _)).trans (hZero 0)
    · exact (hij rfl).elim
    · exact hZero 1
    · exact (congrArg ρ (T.length_symm _ _)).trans (hZero 2)
    · exact (congrArg ρ (T.length_symm _ _)).trans (hZero 1)
    · exact (hij rfl).elim
  have hLarge (i j : Fin 3) (hij : i ≠ j) : IsUnit (T.x i.succ - T.x j.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub, isUnit_iff_ne_zero, sub_ne_zero]
    exact hInj.ne hij
  obtain ⟨x, y, ζ, s, h, ℓ, hProfile, hh, hDen, hu, hv, hb, ha, hDet, hJets⟩ :=
    q.exists_canonical_noncubic_physical_seed ho hc hCenter ht₀ hI hn Jc hJc N a ha T hLarge hInner hExt
  exact hObstruction K x y ζ s h ℓ hProfile hh hDen hu hv hb ha hDet (fun j hj _ => hJets j (by omega))

set_option maxRecDepth 4600 in
set_option maxHeartbeats 11500000 in
private theorem true_triple_false_of_jets (hObstruction : NormalizedTrueTripleJetObstruction)
    {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) (hI : I ≠ 0) (p : Equiv.Perm (Fin 4)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨true, true, false, true, false, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨true, true, false, true, false, false⟩ → False := by
  intro t ρ D S hX hY
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans ((Equiv.swap 0 1).trans (Equiv.swap 1 2))
  let T := S.reindex (σ.trans p)
  let mask (v : Fin 4 → K⟦X⟧) := EdgeMask.ofCoordinates (ρ (v 0)) (ρ (v 1)) (ρ (v 2)) (ρ (v 3))
  let g : EdgeMask := ⟨false, false, false, true, true, true⟩
  have hrelabel (v : Fin 4 → K⟦X⟧)
      (hv : mask (v ∘ p) = ⟨true, true, false, true, false, false⟩) :
      mask ((v ∘ p) ∘ σ) = g := by
    have he : mask ((v ∘ p) ∘ σ) = (mask (v ∘ p)).relabel σ :=
      (EdgeMask.relabel_ofCoordinates (ρ ∘ v ∘ p) σ).symm
    rw [he, hv]
    rfl
  have hTx : mask T.x = g := hrelabel S.x hX
  have hTy : mask T.y = g := hrelabel S.y hY
  have hCoincide (v : Fin 4 → K⟦X⟧) (h : mask v = g) (i : Fin 3) : ρ (v i.succ) = ρ (v 1) := by
    fin_cases i
    · rfl
    · exact (of_decide_eq_true (congrArg EdgeMask.e23 h)).symm
    · exact (of_decide_eq_true (congrArg EdgeMask.e24 h)).symm
  have hDistinct (v : Fin 4 → K⟦X⟧) (h : mask v = g) (i : Fin 3) : ρ (v 0) ≠ ρ (v i.succ) := by
    fin_cases i
    · exact of_decide_eq_false (congrArg EdgeMask.e12 h)
    · exact of_decide_eq_false (congrArg EdgeMask.e13 h)
    · exact of_decide_eq_false (congrArg EdgeMask.e14 h)
  have hE (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    have h := congrArg ρ (T.length_sq 0 i.succ)
    rw [map_mul, map_sub, map_sub, map_pow] at h
    change (ρ (T.x 0) - ρ (T.x i.succ)) * (ρ (T.y 0) - ρ (T.y i.succ)) = ρ (T.length 0 i.succ) ^ 2 at h
    intro he
    change ρ (T.length 0 i.succ) = 0 at he
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact mul_ne_zero (sub_ne_zero.mpr (hDistinct T.x hTx i)) (sub_ne_zero.mpr (hDistinct T.y hTy i)) h
  exact FiniteLaurentNewtonianSystem.true_triple_false_of_normalized_obstruction hObstruction N hN a ha I J U hI T
    (hCoincide T.x hTx) (hCoincide T.y hTy) hE

set_option maxRecDepth 5100 in
set_option maxHeartbeats 14700000 in
/-- Only the two normalized triangle jet obstructions remain in the
finite closed chart alternative. -/
theorem finiteClosedChartObstruction_of_canonical_triangle_jets
    (hNontrue : CanonicalNoncubicTriangleJetObstruction) (hTriple : NormalizedTrueTripleJetObstruction) :
    FiniteClosedChartObstruction := by
  intro times q ho hc hCenter t₀ ht₀ hI hn hDim K hK hChar hAlg hDec N c t D S hN hThree
  let A := K⟦X⟧
  let ρ := constantCoeff K
  let I := (q.moment t₀ : ℂ)
  let J := -2 * Complex.I * (q.angular t₀ : ℂ)
  let U := (q.potential t₀ : ℂ)
  have hI₀ : I ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (q.moment_positive ht₀))
  obtain ⟨p, hCases⟩ := FiniteLaurentNewtonianSystem.finite_closed_remaining_triangle_patterns N hN c I J U hI₀ S hThree
  obtain ⟨T, hPos, _⟩ := FiniteLaurentNewtonianSystem.exists_monomial_time N hN c I J U S
  let a := ρ (c : A)
  have ha : a ≠ 0 := (c.map ρ.toMonoidHom).ne_zero
  let mask (v : Fin 4 → A) := EdgeMask.ofCoordinates (ρ (v (p 0))) (ρ (v (p 1))) (ρ (v (p 2))) (ρ (v (p 3)))
  have hMX : mask T.x = mask S.x := by
    simp only [mask, show ∀ i, ρ (T.x i) = ρ (S.x i) from fun i => (hPos i).1]
  have hMY : mask T.y = mask S.y := by
    simp only [mask, show ∀ i, ρ (T.y i) = ρ (S.y i) from fun i => (hPos i).2]
  rcases hCases with h | h | h
  · have hx : mask T.y = ⟨false, false, false, false, false, false⟩ := hMY.trans (congrArg Prod.snd h)
    have hy : mask T.x = ⟨false, false, false, true, true, true⟩ := hMX.trans (congrArg Prod.fst h)
    exact nontrue_triangle_false_of_jets hNontrue q ho hc hCenter ht₀ hI hn (-J)
      (by simp only [J, neg_sq]) N a ha p T.exchange_columns hx hy
  · have hx : mask T.x = ⟨false, false, false, false, false, false⟩ := hMX.trans (congrArg Prod.snd h)
    have hy : mask T.y = ⟨false, false, false, true, true, true⟩ := hMY.trans (congrArg Prod.fst h)
    exact nontrue_triangle_false_of_jets hNontrue q ho hc hCenter ht₀ hI hn J rfl N a ha p T hx hy
  · have hx : mask T.x = ⟨true, true, false, true, false, false⟩ := hMX.trans (congrArg Prod.fst h)
    have hy : mask T.y = ⟨true, true, false, true, false, false⟩ := hMY.trans (congrArg Prod.snd h)
    exact true_triple_false_of_jets hTriple N hN a ha I J U hI₀ p T hx hy

theorem finiteClosedChartObstruction_of_triangle_jets
    (hNontrue : NoncubicTriangleJetObstruction) (hTriple : NormalizedTrueTripleJetObstruction) :
    FiniteClosedChartObstruction :=
  finiteClosedChartObstruction_of_canonical_triangle_jets hNontrue.canonical hTriple

/-- The two normalized coefficient eliminations imply planar Saari
for four equal masses. -/
theorem planarFourBodySaari_of_triangle_jets
    (hNontrue : NoncubicTriangleJetObstruction) (hTriple : NormalizedTrueTripleJetObstruction) :
    PlanarFourBodySaari :=
  planarFourBodySaari_of_finite_closed_chart (finiteClosedChartObstruction_of_triangle_jets hNontrue hTriple)

end

end SaariVerification
