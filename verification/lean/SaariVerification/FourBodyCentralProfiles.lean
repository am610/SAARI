import SaariVerification.CentralKiteUnitProfile
import SaariVerification.CollinearCentralUniqueness
import SaariVerification.FourBodyCentralSymmetry

namespace SaariVerification

open Set
open scoped BigOperators

private abbrev Label := Fin 4
private abbrev Profile := Label → Label → ℝ

/-- The full labelled squared-distance array of a planar shape. -/
noncomputable def fourBodyDistanceSquareProfile (x y : Label → ℝ) : Profile :=
  fun i j => newtonDistance x y i j ^ 2

def relabelFourBodyProfile (e : Equiv.Perm Label) (d : Profile) : Profile := fun i j => d (e i) (e j)

noncomputable def fourBodySquareProfile : Profile := fun i j =>
  if i = j then 0 else if i.val / 2 = j.val / 2 then 1 else 1 / 2

private theorem distanceProfile_square (x y : Label → ℝ)
    (h : (fun i : Fin 6 => fourShapeDistance x y i ^ 2) = ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1]) :
    fourBodyDistanceSquareProfile x y = fourBodySquareProfile := by
  have edge (k : Fin 6) := congrFun h k
  have hEdge0 := edge 0
  have hEdge1 := edge 1
  have hEdge2 := edge 2
  have hEdge3 := edge 3
  have hEdge4 := edge 4
  have hEdge5 := edge 5
  change newtonDistance x y 2 3 ^ 2 = 1 at hEdge5
  norm_num [fourShapeDistance, fourPairs, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hEdge0 hEdge1 hEdge2 hEdge3 hEdge4 hEdge5
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourBodyDistanceSquareProfile, fourBodySquareProfile] <;>
    first | assumption | (rw [newtonDistance_comm]; assumption)

private theorem perm_apply_two {a b i j : Label} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ e : Equiv.Perm Label, e a = i ∧ e b = j := by
  let f := Equiv.swap a i
  let k := f.symm j
  have ha : f a = i := Equiv.swap_apply_left a i
  have hk : f k = j := f.apply_symm_apply j
  have hak : a ≠ k := fun h => hij (ha.symm.trans ((congrArg f h).trans hk))
  refine ⟨(Equiv.swap b k).trans f, ?_, ?_⟩
  · change f (Equiv.swap b k a) = i
    rw [Equiv.swap_apply_of_ne_of_ne hab hak, ha]
  · change f (Equiv.swap b k b) = j
    rw [Equiv.swap_apply_left, hk]

private theorem perm_apply_three {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Equiv.Perm Label, e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  obtain ⟨f, hi, hj⟩ := perm_apply_two (by decide : (0 : Label) ≠ 1) hij
  let l := f.symm k
  have hl : f l = k := f.apply_symm_apply k
  have h0 : (0 : Label) ≠ l := fun h => hik (hi.symm.trans ((congrArg f h).trans hl))
  have h1 : (1 : Label) ≠ l := fun h => hjk (hj.symm.trans ((congrArg f h).trans hl))
  refine ⟨(Equiv.swap 2 l).trans f, ?_, ?_, ?_⟩
  · change f (Equiv.swap 2 l 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) h0, hi]
  · change f (Equiv.swap 2 l 1) = j
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) h1, hj]
  · change f (Equiv.swap 2 l 2) = k
    rw [Equiv.swap_apply_left, hl]

theorem unitShape_relabel (x y : Label → ℝ) (e : Equiv.Perm Label)
    (h : (x, y) ∈ centeredUnitShapeSet Label) :
    (x ∘ e, y ∘ e) ∈ centeredUnitShapeSet Label := by
  obtain ⟨hx, hy, hI, hd⟩ := h
  exact ⟨(Equiv.sum_comp e x).trans hx, (Equiv.sum_comp e y).trans hy,
    (Equiv.sum_comp e (fun i => x i ^ 2 + y i ^ 2)).trans hI,
    fun i j hij => hd _ _ (e.injective.ne hij)⟩

private theorem concave_reflected_pair (x y A : Label → ℝ) {lam κ : ℝ} (hκ : κ < 0)
    (hShape : (x, y) ∈ centeredUnitShapeSet Label)
    (hA : ∑ i, A i = 0) (hX : ∑ i, A i * x i = 0) (hY : ∑ i, A i * y i = 0)
    (hD : ∀ i j, i ≠ j → (newtonDistance x y i j ^ 3)⁻¹ - lam / 4 = κ * A i * A j)
    (j : Label) (hj : A j < 0) (hOther : ∀ i, i ≠ j → 0 < A i) :
    ∃ e : Equiv.Perm Label,
      newtonDistance (x ∘ e) (y ∘ e) 0 2 = newtonDistance (x ∘ e) (y ∘ e) 0 3 ∧
      newtonDistance (x ∘ e) (y ∘ e) 1 2 = newtonDistance (x ∘ e) (y ∘ e) 1 3 := by
  obtain ⟨i, k, hik, _, _, _, hPair⟩ :=
    fourBody_concave_dziobek_has_equal_positive_pair x y A hκ hA hX hY hShape.2.2.2 hD hj hOther
  obtain ⟨e, hi, hk⟩ := perm_apply_two (by decide : (2 : Label) ≠ 3) hik
  have hEq (l : Label) (h2 : l ≠ 2) (h3 : l ≠ 3) :
      newtonDistance (x ∘ e) (y ∘ e) l 2 = newtonDistance (x ∘ e) (y ∘ e) l 3 := by
    have h := hPair (e l) (hi ▸ e.injective.ne h2.symm) (hk ▸ e.injective.ne h3.symm)
    change newtonDistance x y (e l) (e 2) = newtonDistance x y (e l) (e 3)
    rw [hi, hk, newtonDistance_comm _ _ (e l) i, newtonDistance_comm _ _ (e l) k]
    exact h
  exact ⟨e, hEq 0 (by decide) (by decide), hEq 1 (by decide) (by decide)⟩

/-- A noncollinear central unit-inertia shape is a square or has a
reflected pair, after relabeling. -/
theorem noncollinear_central_square_or_reflected_pair (x y : Label → ℝ) {lam : ℝ} (hLam : 0 < lam)
    (hShape : (x, y) ∈ centeredUnitShapeSet Label)
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i)
    (hTri : ∃ i j k : Label, (x i - x k) * (y j - y k) - (x j - x k) * (y i - y k) ≠ 0) :
    ∃ e : Equiv.Perm Label, relabelFourBodyProfile e (fourBodyDistanceSquareProfile x y) = fourBodySquareProfile ∨
      newtonDistance (x ∘ e) (y ∘ e) 0 2 = newtonDistance (x ∘ e) (y ∘ e) 0 3 ∧
      newtonDistance (x ∘ e) (y ∘ e) 1 2 = newtonDistance (x ∘ e) (y ∘ e) 1 3 := by
  obtain ⟨i, j, k, h⟩ := hTri
  have hij : i ≠ j := by
    intro he
    apply h
    rw [he, sub_self]
  have hik : i ≠ k := by
    intro he
    apply h
    simp [he]
  have hjk : j ≠ k := by
    intro he
    apply h
    simp [he]
  obtain ⟨f, hf0, hf1, hf2⟩ := perm_apply_three hij hik hjk
  let X := x ∘ f
  let Y := y ∘ f
  obtain ⟨hx, hy, _, hd⟩ := unitShape_relabel x y f hShape
  have hTriangle : (X 0 - X 2) * (Y 1 - Y 2) - (X 1 - X 2) * (Y 0 - Y 2) ≠ 0 := by
    simpa only [X, Y, Function.comp_apply, hf0, hf1, hf2] using h
  obtain ⟨A, κ, hA3, hA, hX, hY, hD⟩ := fourBody_dziobek X Y lam hx hy hTriangle
    (fun i => (NewtonianTrajectory.acceleration_relabel x y x f i).trans (hAx (f i)))
    (fun i => (NewtonianTrajectory.acceleration_relabel x y y f i).trans (hAy (f i)))
  have hκ := fourBody_dziobek_coefficient_neg X Y A hLam hA3 hA hX hY hd hD
  let e := Tuple.sort A
  let B := A ∘ e
  let a := X ∘ e
  let b := Y ∘ e
  have hShape' := unitShape_relabel X Y e (unitShape_relabel x y f hShape)
  obtain ⟨ha, hb, hI, hDistinct⟩ := (show (a, b) ∈ centeredUnitShapeSet Label from hShape')
  have hB : ∑ i, B i = 0 := (Equiv.sum_comp e A).trans hA
  have hBX : ∑ i, B i * a i = 0 := (Equiv.sum_comp e (fun i => A i * X i)).trans hX
  have hBY : ∑ i, B i * b i = 0 := (Equiv.sum_comp e (fun i => A i * Y i)).trans hY
  have hBD (i j : Label) (hij : i ≠ j) :
      (newtonDistance a b i j ^ 3)⁻¹ - lam / 4 = κ * B i * B j := hD _ _ (e.injective.ne hij)
  have hNZ (i : Label) : B i ≠ 0 :=
    fourBody_dziobek_coefficients_ne_zero X Y A ⟨3, by rw [hA3]; norm_num⟩ hA hX hY hd hD (e i)
  have hMono : Monotone B := Tuple.monotone_sort A
  have h01 : B 0 ≤ B 1 := hMono (by decide)
  have h12 : B 1 ≤ B 2 := hMono (by decide)
  have h23 : B 2 ≤ B 3 := hMono (by decide)
  have hSum := hB
  rw [Fin.sum_univ_four] at hSum
  have h0 : B 0 < 0 := by
    apply lt_of_not_ge
    intro hn
    have hPos := lt_of_le_of_ne hn (hNZ 0).symm
    linarith only [hPos, h01, h12, h23, hSum]
  have h3 : 0 < B 3 := by
    apply lt_of_not_ge
    intro hn
    linarith only [h0, h01, h12, h23, hSum, hn]
  have hKite (C : Label → ℝ) (hC : ∑ i, C i = 0)
      (hCX : ∑ i, C i * a i = 0) (hCY : ∑ i, C i * b i = 0)
      (hCD : ∀ i j, i ≠ j → (newtonDistance a b i j ^ 3)⁻¹ - lam / 4 = κ * C i * C j)
      (j : Label) (hj : C j < 0) (hOther : ∀ i, i ≠ j → 0 < C i) :
      ∃ e : Equiv.Perm Label, relabelFourBodyProfile e (fourBodyDistanceSquareProfile x y) = fourBodySquareProfile ∨
        newtonDistance (x ∘ e) (y ∘ e) 0 2 = newtonDistance (x ∘ e) (y ∘ e) 0 3 ∧
        newtonDistance (x ∘ e) (y ∘ e) 1 2 = newtonDistance (x ∘ e) (y ∘ e) 1 3 := by
    obtain ⟨g, hg0, hg1⟩ := concave_reflected_pair a b C hκ hShape' hC hCX hCY hCD j hj hOther
    exact ⟨(g.trans e).trans f, Or.inr ⟨hg0, hg1⟩⟩
  rcases lt_or_gt_of_ne (hNZ 1) with h1 | h1
  · rcases lt_or_gt_of_ne (hNZ 2) with h2 | h2
    · apply hKite (-B) (j := 3)
      · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hB, neg_zero]
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hBX, neg_zero]
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hBY, neg_zero]
      · intro i j hij
        rw [hBD i j hij]
        simp only [Pi.neg_apply, mul_neg, neg_mul, neg_neg]
      · exact neg_neg_of_pos h3
      · intro i hi
        fin_cases i
        · exact neg_pos.mpr h0
        · exact neg_pos.mpr h1
        · exact neg_pos.mpr h2
        · exact (hi rfl).elim
    · exact ⟨e.trans f, Or.inl (distanceProfile_square a b
        (fourBody_convex_unit_dziobek_square_profile a b B hκ ha hb hI hB hBX hBY hDistinct hBD
          h01 h1 h2 h23))⟩
  · apply hKite B hB hBX hBY hBD 0 h0
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h1
    · exact h1.trans_le h12
    · exact h3

/-- The squared distance profiles of central unit-inertia shapes form a
finite set, with labels retained. -/
theorem finite_fourBody_unit_central_profiles :
    ({d : Profile | ∃ x y : Label → ℝ, ∃ lam > 0, (x, y) ∈ centeredUnitShapeSet Label ∧
      (∀ i, newtonAcceleration x y x i = -lam * x i) ∧
      (∀ i, newtonAcceleration x y y i = -lam * y i) ∧ d = fourBodyDistanceSquareProfile x y} : Set Profile).Finite := by
  classical
  let O : Set (Label → ℝ) := {a | ∃ lam > 0, StrictMono a ∧ inertia a 0 = 1 ∧
    ∀ i, newtonAcceleration a 0 a i = -lam * a i}
  have hO : O.Finite := Set.Subsingleton.finite (by
    rintro a ⟨lam, hLam, ha, haI, hAa⟩ b ⟨μ, hμ, hb, hbI, hAb⟩
    exact collinear_unit_central_unique a b hLam hμ ha hb haI hbI hAa hAb)
  let K : Set (ℝ × ℝ) := {p | centralKiteEquation p.1 p.2 = 0 ∧ centralKiteEquation p.1 (-p.2) = 0}
  let V : Set Profile := {fourBodySquareProfile} ∪
    (fun a => fourBodyDistanceSquareProfile a 0) '' O ∪ (fun p : ℝ × ℝ => centeredKiteUnitProfile p.1 p.2) '' K
  have hV : V.Finite := (Set.finite_singleton _).union (hO.image _) |>.union
    (finite_centralKite_equation_pairs.image _)
  have hAll : (⋃ e : Equiv.Perm Label, relabelFourBodyProfile e '' V).Finite :=
    Set.finite_iUnion (fun e => hV.image (relabelFourBodyProfile e))
  refine hAll.subset ?_
  rintro _ ⟨x, y, lam, hla, hs, hAx, hAy, rfl⟩
  suffices ∃ e : Equiv.Perm Label, relabelFourBodyProfile e (fourBodyDistanceSquareProfile x y) ∈ V by
    obtain ⟨e, he⟩ := this
    apply Set.mem_iUnion.mpr
    refine ⟨e.symm, relabelFourBodyProfile e (fourBodyDistanceSquareProfile x y), he, ?_⟩
    funext i j
    simp only [relabelFourBodyProfile, Equiv.apply_symm_apply]
  by_cases hTri : ∃ i j k : Label, (x i - x k) * (y j - y k) - (x j - x k) * (y i - y k) ≠ 0
  · obtain ⟨e, he | ⟨he0, he1⟩⟩ := noncollinear_central_square_or_reflected_pair x y hla hs hAx hAy hTri
    · exact ⟨e, Or.inl (Or.inl he)⟩
    · obtain ⟨z, t, _, hz, ht, hg⟩ := central_unit_profile_of_reflected_pair (x ∘ e) (y ∘ e) lam
        (unitShape_relabel x y e hs)
        (fun i => (NewtonianTrajectory.acceleration_relabel x y x e i).trans (hAx (e i)))
        (fun i => (NewtonianTrajectory.acceleration_relabel x y y e i).trans (hAy (e i))) he0 he1
      exact ⟨e, Or.inr ⟨(z, t), ⟨hz, ht⟩, (funext fun i => funext fun j => hg i j).symm⟩⟩
  · have hCol (i j k : Label) :
        (x i - x k) * (y j - y k) - (y i - y k) * (x j - x k) = 0 := by
      rw [mul_comm (y i - y k)]
      exact not_not.mp (fun h => hTri ⟨i, j, k, h⟩)
    obtain ⟨e, a, ha, haI, hAa, hDist⟩ := collinear_unit_central_ordered_profile x y lam hs hCol hAx hAy
    refine ⟨e, Or.inl (Or.inr ⟨a, ⟨lam, hla, ha, haI, hAa⟩, ?_⟩)⟩
    funext i j
    exact congrArg (· ^ 2) ((hDist i j).symm)

end SaariVerification
