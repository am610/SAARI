import SaariVerification.FiniteTriangleCoefficientExclusion
import SaariVerification.PowerSeriesLinearCoefficients

/-!
The critical triangle's divided Newtonian force has an affine coefficient
at each positive degree. This turns the coefficientwise equations into
the linear recurrence used to exclude potential cancellation.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

/-- The two circular forces in the three internal bodies, with the
    common uniformizer powers removed. -/
noncomputable def trianglePowerSeriesForce {F : Type*} [Field F] (r : Fin 3 → F⟦X⟧)
    (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) : (Fin 3 ⊕ Fin 3) → F⟦X⟧ :=
  Sum.elim (triangleWeightedForce (fun i => ((r i)⁻¹) ^ 3) (q ∘ Sum.inl))
    (triangleWeightedForce (fun i => ((r i)⁻¹) ^ 3) (q ∘ Sum.inr))

private theorem triangle_edge_product_linear_coefficients {A F : Type*}
    [CommRing A] [Field F] [Algebra A F] {S : Submodule A F} (hOne : (1 : F) ∈ S)
    (x y : Fin 3 → F⟦X⟧) {n : ℕ} (hx : ∀ i, LinearPowerSeriesCoefficient S n (x i))
    (hy : ∀ i, LinearPowerSeriesCoefficient S n (y i)) (i : Fin 3) :
    LinearPowerSeriesCoefficient S n (triangleEdgeProduct x y i) := by
  fin_cases i
  · change LinearPowerSeriesCoefficient S n ((x 1 - x 0) * (y 1 - y 0))
    exact ((hx 1).sub (hx 0)).mul hOne ((hy 1).sub (hy 0))
  · change LinearPowerSeriesCoefficient S n ((x 2 - x 1) * (y 2 - y 1))
    exact ((hx 2).sub (hx 1)).mul hOne ((hy 2).sub (hy 1))
  · change LinearPowerSeriesCoefficient S n ((x 0 - x 2) * (y 0 - y 2))
    exact ((hx 0).sub (hx 2)).mul hOne ((hy 0).sub (hy 2))

private theorem triangle_weighted_force_linear_coefficients {A F : Type*}
    [CommRing A] [Field F] [Algebra A F] {S : Submodule A F} (hOne : (1 : F) ∈ S)
    (w x : Fin 3 → F⟦X⟧) {n : ℕ} (hw : ∀ i, LinearPowerSeriesCoefficient S n (w i))
    (hx : ∀ i, LinearPowerSeriesCoefficient S n (x i)) (i : Fin 3) :
    LinearPowerSeriesCoefficient S n (triangleWeightedForce w x i) := by
  have hTerm (a b e : Fin 3) : LinearPowerSeriesCoefficient S n ((x a - x b) * w e) :=
    ((hx a).sub (hx b)).mul hOne (hw e)
  fin_cases i
  · exact (hTerm 1 0 0).add (hTerm 2 0 2)
  · exact (hTerm 0 1 0).add (hTerm 2 1 1)
  · exact (hTerm 1 2 1).add (hTerm 0 2 2)

set_option maxHeartbeats 2800000 in
/-- The next coefficient of the divided internal Newtonian force is an
    affine combination of the next coefficients of the two position columns. -/
theorem critical_triangle_divided_force_coefficient_affine {A F : Type*}
    [CommRing A] [Field F] [Algebra A F] (hTwo : IsUnit (2 : A))
    (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, r i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (n : ℕ) (hLower : ∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (q i) n) :
    ∃ (M : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → A) (g : (Fin 3 ⊕ Fin 3) → A), ∀ i,
      coeff F (n + 1) (trianglePowerSeriesForce r q i) =
        (∑ j, algebraMap A F (M i j) * coeff F (n + 1) (q j)) + algebraMap A F (g i) := by
  let I := Fin 3 ⊕ Fin 3
  let vars : Option I → F := fun j => j.elim 1 (fun i => coeff F (n + 1) (q i))
  let S := Submodule.span A (Set.range vars)
  have hOne : (1 : F) ∈ S := Submodule.subset_span (Set.mem_range_self none)
  have hPos (i : I) : LinearPowerSeriesCoefficient S n (q i) :=
    ⟨hLower i, Submodule.subset_span (Set.mem_range_self (some i))⟩
  have hLength (i : Fin 3) : LinearPowerSeriesCoefficient S n (r i) := by
    apply LinearPowerSeriesCoefficient.of_signed_square hOne hTwo (u i) (hUnits i)
    rw [hSquare]
    exact triangle_edge_product_linear_coefficients hOne (q ∘ Sum.inl) (q ∘ Sum.inr)
      (fun j => hPos (.inl j)) (fun j => hPos (.inr j)) i
  have hWeight (i : Fin 3) : LinearPowerSeriesCoefficient S n (((r i)⁻¹) ^ 3) :=
    ((hLength i).inv hOne (u i) (hUnits i)).cube hOne
  have hForce (i : I) : LinearPowerSeriesCoefficient S n (trianglePowerSeriesForce r q i) := by
    cases i with
    | inl i => exact triangle_weighted_force_linear_coefficients hOne _ _ hWeight (fun j => hPos (.inl j)) i
    | inr i => exact triangle_weighted_force_linear_coefficients hOne _ _ hWeight (fun j => hPos (.inr j)) i
  have hSpan (i : I) : ∃ b : Option I → A,
      (∑ j, b j • vars j) = coeff F (n + 1) (trianglePowerSeriesForce r q i) :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (hForce i).2
  choose b hb using hSpan
  refine ⟨fun i j => b i (some j), fun i => b i none, fun i => ?_⟩
  have h := hb i
  rw [Fintype.sum_option] at h
  simp only [vars, Option.elim_none, Option.elim_some, Algebra.smul_def, mul_one] at h
  rw [← h, add_comm]

/-- Regular positions and signed units give regular internal force coefficients. -/
theorem triangle_power_series_force_coefficients_regular {A F : Type*}
    [CommRing A] [Field F] [Algebra A F] (hTwo : IsUnit (2 : A))
    (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, r i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (n : ℕ) (hPos : ∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (q i) n) :
    ∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (trianglePowerSeriesForce r q i) n := by
  let f := algebraMap A F
  let w (i : Fin 3) := ((r i)⁻¹) ^ 3
  have hInv (i : Fin 3) : RegularPowerSeriesCoefficients f (r i)⁻¹ n := by
    apply powerSeries_reciprocal_coefficients_regular f (r i) (u i) (hUnits i)
    apply powerSeries_signed_square_root_coefficients_regular f hTwo (r i) (u i) (hUnits i)
    rw [hSquare]
    exact triangle_edge_product_coefficients_regular f (q ∘ Sum.inl) (q ∘ Sum.inr) n
      (fun j => hPos (.inl j)) (fun j => hPos (.inr j)) i
  have hw (i : Fin 3) : RegularPowerSeriesCoefficients f (w i) n := by
    change RegularPowerSeriesCoefficients f ((r i)⁻¹ ^ 3) n
    rw [pow_succ, pow_two]
    exact ((hInv i).mul (hInv i)).mul (hInv i)
  have hForce (x : Fin 3 → F⟦X⟧) (hx : ∀ i, RegularPowerSeriesCoefficients f (x i) n)
      (i : Fin 3) : RegularPowerSeriesCoefficients f (triangleWeightedForce w x i) n := by
    have hTerm (a b e : Fin 3) : RegularPowerSeriesCoefficients f ((x a - x b) * w e) n :=
      ((hx a).sub (hx b)).mul (hw e)
    have hAdd {a b : F⟦X⟧} (ha : RegularPowerSeriesCoefficients f a n)
        (hb : RegularPowerSeriesCoefficients f b n) : RegularPowerSeriesCoefficients f (a + b) n := by
      intro j hj
      rw [map_add]
      exact f.range.add_mem (ha j hj) (hb j hj)
    fin_cases i
    · exact hAdd (hTerm 1 0 0) (hTerm 2 0 2)
    · exact hAdd (hTerm 0 1 0) (hTerm 2 1 1)
    · exact hAdd (hTerm 1 2 1) (hTerm 0 2 2)
  intro i
  cases i with
  | inl j => exact hForce _ (fun t => hPos (.inl t)) j
  | inr j => exact hForce _ (fun t => hPos (.inr t)) j

/-- A positive delay makes the next internal force coefficient depend only
on positions already known to be regular. Zero delay gives an affine term
in the new position coefficients. -/
theorem delayed_triangle_force_coefficient_affine {A F : Type*}
    [CommRing A] [Field F] [Algebra A F] (hTwo : IsUnit (2 : A))
    (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, r i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (L n : ℕ) (hLower : ∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (q i) n) :
    ∃ (M : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → A) (g : (Fin 3 ⊕ Fin 3) → A), ∀ i,
      coeff F (n + 1) (X ^ L * trianglePowerSeriesForce r q i) =
        (∑ j, algebraMap A F (M i j) * coeff F (n + 1) (q j)) + algebraMap A F (g i) := by
  by_cases hL : L = 0
  · simpa only [hL, pow_zero, one_mul] using
      critical_triangle_divided_force_coefficient_affine hTwo q r u hUnits hSquare n hLower
  let f := algebraMap A F
  have hSource (i : Fin 3 ⊕ Fin 3) :
      coeff F (n + 1) (X ^ L * trianglePowerSeriesForce r q i) ∈ f.range := by
    rw [coeff_X_pow_mul']
    split_ifs with hOrder
    · exact triangle_power_series_force_coefficients_regular hTwo q r u hUnits hSquare n hLower
        i (n + 1 - L) (by omega)
    · exact f.range.zero_mem
  choose g hg using hSource
  refine ⟨fun _ _ => 0, g, fun i => ?_⟩
  simpa only [map_zero, zero_mul, Finset.sum_const_zero, zero_add] using (hg i).symm

set_option maxHeartbeats 2900000 in
/-- The critical triangle's divided equations through degree `N` imply
    the linear recurrence and contradict an exterior pole in the potential. -/
theorem critical_triangle_no_cancellation_of_divided_coefficients {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (s : A) (hCube : algebraMap A F z ^ (2 * (m + 1)) * (algebraMap A F s ^ 3)⁻¹ ∈
      (algebraMap A F).range)
    (N : ℕ) (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, r i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (b : ℕ → (Fin 3 ⊕ Fin 3) → A)
    (hDivided : ∀ n, 0 < n → n ≤ N → ∀ i,
      D (D (coeff F n (q i))) = coeff F n (trianglePowerSeriesForce r q i) +
        algebraMap A F (b n i) * (algebraMap A F s ^ 3)⁻¹)
    (U : A) (Uext : F) (hPole : Uext ∉ (algebraMap A F).range)
    (hBalance : (∑ i, coeff F N ((r i)⁻¹)) + Uext = algebraMap A F U) : False := by
  apply critical_triangle_no_cancellation_of_linear_coefficients D hz m hRegular hc hTransverse s hCube
    N q r u hLeading hUnits hSquare b _ U Uext hPole hBalance
  intro n hPos hn hLower
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
  obtain ⟨M, g, hForce⟩ := critical_triangle_divided_force_coefficient_affine hTwo q r u hUnits hSquare j
    (fun i d hd => hLower d (Nat.lt_succ_of_le hd) i)
  refine ⟨M, g, fun i => ?_⟩
  rw [hDivided _ hPos hn, hForce i, add_assoc]

end SaariVerification
