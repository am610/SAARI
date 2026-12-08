import SaariVerification.FiniteTriangleForce
import SaariVerification.PowerSeriesLocalCoefficients
import SaariVerification.TransverseLinearDynamics

/-!
Once the divided critical triangle coefficients satisfy the linear
recurrence in the local function field, their potential coefficient
cannot cancel a pole of the exterior potential.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

theorem triangle_edge_product_coefficients_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (x y : Fin 3 → F⟦X⟧) (N : ℕ)
    (hx : ∀ i, RegularPowerSeriesCoefficients f (x i) N)
    (hy : ∀ i, RegularPowerSeriesCoefficients f (y i) N) (i : Fin 3) :
    RegularPowerSeriesCoefficients f (triangleEdgeProduct x y i) N := by
  fin_cases i
  · change RegularPowerSeriesCoefficients f ((x 1 - x 0) * (y 1 - y 0)) N
    exact ((hx 1).sub (hx 0)).mul ((hy 1).sub (hy 0))
  · change RegularPowerSeriesCoefficients f ((x 2 - x 1) * (y 2 - y 1)) N
    exact ((hx 2).sub (hx 1)).mul ((hy 2).sub (hy 1))
  · change RegularPowerSeriesCoefficients f ((x 0 - x 2) * (y 0 - y 2)) N
    exact ((hx 0).sub (hx 2)).mul ((hy 0).sub (hy 2))

/-- Regular positions and unit leading signed lengths make the internal
reciprocal coefficient regular, so it cannot cancel an exterior pole. -/
theorem critical_triangle_no_cancellation_of_regular_positions {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Field F] [Algebra k A] [Algebra A F]
    (N : ℕ) (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hPos : ∀ i, RegularPowerSeriesCoefficients (algebraMap A F) (q i) N)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, r i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (U : A) (Uext : F) (hPole : Uext ∉ (algebraMap A F).range)
    (hBalance : (∑ i, coeff F N ((r i)⁻¹)) + Uext = algebraMap A F U) : False := by
  let f := algebraMap A F
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hR (i : Fin 3) : RegularPowerSeriesCoefficients f (r i) N := by
    apply powerSeries_signed_square_root_coefficients_regular f hTwo (r i) (u i) (hUnits i)
    rw [hSquare]
    exact triangle_edge_product_coefficients_regular f (q ∘ Sum.inl) (q ∘ Sum.inr) N
      (fun j => hPos (.inl j)) (fun j => hPos (.inr j)) i
  have hInt : (∑ i, coeff F N ((r i)⁻¹)) ∈ f.range := by
    apply f.range.sum_mem
    intro i _
    exact powerSeries_reciprocal_coefficients_regular f (r i) (u i) (hUnits i) N (hR i) N le_rfl
  have hConstant : f U ∈ f.range := ⟨U, rfl⟩
  have he := f.range.sub_mem hConstant hInt
  change algebraMap A F U - (∑ i, coeff F N ((r i)⁻¹)) ∈ f.range at he
  rw [← hBalance, add_sub_cancel_left] at he
  exact hPole he

set_option maxHeartbeats 2500000 in
/-- For the isolated critical triangle, a regular leading solution and a
    linear recurrence with at most the cleared exterior inverse-cube force
    make every internal reciprocal coefficient through degree `N` regular.
    The potential balance at that degree then contradicts its exterior pole. -/
theorem critical_triangle_no_cancellation_of_linear_coefficients {k A F : Type*}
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
    (hRecurrence : ∀ n, 0 < n → n ≤ N →
      (∀ j, j < n → ∀ i, coeff F j (q i) ∈ (algebraMap A F).range) →
      ∃ (M : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → A) (g : (Fin 3 ⊕ Fin 3) → A), ∀ i,
        D (D (coeff F n (q i))) = (∑ j, algebraMap A F (M i j) * coeff F n (q j)) +
          (algebraMap A F (g i) + algebraMap A F (b n i) * (algebraMap A F s ^ 3)⁻¹))
    (U : A) (Uext : F) (hPole : Uext ∉ (algebraMap A F).range)
    (hBalance : (∑ i, coeff F N ((r i)⁻¹)) + Uext = algebraMap A F U) : False := by
  let f := algebraMap A F
  let Z := f z
  let e := 2 * (m + 1)
  have hCube' : Z ^ e * (f s ^ 3)⁻¹ ∈ f.range := hCube
  have hPos : ∀ n, n ≤ N → ∀ i, coeff F n (q i) ∈ f.range := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h₀ : n = 0
      · simpa only [h₀] using hLeading
      obtain ⟨M, g, hg⟩ := hRecurrence n (Nat.pos_of_ne_zero h₀) hn
        (fun j hj => ih j hj (le_trans hj.le hn))
      let source (i : Fin 3 ⊕ Fin 3) := f (g i) + f (b n i) * (f s ^ 3)⁻¹
      have hSource (i : Fin 3 ⊕ Fin 3) : Z ^ e * source i ∈ f.range := by
        dsimp only [source]
        rw [mul_add, mul_left_comm (Z ^ e) (f (b n i))]
        have hZE : Z ^ e ∈ f.range := ⟨z ^ e, map_pow f z e⟩
        exact f.range.add_mem (f.range.mul_mem hZE ⟨g i, rfl⟩)
          (f.range.mul_mem ⟨b n i, rfl⟩ hCube')
      exact transverse_linear_second_order_solution_regular D hz m hRegular hc hTransverse M
        (fun i => coeff F n (q i)) source hg hSource
  exact critical_triangle_no_cancellation_of_regular_positions (k := k) N q r u
    (fun i n hn => hPos n hn i) hUnits hSquare U Uext hPole hBalance

end SaariVerification
