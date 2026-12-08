import SaariVerification.FiniteTransverseTrueTriangleLocal

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 5600000 in
/-- The four-body Newtonian Laurent equations exclude a finite transverse
triangle with one true edge, numbered 12, and three regular exterior forces. -/
theorem finite_transverse_true_triangle_false_of_newtonian {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (X Y : Fin 4 → K⟦X⟧)
    (R : Fin 4 → Fin 4 → K⟦X⟧) (hSym : ∀ a b, R a b = R b a)
    (hR : ∀ a b, a ≠ b → R a b ≠ 0)
    (hOuter : ∀ a : Fin 3, IsUnit (R 0 a.succ))
    (hSquare : ∀ a b, (X a - X b) * (Y a - Y b) = R a b ^ 2)
    (U : k) (hPotential : (∑ i : Fin 6, (R (fourPairs i).1 (fourPairs i).2 : K⸨X⸩)⁻¹) =
        algebraMap k K⸨X⸩ U) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)) (0 : Derivation k K K)
    let w (a b : Fin 4) := (R a b : K⸨X⸩)⁻¹
    (∀ a, D (D (X a : K⸨X⸩)) = ∑ b, ((X b : K⸨X⸩) - X a) * w a b ^ 3) →
    (∀ a, D (D (Y a : K⸨X⸩)) = ∑ b, ((Y b : K⸨X⸩) - Y a) * w a b ^ 3) →
    let ρ := IsLocalRing.residue K⟦X⟧
    ρ (X 2) = ρ (X 1) → ρ (X 3) ≠ ρ (X 1) → ρ (Y 2) = ρ (Y 1) → ρ (Y 3) = ρ (Y 1) → False := by
  intro t D w hForceX hForceY ρ hTrue hLarge hY₂ hY₃
  let A := K⟦X⟧
  let F := K⸨X⸩
  let f : A →ₐ[k] F := { toRingHom := HahnSeries.ofPowerSeries ℤ K, commutes' := fun _ => rfl }
  let x : Fin 3 → A := ![X 2 - X 1, X 3 - X 1, X 3 - X 2]
  let y : Fin 3 → A := ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 2]
  let r : Fin 3 → A := ![R 1 2, R 1 3, R 2 3]
  let e (a : Fin 3) : Aˣ := (hOuter a).unit
  have he (a : Fin 3) : (e a : A) = R 0 a.succ := (hOuter a).unit_spec
  have hS (i : Fin 3) : x i * y i = r i ^ 2 := by
    fin_cases i
    · exact (hSquare 2 1).trans (by rw [hSym 2 1] <;> rfl)
    · exact (hSquare 3 1).trans (by rw [hSym 3 1] <;> rfl)
    · exact (hSquare 3 2).trans (by rw [hSym 3 2] <;> rfl)
  have hNZero (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact hR 1 2 (by decide)
    · exact hR 1 3 (by decide)
    · exact hR 2 3 (by decide)
  have hy (i : Fin 3) : ρ (y i) = 0 := by
    fin_cases i
    · change ρ (Y 2 - Y 1) = 0
      rw [map_sub, hY₂, sub_self]
    · change ρ (Y 3 - Y 1) = 0
      rw [map_sub, hY₃, sub_self]
    · change ρ (Y 3 - Y 2) = 0
      rw [map_sub, hY₃, hY₂, sub_self]
  have hZero (i : Fin 3) : ρ (r i) = 0 := by
    have h := congrArg ρ (hS i)
    rw [map_mul, hy, mul_zero, map_pow] at h
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h.symm
  have hX₀ : ρ (x 0) = 0 := by
    change ρ (X 2 - X 1) = 0
    rw [map_sub, hTrue, sub_self]
  have hX₁ : IsUnit (x 1) := (IsLocalRing.residue_ne_zero_iff_isUnit (x 1)).mp (by
    change ρ (X 3 - X 1) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.mpr hLarge)
  have hX₂ : IsUnit (x 2) := (IsLocalRing.residue_ne_zero_iff_isUnit (x 2)).mp (by
    change ρ (X 3 - X 2) ≠ 0
    rw [map_sub, hTrue]
    exact sub_ne_zero.mpr hLarge)
  have hAddX : x 0 = x 1 - x 2 := by
    change X 2 - X 1 = (X 3 - X 1) - (X 3 - X 2)
    ring
  have hAddY : y 0 = y 1 - y 2 := by
    change Y 2 - Y 1 = (Y 3 - Y 1) - (Y 3 - Y 2)
    ring
  have hE (j : Fin 3) : w 0 j.succ = (f (e j : A))⁻¹ := by
    change _ = (f (e j : A))⁻¹
    rw [he]
    rfl
  have hW (a b : Fin 4) : w a b = w b a := congrArg (fun r₀ : A => (r₀ : F)⁻¹) (hSym a b)
  have hPotEq : (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U := by
    simp only [Fin.sum_univ_three, he, r]
    change ((f (R 1 2))⁻¹ + (f (R 1 3))⁻¹ + (f (R 2 3))⁻¹) +
      ((f (R 0 1))⁻¹ + (f (R 0 2))⁻¹ + (f (R 0 3))⁻¹) = _
    have hDirect : (f (R 0 1))⁻¹ + (f (R 0 2))⁻¹ + (f (R 0 3))⁻¹ +
        (f (R 1 2))⁻¹ + (f (R 1 3))⁻¹ + (f (R 2 3))⁻¹ = algebraMap k F U := by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc] using hPotential
    linear_combination hDirect
  have hPot : (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    change f (algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A)) = _
    rw [map_sub, map_sum, f.commutes]
    simp only [map_units_inv]
    exact (eq_sub_of_add_eq hPotEq).symm
  obtain ⟨_, eX, _, hFX, _⟩ := finite_true_triangle_relative_forces_of_newtonian
    f D X (f ∘ r) e w hW hE rfl rfl rfl hForceX
  obtain ⟨_, eY, eZ, hFY, hFZ⟩ := finite_true_triangle_relative_forces_of_newtonian
    f D Y (f ∘ r) e w hW hE rfl rfl rfl hForceY
  exact finite_transverse_true_triangle_powerSeries_false (k := k) N hN c r x y
    hNZero hZero hX₀ hX₁ hX₂ hAddX hAddY hS hPot eX eY eZ hFX hFY hFZ

end

end SaariVerification
