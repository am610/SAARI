import SaariVerification.FiniteTransverseNewtonianReexpansion

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

/-- The regular inertial circular columns and signed lengths of an
exact four-body Laurent solution at a finite boundary. -/
structure FiniteLaurentNewtonianSystem (k K : Type*) [Field k] [Field K] [Algebra k K]
    (D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule) (I J U : k) where
  x : Fin 4 → K⟦X⟧
  y : Fin 4 → K⟦X⟧
  length : Fin 4 → Fin 4 → K⟦X⟧
  length_symm : ∀ i j, length i j = length j i
  length_ne_zero : ∀ i j, i ≠ j → length i j ≠ 0
  length_sq : ∀ i j, (x i - x j) * (y i - y j) = length i j ^ 2
  acceleration_x : ∀ i, D (D (x i : K⸨X⸩)) =
    ∑ j, ((x j : K⸨X⸩) - x i) * (↑(length i j) : K⸨X⸩)⁻¹ ^ 3
  acceleration_y : ∀ i, D (D (y i : K⸨X⸩)) =
    ∑ j, ((y j : K⸨X⸩) - y i) * (↑(length i j) : K⸨X⸩)⁻¹ ^ 3
  centered_x : (∑ i, x i) = 0
  centered_y : (∑ i, y i) = 0
  moment : (∑ i, (x i : K⸨X⸩) * y i) = algebraMap k K⸨X⸩ I
  angular : (∑ i, ((x i : K⸨X⸩) * D (y i) - D (x i) * y i)) = algebraMap k K⸨X⸩ J
  kinetic : (∑ i, D (x i) * D (y i)) = algebraMap k K⸨X⸩ U
  potential : (∑ e : Fin 6, (↑(length (fourPairs e).1 (fourPairs e).2) : K⸨X⸩)⁻¹) =
    algebraMap k K⸨X⸩ U

/-- The signed length indexed by the projective distance coordinates. -/
def FiniteLaurentNewtonianSystem.edge {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    (S : FiniteLaurentNewtonianSystem k K D I J U) (e : Fin 6) : K⟦X⟧ :=
  S.length (fourPairs e).1 (fourPairs e).2

/-- A finite solution can be put into a monomial physical-time
parameter while retaining the residues of its signed lengths. -/
theorem FiniteLaurentNewtonianSystem.exists_monomial_time {k K : Type*} [Field k] [Field K]
    [CharZero K] [Algebra k K] (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let rho := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C (rho (c : K⟦X⟧))) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      ∃ T : FiniteLaurentNewtonianSystem k K E I J U,
        (∀ i, rho (T.x i) = rho (S.x i) ∧ rho (T.y i) = rho (S.y i)) ∧
        ∀ i j, rho (T.length i j) = rho (S.length i j) := by
  intro t rho D E S
  obtain ⟨x, y, R, hResidue, hR, hSym, hNe, hSq, hFX, hFY, hX, hY, hI, hJ, hT, hU⟩ :=
    finite_transverse_newtonian_reexpansion N hN c S.x S.y S.length I J U
      S.length_symm S.length_ne_zero S.length_sq S.acceleration_x S.acceleration_y
      S.centered_x S.centered_y S.moment S.angular S.kinetic S.potential
  exact ⟨⟨x, y, R, hSym, hNe, hSq, hFX, hFY, hX, hY, hI, hJ, hT, hU⟩, hResidue, hR⟩

end

end SaariVerification
