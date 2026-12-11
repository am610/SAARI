import Saari.EqualMassDimThree.Closure

/-!
# Equal-Mass Exclusion of Dimension Three (`equal_mass_no_dim_three`, `0 sorry`)

Unconditional proof of the field `no_dim_three` of `EqualMassExclusions` /
`EqualMassPositiveDimClosure` (`saari_equal_mass.tex` Section `sec:d3-exclusion`): a planar
four-body Newtonian solution with `G = 1`, unit masses, center of mass `0` and moment of inertia
`1` cannot have a squared-distance orbit closure of Krull dimension three.

The proof lives in `namespace Saari.EqualMass`, in the modules `Saari/EqualMassDimThree/*.lean`:

- `Kronecker`, `RectFlow`, `RectModBridge`, `RectCertHelpers`, `RectShared`, `RectCertsBase`,
  `RectCertsP`, `RectCertsQ`, `RectElim`: projective velocity elimination at every nonsquare
  rectangle (`exists_distPoly_vanishing_on_traj_ne_zero_at_unitRect`).
- `RuppertDefs`, `RuppertCerts`, `FastPack`, `FastSound`, `FastGen`, `FastCert`, `FastDet`,
  `Ruppert`, `Irred`: irreducibility of the level-set polynomial (`irreducible_sliceBPencil`,
  `irreducible_gKPoly`); the `430 × 430` determinant is certified by `Fast.m430C_det_ne_zero`.
- `Closure`: `Saari.EqualMass.no_dim_three`.
-/

open Set

namespace Saari

/-- **Unconditional equal-mass exclusion of dimension three.** Verbatim the field `no_dim_three`
of `EqualMassExclusions` and of `EqualMassPositiveDimClosure`. -/
theorem equal_mass_no_dim_three :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 3 → False :=
  fun a b z w hSol hcent hI hdim => EqualMass.no_dim_three a b z w hSol hcent hI hdim

/-- `equal_mass_no_dim_three` discharges the third field of `EqualMassExclusions`: only the
exclusions of dimensions one and two remain as hypotheses. -/
theorem equalMassExclusions_of_no_dim_one_two
    (h1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
      (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
      (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
      (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    (h2 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
      (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
      (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
      sqDistZariskiDim a b z = 2 → False) :
    EqualMassExclusions :=
  ⟨h1, h2, equal_mass_no_dim_three⟩

end Saari
