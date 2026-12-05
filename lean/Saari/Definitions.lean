import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Canonical Lean 4 Definitions for the Planar Newtonian Saari Problem

This file states Donald G. Saari's constant-moment-of-inertia conjecture (1969/1970)
and the planar four-body theorems of `manuscript/main.tex` and `saari_equal_mass.tex`,
designed to avoid every standard formalization pitfall:

1. **Center-of-mass inertia:** `momentOfInertia` is defined relative to `centerOfMass m (q t)`,
   not the raw origin, so translated relative equilibria behave invariantly.
2. **Nonempty open interval:** trajectories are defined on `Set.Ioo a b` with explicit `a < b`.
3. **Genuine `C²` / `HasDerivAt` dynamics:** `IsNewtonianSolution` carries explicit velocity
   `v` with `HasDerivAt` for both `q` and `v`, preventing Mathlib junk-derivative (`deriv = 0`)
   pathologies on non-differentiable functions.
4. **Explicit collision-freeness:** `Function.Injective (q t)` on `Ioo a b`, avoiding silent
   division-by-zero (`x / 0 = 0`).
5. **Attractive sign & positive masses/gravity:** `0 < G`, `∀ i, 0 < m i`, and force directed
   along `q t j - q t i`.
6. **Uniform `SO(2)` rotation:** `IsRelativeEquilibrium` requires a single constant angular
   velocity `ω : ℝ` on `Ioo a b`.

We also define the complex-plane (`ℂ`) formulation and prove (`0 sorry`) via an explicit
`ℝ`-linear isometry `planeEquivComplex : Plane ≃ₗᵢ[ℝ] ℂ` that the Euclidean `ℝ²` and `ℂ`
statements of Saari's conjecture are logically equivalent.
-/

namespace Saari

open scoped BigOperators RealInnerProductSpace
open Finset Set

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` norm and inner product. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y)`. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  !₂[x, y]

@[simp] lemma mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] lemma mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := rfl

/-- Total mass `M = ∑ᵢ mᵢ`. -/
def totalMass {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  ∑ i, m i

lemma totalMass_pos {n : ℕ} [NeZero n] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    0 < totalMass m := by
  unfold totalMass
  exact sum_pos (fun i _ => hm i) univ_nonempty

/-! ## Euclidean `ℝ²` Formulation -/

/-- Center of mass `(∑ᵢ mᵢ)⁻¹ • ∑ᵢ mᵢ • qᵢ` in `ℝ²`. -/
noncomputable def centerOfMass {n : ℕ} (m : Fin n → ℝ) (q : Fin n → Plane) : Plane :=
  (totalMass m)⁻¹ • ∑ i, m i • q i

/-- Polar moment of inertia about the center of mass: `I(q) = ∑ᵢ mᵢ ‖qᵢ - c(q)‖²`. -/
noncomputable def momentOfInertia {n : ℕ} (m : Fin n → ℝ) (q : Fin n → Plane) : ℝ :=
  let c := centerOfMass m q
  ∑ i, m i * ‖q i - c‖ ^ 2

/-- Newtonian gravitational acceleration of body `i` in `ℝ²` with gravitational constant `G`. -/
noncomputable def newtonianAccel {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (q : Fin n → Plane)
    (i : Fin n) : Plane :=
  G • ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- Standard planar rotation `R(θ) ∈ SO(2)` acting on `Plane`. -/
noncomputable def rot2D (θ : ℝ) (p : Plane) : Plane :=
  mkPlane (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)

/-- A collision-free Newtonian `n`-body trajectory `(q, v)` on the open interval `(a, b)`. -/
structure IsNewtonianSolution {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (a b : ℝ)
    (q v : ℝ → Fin n → Plane) : Prop where
  hab : a < b
  hG : 0 < G
  hm : ∀ i, 0 < m i
  collisionFree : ∀ t ∈ Ioo a b, Function.Injective (q t)
  hasDeriv_pos : ∀ t ∈ Ioo a b, ∀ i, HasDerivAt (fun s => q s i) (v t i) t
  hasDeriv_vel : ∀ t ∈ Ioo a b, ∀ i, HasDerivAt (fun s => v s i) (newtonianAccel G m (q t) i) t

/-- `q` has constant moment of inertia about its center of mass on `(a, b)`. -/
def HasConstantMomentOfInertia {n : ℕ} (m : Fin n → ℝ) (a b : ℝ)
    (q : ℝ → Fin n → Plane) : Prop :=
  ∃ I₀ : ℝ, ∀ t ∈ Ioo a b, momentOfInertia m (q t) = I₀

/-- `q` is a planar relative equilibrium on `(a, b)`: in the center-of-mass frame, all bodies
rotate uniformly at a single constant angular speed `ω : ℝ`. -/
def IsRelativeEquilibrium {n : ℕ} (m : Fin n → ℝ) (a b : ℝ)
    (q : ℝ → Fin n → Plane) : Prop :=
  ∃ t₀ ∈ Ioo a b, ∃ ω : ℝ, ∀ t ∈ Ioo a b, ∀ i,
    q t i - centerOfMass m (q t) = rot2D (ω * (t - t₀)) (q t₀ i - centerOfMass m (q t₀))

/-- **Saari's Conjecture for `n` bodies in the Euclidean plane `ℝ²`.** -/
def SaariConjecturePlanar (n : ℕ) : Prop :=
  ∀ (G : ℝ) (m : Fin n → ℝ) (a b : ℝ) (q v : ℝ → Fin n → Plane),
    IsNewtonianSolution G m a b q v →
    HasConstantMomentOfInertia m a b q →
    IsRelativeEquilibrium m a b q

/-- **Theorem (`manuscript/main.tex`):** Saari's conjecture holds for four positive masses
in the plane. -/
abbrev SaariPlanarFourBody : Prop :=
  SaariConjecturePlanar 4

/-- **Theorem (`saari_equal_mass.tex`):** Saari's conjecture holds for four equal positive masses
in the plane. -/
def SaariPlanarFourEqualMass : Prop :=
  ∀ (G m₀ : ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane),
    IsNewtonianSolution G (fun _ => m₀) a b q v →
    HasConstantMomentOfInertia (fun _ => m₀) a b q →
    IsRelativeEquilibrium (fun _ => m₀) a b q

/-! ## Complete Global-Time (`ℝ`) Formulation & Uniform Finite Derivative Cutoff -/

/-- A complete collision-free Newtonian `n`-body trajectory `(q, v)` defined for all `t : ℝ`
(`saari_equal_mass.tex` L78–80). -/
structure IsNewtonianSolutionGlobal {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (q v : ℝ → Fin n → Plane) : Prop where
  hG : 0 < G
  hm : ∀ i, 0 < m i
  collisionFree : ∀ t : ℝ, Function.Injective (q t)
  hasDeriv_pos : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => q s i) (v t i) t
  hasDeriv_vel : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => v s i) (newtonianAccel G m (q t) i) t

/-- Constant moment of inertia about the center of mass for all `t : ℝ`. -/
def HasConstantMomentOfInertiaGlobal {n : ℕ} (m : Fin n → ℝ)
    (q : ℝ → Fin n → Plane) : Prop :=
  ∃ I₀ : ℝ, ∀ t : ℝ, momentOfInertia m (q t) = I₀

/-- Global planar relative equilibrium on `ℝ` with nonvanishing angular speed `ω ≠ 0` and explicit
uniform linear center-of-mass motion `c(q t) = c(q 0) + t • c(v 0)`. -/
def IsRelativeEquilibriumGlobal {n : ℕ} (m : Fin n → ℝ)
    (q v : ℝ → Fin n → Plane) : Prop :=
  (∀ t : ℝ, centerOfMass m (q t) = centerOfMass m (q 0) + t • centerOfMass m (v 0)) ∧
  ∃ ω : ℝ, ω ≠ 0 ∧ ∀ (t : ℝ) (i : Fin n),
    q t i - centerOfMass m (q t) = rot2D (ω * t) (q 0 i - centerOfMass m (q 0))

/-- Global-time (`t ∈ ℝ`) statement of the planar Newtonian Saari conjecture. -/
def SaariConjecturePlanarGlobal (n : ℕ) : Prop :=
  ∀ (G : ℝ) (m : Fin n → ℝ) (q v : ℝ → Fin n → Plane),
    IsNewtonianSolutionGlobal G m q v →
    HasConstantMomentOfInertiaGlobal m q →
    IsRelativeEquilibriumGlobal m q v

/-- Global-time (`t ∈ ℝ`) planar four-equal-mass theorem (`saari_equal_mass.tex` L78–87). -/
def SaariPlanarFourEqualMassGlobal : Prop :=
  ∀ (G m₀ : ℝ) (q v : ℝ → Fin 4 → Plane),
    IsNewtonianSolutionGlobal G (fun _ => m₀) q v →
    HasConstantMomentOfInertiaGlobal (fun _ => m₀) q →
    IsRelativeEquilibriumGlobal (fun _ => m₀) q v

/-- Vanishing of the first `N` time derivatives `I'(t₀) = ⋯ = I⁽ᴺ⁾(t₀) = 0` of the center-of-mass
moment of inertia at a single instant `t₀` (`manuscript/main.tex` L98–104). -/
def HasVanishingInertiaJet {n : ℕ} (m : Fin n → ℝ) (N : ℕ) (t₀ : ℝ)
    (q : ℝ → Fin n → Plane) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N → iteratedDeriv k (fun s => momentOfInertia m (q s)) t₀ = 0

/-- `N` is a uniform single-instant derivative-test order for the planar `n`-body Saari problem if
vanishing of `I'(t₀), …, I⁽ᴺ⁾(t₀)` at one collision-free instant forces relative equilibrium for
every positive mass vector (`manuscript/main.tex` L98–101). -/
def IsUniformInertiaJetOrder (n N : ℕ) : Prop :=
  ∀ (G : ℝ) (m : Fin n → ℝ) (a b : ℝ) (q v : ℝ → Fin n → Plane),
    IsNewtonianSolution G m a b q v →
    (∃ t₀ ∈ Ioo a b, HasVanishingInertiaJet m N t₀ q) →
    IsRelativeEquilibrium m a b q

/-- **Corollary (`manuscript/main.tex` L98–107, Uniform Derivative Test):**
There exists a least order `N_*` with `14 ≤ N_* ≤ 2^18 * 81^17` such that vanishing of the first
`N_*` inertia derivatives at one collision-free instant forces a relative equilibrium for all
positive four-body mass vectors. -/
def SaariUniformJetCutoffFourBody : Prop :=
  ∃ N_star : ℕ,
    IsUniformInertiaJetOrder 4 N_star ∧
    (∀ M : ℕ, M < N_star → ¬ IsUniformInertiaJetOrder 4 M) ∧
    14 ≤ N_star ∧ N_star ≤ 2 ^ 18 * 81 ^ 17

/-! ## Complex Plane `ℂ` Formulation and Isometric Equivalence -/

/-- Center of mass in `ℂ`. -/
noncomputable def centerOfMassC {n : ℕ} (m : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  (totalMass m : ℂ)⁻¹ * ∑ i, (m i : ℂ) * z i

/-- Polar moment of inertia about the center of mass in `ℂ`. -/
noncomputable def momentOfInertiaC {n : ℕ} (m : Fin n → ℝ) (z : Fin n → ℂ) : ℝ :=
  let c := centerOfMassC m z
  ∑ i, m i * ‖z i - c‖ ^ 2

/-- Newtonian gravitational acceleration of body `i` in `ℂ`. -/
noncomputable def newtonianAccelC {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ)
    (i : Fin n) : ℂ :=
  (G : ℂ) * ∑ j ∈ univ.erase i, ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)

/-- A collision-free Newtonian `n`-body trajectory `(z, w)` in `ℂ` on `(a, b)`. -/
structure IsNewtonianSolutionC {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (a b : ℝ)
    (z w : ℝ → Fin n → ℂ) : Prop where
  hab : a < b
  hG : 0 < G
  hm : ∀ i, 0 < m i
  collisionFree : ∀ t ∈ Ioo a b, Function.Injective (z t)
  hasDeriv_pos : ∀ t ∈ Ioo a b, ∀ i, HasDerivAt (fun s => z s i) (w t i) t
  hasDeriv_vel : ∀ t ∈ Ioo a b, ∀ i, HasDerivAt (fun s => w s i) (newtonianAccelC G m (z t) i) t

/-- Constant moment of inertia about the center of mass in `ℂ`. -/
def HasConstantMomentOfInertiaC {n : ℕ} (m : Fin n → ℝ) (a b : ℝ)
    (z : ℝ → Fin n → ℂ) : Prop :=
  ∃ I₀ : ℝ, ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀

/-- Planar relative equilibrium in `ℂ` via `exp(i ω (t - t₀))`. -/
def IsRelativeEquilibriumC {n : ℕ} (m : Fin n → ℝ) (a b : ℝ)
    (z : ℝ → Fin n → ℂ) : Prop :=
  ∃ t₀ ∈ Ioo a b, ∃ ω : ℝ, ∀ t ∈ Ioo a b, ∀ i,
    z t i - centerOfMassC m (z t) =
      Complex.exp (((ω * (t - t₀) : ℝ) : ℂ) * Complex.I) * (z t₀ i - centerOfMassC m (z t₀))

/-- Saari's conjecture in `ℂ` coordinates. -/
def SaariConjectureComplex (n : ℕ) : Prop :=
  ∀ (G : ℝ) (m : Fin n → ℝ) (a b : ℝ) (z w : ℝ → Fin n → ℂ),
    IsNewtonianSolutionC G m a b z w →
    HasConstantMomentOfInertiaC m a b z →
    IsRelativeEquilibriumC m a b z

/-- Explicit `ℝ`-linear equivalence `Plane ≃ₗ[ℝ] ℂ` sending `(x, y) ↦ x + i y`. -/
noncomputable def planeLinearEquivComplex : Plane ≃ₗ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := mkPlane z.re z.im
  left_inv p := by
    ext i
    fin_cases i <;> simp [mkPlane]
  right_inv z := by
    apply Complex.ext <;> simp [mkPlane]
  map_add' p q := by
    apply Complex.ext <;> simp
  map_smul' r p := by
    apply Complex.ext <;> simp

/-- `planeLinearEquivComplex` is an `ℝ`-linear isometry `Plane ≃ₗᵢ[ℝ] ℂ`. -/
noncomputable def planeEquivComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  { planeLinearEquivComplex with
    norm_map' p := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_two, planeLinearEquivComplex, sq] }

lemma planeEquivComplex_smul_eq_mul (r : ℝ) (p : Plane) :
    planeEquivComplex (r • p) = (r : ℂ) * planeEquivComplex p := by
  rw [planeEquivComplex.map_smul, Complex.real_smul]

lemma planeEquivComplex_rot2D (θ : ℝ) (p : Plane) :
    planeEquivComplex (rot2D θ p) =
      Complex.exp ((θ : ℂ) * Complex.I) * planeEquivComplex p := by
  apply Complex.ext
  · simp [planeEquivComplex, planeLinearEquivComplex, rot2D,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [planeEquivComplex, planeLinearEquivComplex, rot2D,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring

lemma planeEquivComplex_centerOfMass {n : ℕ} (m : Fin n → ℝ) (q : Fin n → Plane) :
    planeEquivComplex (centerOfMass m q) =
      centerOfMassC m (fun i => planeEquivComplex (q i)) := by
  unfold centerOfMass centerOfMassC
  rw [planeEquivComplex_smul_eq_mul, map_sum]
  simp only [planeEquivComplex_smul_eq_mul, Complex.ofReal_inv]

lemma planeEquivComplex_momentOfInertia {n : ℕ} (m : Fin n → ℝ) (q : Fin n → Plane) :
    momentOfInertiaC m (fun i => planeEquivComplex (q i)) = momentOfInertia m q := by
  unfold momentOfInertia momentOfInertiaC
  rw [← planeEquivComplex_centerOfMass]
  apply sum_congr rfl
  intro i _
  rw [← map_sub, planeEquivComplex.norm_map]

lemma planeEquivComplex_newtonianAccel {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (q : Fin n → Plane)
    (i : Fin n) :
    planeEquivComplex (newtonianAccel G m q i) =
      newtonianAccelC G m (fun j => planeEquivComplex (q j)) i := by
  unfold newtonianAccel newtonianAccelC
  rw [planeEquivComplex_smul_eq_mul, map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [planeEquivComplex_smul_eq_mul, ← map_sub, planeEquivComplex.norm_map]

/-- **Equivalence Theorem:** The Euclidean `ℝ²` and Complex `ℂ` formulations of the planar
Newtonian Saari conjecture are logically equivalent for every `n`. -/
theorem saariConjecturePlanar_iff_complex (n : ℕ) :
    SaariConjecturePlanar n ↔ SaariConjectureComplex n := by
  constructor
  · intro hPlanar G m a b z w hSol hConst
    let Φ := planeEquivComplex.symm.toContinuousLinearEquiv
    let q : ℝ → Fin n → Plane := fun t i => planeEquivComplex.symm (z t i)
    let v : ℝ → Fin n → Plane := fun t i => planeEquivComplex.symm (w t i)
    have hq_to_z : ∀ t, (fun i => planeEquivComplex (q t i)) = z t := by
      intro t; ext i; exact planeEquivComplex.apply_symm_apply (z t i)
    have hSolP : IsNewtonianSolution G m a b q v := by
      refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
      · intro t ht i j hij
        exact hSol.collisionFree t ht (planeEquivComplex.symm.injective.eq_iff.mp hij)
      · intro t ht i
        exact ContinuousLinearMap.hasFDerivAt (Φ : ℂ →L[ℝ] Plane) |>.comp_hasDerivAt t
          (hSol.hasDeriv_pos t ht i)
      · intro t ht i
        have hd := ContinuousLinearMap.hasFDerivAt (Φ : ℂ →L[ℝ] Plane) |>.comp_hasDerivAt t
          (hSol.hasDeriv_vel t ht i)
        have hacc : (Φ : ℂ →L[ℝ] Plane) (newtonianAccelC G m (z t) i) =
            newtonianAccel G m (q t) i := by
          apply planeEquivComplex.injective
          rw [planeEquivComplex_newtonianAccel, hq_to_z]
          exact planeEquivComplex.apply_symm_apply _
        rw [← hacc]
        exact hd
    have hConstP : HasConstantMomentOfInertia m a b q := by
      rcases hConst with ⟨I₀, hI₀⟩
      refine ⟨I₀, fun t ht => ?_⟩
      rw [← planeEquivComplex_momentOfInertia, hq_to_z]
      exact hI₀ t ht
    rcases hPlanar G m a b q v hSolP hConstP with ⟨t₀, ht₀, ω, hRE⟩
    refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
    have hstep := congrArg planeEquivComplex (hRE t ht i)
    simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, hq_to_z, q] using hstep
  · intro hComp G m a b q v hSol hConst
    let Ψ := planeEquivComplex.toContinuousLinearEquiv
    let z : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (q t i)
    let w : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (v t i)
    have hSolC : IsNewtonianSolutionC G m a b z w := by
      refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
      · intro t ht i j hij
        exact hSol.collisionFree t ht (planeEquivComplex.injective hij)
      · intro t ht i
        exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
          (hSol.hasDeriv_pos t ht i)
      · intro t ht i
        have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
          (hSol.hasDeriv_vel t ht i)
        have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G m (q t) i) =
            newtonianAccelC G m (z t) i :=
          planeEquivComplex_newtonianAccel G m (q t) i
        rw [← hacc]
        exact hd
    have hConstC : HasConstantMomentOfInertiaC m a b z := by
      rcases hConst with ⟨I₀, hI₀⟩
      exact ⟨I₀, fun t ht => by simpa [z, planeEquivComplex_momentOfInertia] using hI₀ t ht⟩
    rcases hComp G m a b z w hSolC hConstC with ⟨t₀, ht₀, ω, hREC⟩
    refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
    apply planeEquivComplex.injective
    simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, z] using hREC t ht i

end Saari
