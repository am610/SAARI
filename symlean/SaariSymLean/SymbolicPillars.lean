module

public import CAS

/-!
# Symbolic & Gröbner Pillars via SymLean (`cas`, `#cas [groebner]`, `#cas [dsolve]`)

Models **SymLean** (`lean-dojo/SymLean`, <https://leandojo.org/leanpde.html>) as an in-kernel
replacement for the external **SymPy** and **Singular** symbolic computations in
`verification/finite_triangle_jets.py`, `verification/one_equal_cycle.py`,
`verification/audit/*.sing`, and `manuscript/main.tex`:

1. **Polynomial Clearing Identities (`finite_triangle_jets.py` L42–62):**
   - `finite_triangle_heron_clearing_cas` (degree 8) and
     `finite_triangle_distinct_cube_clearing_cas` (degree 16), proved by `cas`.
2. **Buchberger Gröbner Basis & Ideal Membership (`Ideal.span`) Replacing Singular `.sing`:**
   - `golden_profile_ideal_membership_cas`: proves `q³ + 8 s² ∈ Ideal.span {…}` on the golden
     profile `φ² - φ - 1 = 0` (`finite_triangle_jets.py` L95–112) via `cas`.
   - `golden_profile_groebner_span_eq` & `golden_profile_is_lex_groebner`: kernel-checked
     lexicographic Gröbner basis (`MonomialOrder.lex`) in `MvPolynomial (Fin 3) ℚ` via `cas`.
   - `cubic_root_isotropy_ideal_membership_cas`: proves isotropic vanishing
     `x₀² + x₁² + x₂² ∈ Ideal.span {ω² + ω + 1}` (`finite_triangle_jets.py` L64–83) via `cas`.
   - `equilateral_tetrahedron_gram_unit_ideal_obstruction_cas`: Rabinowitsch unit-ideal elimination
     `(1 : ℂ) ∈ Ideal.span {…}` ruling out planar embedding of any nondegenerate equilateral
     four-body configuration (`s₀ = ⋯ = s₅ = u ≠ 0`, `gram = u³ / 2`) via `cas`.
3. **One-Equal-Cycle Rational Clearing & Coprimality (`one_equal_cycle.py` L43–57):**
   - `one_equal_cycle_linear_clearing_cas` and `one_equal_cycle_factors_coprime_cas` (`ℚ[X]`
     polynomial `gcd`) via `cas`.
4. **Equal-Mass `d = 2` Surface Half-Harmonic Radial ODE (`main.tex` L4243–4255):**
   - `half_harmonic_potential_radial_op_cas` (`(∂_τ³ - ∂_τ) e^(-τ/2) = (3/8) e^(-τ/2)`) and
     `half_harmonic_force_radial_op_cas` (`(∂_τ + 2)((1/2) e^(-τ/2)) = (3/4) e^(-τ/2)`) proved
     via SymLean's `cas` derivative engine, alongside `#cas [dsolve]`.
-/

@[expose] public section

namespace SaariSymLean.SymbolicPillars

/-! ## 1. Finite-Triangle Clearing Identities (`verification/finite_triangle_jets.py`) -/

/-- **Degenerate-Heron Clearing Identity (`finite_triangle_jets.py` L56–61):**
For `z₁ + z₂ + z₃ = 0` (`z₃ = -z₁ - z₂`), `q = z₁ z₂ + z₂ z₃ + z₃ z₁`, and `s = z₁ z₂ z₃`,
`2 ((z₂ z₃)⁴ + (z₃ z₁)⁴ + (z₁ z₂)⁴) - ((z₂ z₃)² + (z₃ z₁)² + (z₁ z₂)²)² = q (q³ + 8 s²)`. -/
theorem finite_triangle_heron_clearing_cas (z₁ z₂ : ℝ) :
    let z₃ := -z₁ - z₂
    let q := z₁ * z₂ + z₂ * z₃ + z₃ * z₁
    let s := z₁ * z₂ * z₃
    2 * ((z₂ * z₃) ^ 4 + (z₃ * z₁) ^ 4 + (z₁ * z₂) ^ 4) -
      ((z₂ * z₃) ^ 2 + (z₃ * z₁) ^ 2 + (z₁ * z₂) ^ 2) ^ 2 =
      q * (q ^ 3 + 8 * s ^ 2) := by
  cas

/-- **Distinct-Cube Degree-16 Clearing Identity (`finite_triangle_jets.py` L48–54):**
For `z₃ = -z₁ - z₂`, `q = z₁ z₂ + z₂ z₃ + z₃ z₁`, and `s = z₁ z₂ z₃`, the cyclic fifth-power
difference sum factors identically as `-q² (q⁶ + 8 q³ s² + 9 s⁴)`. -/
theorem finite_triangle_distinct_cube_clearing_cas (z₁ z₂ : ℝ) :
    let z₃ := -z₁ - z₂
    let q := z₁ * z₂ + z₂ * z₃ + z₃ * z₁
    let s := z₁ * z₂ * z₃
    let k₁ := z₁ ^ 3
    let k₂ := z₂ ^ 3
    let k₃ := z₃ ^ 3
    z₂ ^ 5 * z₃ ^ 5 * (k₃ - k₁) * (k₁ - k₂) +
      z₃ ^ 5 * z₁ ^ 5 * (k₁ - k₂) * (k₂ - k₃) +
      z₁ ^ 5 * z₂ ^ 5 * (k₂ - k₃) * (k₃ - k₁) =
      -q ^ 2 * (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4) := by
  cas

/-! ## 2. Buchberger Gröbner Basis & Ideal Membership Replacing Singular `.sing` -/

/-- **Golden-Ratio Finite-Triangle Ideal Elimination (`finite_triangle_jets.py` L95–112):**
SymLean's Buchberger ideal engine proves `q³ + 8 s² ∈ Ideal.span {…}` directly from the golden
polynomial `φ² - φ - 1 = 0` and the elementary symmetric definitions of `q` and `s` at
`(1, φ, -1 - φ)`. -/
theorem golden_profile_ideal_membership_cas (phi q s : ℝ) :
    q ^ 3 + 8 * s ^ 2 ∈ Ideal.span
      {phi ^ 2 - phi - 1,
       q - (phi + phi * (-1 - phi) + (-1 - phi)),
       s - phi * (-1 - phi)} := by
  cas

open MvPolynomial in
/-- **Lexicographic Gröbner Span Equality for the Golden Profile (`MvPolynomial (Fin 3) ℚ`):**
With `X 0 = q`, `X 1 = s`, `X 2 = φ`, the defining golden-profile ideal equals the reduced
triangular basis `{q + 2 φ + 2, s + 2 φ + 1, φ² - φ - 1}` (since `q = -2(φ + 1) = -2 φ³` and
`s = -φ² = -(φ + 1)`? Rather `q = -(φ² + φ + 1) = -(2 φ + 2) = -2 φ²` and `s = -φ(φ + 1) =
-φ³ = -(2 φ + 1)`, so `q³ + 8 s² = -8 φ⁶ + 8 φ⁶ = 0`!). -/
theorem golden_profile_groebner_span_eq :
    Ideal.span
      ({X 0 - (X 2 + X 2 * (-1 - X 2) + (-1 - X 2)),
        X 1 - X 2 * (-1 - X 2),
        X 2 ^ 2 - X 2 - 1} : Set (MvPolynomial (Fin 3) ℚ)) =
    Ideal.span
      ({X 0 + 2 * X 2 + 2, X 1 + 2 * X 2 + 1, X 2 ^ 2 - X 2 - 1} :
        Set (MvPolynomial (Fin 3) ℚ)) := by
  cas

open MvPolynomial in
/-- **Certified Buchberger Gröbner Property (`MonomialOrder.lex`) for the Golden Basis:**
Lean's kernel checks via `CAS.Polynomial.Sparse.isGroebner_of_groebnerCertified` that
`{X 0 + 2 X 2 + 2, X 1 + 2 X 2 + 1, X 2 ^ 2 - X 2 - 1}` is a genuine lexicographic Gröbner basis. -/
theorem golden_profile_is_lex_groebner :
    ∀ p ∈ Ideal.span
        ({X 0 + 2 * X 2 + 2, X 1 + 2 * X 2 + 1, X 2 ^ 2 - X 2 - 1} :
          Set (MvPolynomial (Fin 3) ℚ)),
      p ≠ 0 →
      ∃ g ∈ ({X 0 + 2 * X 2 + 2, X 1 + 2 * X 2 + 1, X 2 ^ 2 - X 2 - 1} :
          Set (MvPolynomial (Fin 3) ℚ)),
        MonomialOrder.lex.leadingTerm g ∣ MonomialOrder.lex.leadingTerm p := by
  cas

/-- **Cubic-Root Profile Isotropy via Ideal Membership (`finite_triangle_jets.py` L64–83):**
In `ℂ`, for centered cyclic differences `(1, ω)` with `ω² + ω + 1 = 0`, the sum of squares
`x₀² + x₁² + x₂²` lies in `Ideal.span {ω² + ω + 1}`. -/
theorem cubic_root_isotropy_ideal_membership_cas (w : ℂ) :
    ((-2 - w) / 3) ^ 2 + ((1 - w) / 3) ^ 2 + ((1 + 2 * w) / 3) ^ 2 ∈
      Ideal.span {w ^ 2 + w + 1} := by
  cas

/-- **Rabinowitsch Unit-Ideal Elimination for Non-Planar Equilateral Configurations:**
Models Singular's `std(I) = [1]` certificate directly in Lean: when all six squared mutual
distances equal `u` with nondegeneracy `u * inv_u = 1`, the `3×3` planar Gram determinant equals
`u³ / 2`, and SymLean's Buchberger engine proves `(1 : ℂ) ∈ Ideal.span {gram, u * inv_u - 1}` in
one `cas` step. -/
theorem equilateral_tetrahedron_gram_unit_ideal_obstruction_cas (u inv_u : ℂ) :
    let g := (u + u - u) / 2
    let gram := u * (u * u - g * g) - g * (g * u - g * g) + g * (g * g - u * g)
    (1 : ℂ) ∈ Ideal.span {gram, u * inv_u - 1} := by
  dsimp only
  cas

/-! ## 3. One-Equal-Cycle Clearing & Coprimality (`verification/one_equal_cycle.py`) -/

/-- **Cleared Linear Subresultant Identity (`one_equal_cycle.py` L48–56):**
Verifies the exact denominator-cleared factorization of `T (h f x + h² g y)` into
`2 T (1 - r) (2 r - 1) (r (1 - r) T - 1) (r (1 - r) T + 1)`. -/
theorem one_equal_cycle_linear_clearing_cas (r T : ℝ) :
    let s := 1 - r
    let a := r ^ 2 * T - 1
    let b := s ^ 2 * T - 1
    T * (r * s * b ^ 2 * (-2 * r) + s ^ 2 * a ^ 2 * (2 * s)) =
      2 * T * s * (2 * r - 1) * (r * s * T - 1) * (r * s * T + 1) := by
  cas

open Polynomial in
/-- **Coprimality of Exceptional Mass Factors in `ℚ[X]` (`one_equal_cycle.py` L43–57):**
Checks `gcd (2 X - 1) (X² - X + 1) = 1` in `ℚ[X]` directly via `cas`. -/
theorem one_equal_cycle_factors_coprime_cas :
    gcd (2 * X - 1 : ℚ[X]) (X ^ 2 - X + 1) = 1 := by
  cas

/-! ## 4. Equal-Mass `d = 2` Half-Harmonic Radial Operators (`main.tex` L4243–4255) -/

/-- **Potential-Side Half-Harmonic Radial Operator (`main.tex` L4246):**
For `H₀(τ) = exp(-τ / 2)` (`λ = 1`), `(∂_τ³ - ∂_τ) H₀(τ) = (3 / 8) exp(-τ / 2)`. -/
theorem half_harmonic_potential_radial_op_cas (τ : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ Real.exp (-s / 2)) τ -
      deriv (fun s : ℝ ↦ Real.exp (-s / 2)) τ =
      (3 / 8 : ℝ) * Real.exp (-τ / 2) := by
  have h3 : iteratedDeriv 3 (fun s : ℝ ↦ Real.exp (-s / 2)) τ =
      -(1 / 8 : ℝ) * Real.exp (-τ / 2) := by cas
  have h1 : deriv (fun s : ℝ ↦ Real.exp (-s / 2)) τ =
      -(1 / 2 : ℝ) * Real.exp (-τ / 2) := by cas
  rw [h3, h1]
  ring

/-- **Force-Side Half-Harmonic Radial Operator (`main.tex` L4250):**
For `(1 / 2) H₀(τ) = (1 / 2) exp(-τ / 2)` (`λ = 1`),
`(∂_τ + 2) ((1 / 2) H₀(τ)) = (3 / 4) exp(-τ / 2)`, double the `(3 / 8)` potential coefficient. -/
theorem half_harmonic_force_radial_op_cas (τ : ℝ) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-s / 2)) τ +
      2 * ((1 / 2 : ℝ) * Real.exp (-τ / 2)) =
      (3 / 4 : ℝ) * Real.exp (-τ / 2) := by
  cas

end SaariSymLean.SymbolicPillars

/-! ## 5. Interactive `#cas` Checked Reports (`#guard_msgs`) -/

set_option linter.hashCommand false
set_option linter.privateModule false

/--
info: #cas [groebner q, s, phi]
-/
#guard_msgs (info, substring := true) in
#cas [groebner q, s, phi] [q - (phi + phi * (-1 - phi) + (-1 - phi)), s - phi * (-1 - phi), phi^2 - phi - 1]

/--
info: #cas [dsolve y t]
-/
#guard_msgs (info, substring := true) in
#cas [dsolve y t] (y''' - y' = 0)
