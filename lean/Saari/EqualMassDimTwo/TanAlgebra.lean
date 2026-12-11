import Mathlib

/-!
# Equal-Mass (`no_dim_two`, D2.6): leading-coefficient algebra of the tangential cases (`0 sorry`)

Pure field algebra extracted from `saari_equal_mass.tex` Section 4 (tangential divisors). Each lemma is
the algebraic core of one step; the analytic set-up (flow box, Puiseux branches, leading orders) is
supplied by the caller. All statements are over an arbitrary field, so they apply to leading
coefficients in `ℂ`, in a Puiseux field, or in a field of meromorphic germs.

* `recip_sum_mul_mem`, `recip_sum_div_mem` (4.9 `δ > 0`, 4.12, 4.14): three nonzero signed lengths with
  squares in a subfield `K` and zero reciprocal sum lie in one square class: `bᵢ bⱼ ∈ K`, `bᵢ / bⱼ ∈ K`.
* `star_collinear_exclusion` (4.9 `δ < 0`): `u² = ±1` and `(u-1)² = ±1` are incompatible.
* `cube_phases` (4.10 `Q ≡ 0`, 4.12): zero square sum and zero reciprocal sum force `e₁ = e₂ = 0`, so
  `a³ = b³ = c³`.
* `centered_null_column` (4.12): a nonzero centered column with zero square sum has nonzero, pairwise
  distinct entries.
* `star_third_length`, `star_shape` (4.10): the potential labelling `a, aλ, -aλ/(1+λ)` and the shape
  equations `XY = λ²`, `X + Y = 1 + λ² - λ²/(1+λ)²`.
* `opposite_balance` (4.15, 4.17 unequal exponents): `X r(r-1) = -Y`, `X r(r+1) = Y`, `Y ≠ 0`, `r ≠ 0`
  is impossible.
* `exponent_balance`, `attached_exponent` (4.15, 4.17): `r - 2 = -3(1+r)/2 ⇒ r = 1/5`; the attached
  version leaves only `d = 0, r = 1/2`.
* `path_equal_exponent` (4.15, equal exponents in `(0,1)`): `η² = -1`, `ρ(1+η) = -η`, `r = 1/5` and
  `-ρ⁻¹(r+1)/(r-1) = η⁻³ - 1` are incompatible.
* `fifth_sixteenth_balance` (4.15 bounded case, 4.17 `d = 0`): `(5/16)κα = -wγ⁻³`,
  `(3/4)κγ²/w = -T`, `αγT = 2` are incompatible.
* `attached_eta_not_cube_root` (4.17): `η²/(1+η)² = 2(1+η²)` forces `η³ ≠ 1`.
* `attached_half_exponent` (4.17 `d = 0, r = 1/2`): with `η² = -1`, the two `Z''` constants differ.
* `path_end_maxima_delta_zero` (4.14): `p'' = -2pF`, `k'' = 2kF`, `k = -p` force `p = 0`.
-/

namespace Saari.EqualMass
namespace DimTwoTan

section RecipSum

variable {L : Type*} [Field L]

/-- **Square class of a vanishing reciprocal sum** (4.9, 4.12, 4.14). If three nonzero `bᵢ` have
squares in a subfield `K` (char `≠ 2`) and `b₁⁻¹ + b₂⁻¹ + b₃⁻¹ = 0`, then `b₁ b₂ ∈ K`. -/
theorem recip_sum_mul_mem (K : Subfield L) (h2 : (2 : L) ≠ 0) {b₁ b₂ b₃ : L}
    (h1 : b₁ ≠ 0) (h2' : b₂ ≠ 0) (s1 : b₁ ^ 2 ∈ K) (s2 : b₂ ^ 2 ∈ K) (s3 : b₃ ^ 2 ∈ K)
    (hsum : b₁⁻¹ + b₂⁻¹ + b₃⁻¹ = 0) : b₁ * b₂ ∈ K := by
  have e3 : b₃⁻¹ = -(b₁⁻¹ + b₂⁻¹) := by linear_combination hsum
  have key : (2 : L) * (b₁ * b₂)⁻¹ = (b₃ ^ 2)⁻¹ - (b₁ ^ 2)⁻¹ - (b₂ ^ 2)⁻¹ := by
    rw [← inv_pow, ← inv_pow, ← inv_pow, e3, mul_inv]; ring
  have hK : (2 : L) * (b₁ * b₂)⁻¹ ∈ K := by
    rw [key]; exact K.sub_mem (K.sub_mem (K.inv_mem s3) (K.inv_mem s1)) (K.inv_mem s2)
  have two : (2 : L) ∈ K := by simp
  have hinv : (b₁ * b₂)⁻¹ ∈ K := by
    have : (b₁ * b₂)⁻¹ = (2 : L)⁻¹ * ((2 : L) * (b₁ * b₂)⁻¹) := by field_simp
    rw [this]; exact K.mul_mem (K.inv_mem two) hK
  simpa using K.inv_mem hinv

/-- The ratio form of `recip_sum_mul_mem`: `b₁ / b₂ ∈ K`. -/
theorem recip_sum_div_mem (K : Subfield L) (h2 : (2 : L) ≠ 0) {b₁ b₂ b₃ : L}
    (h1 : b₁ ≠ 0) (h2' : b₂ ≠ 0) (s1 : b₁ ^ 2 ∈ K) (s2 : b₂ ^ 2 ∈ K) (s3 : b₃ ^ 2 ∈ K)
    (hsum : b₁⁻¹ + b₂⁻¹ + b₃⁻¹ = 0) : b₁ / b₂ ∈ K := by
  have hm := recip_sum_mul_mem K h2 h1 h2' s1 s2 s3 hsum
  have : b₁ / b₂ = (b₁ * b₂) * (b₂ ^ 2)⁻¹ := by field_simp
  rw [this]; exact K.mul_mem hm (K.inv_mem s2)

end RecipSum

section Leading

variable {K : Type*} [Field K] [CharZero K]

/-- **Collinear force kernel** (4.9, `δ < 0`; reused in 4.12). Positions `0, 1, u` with vanishing
signed forces on the first two bodies would need `u² = ±1` and `(u - 1)² = ±1`. -/
theorem star_collinear_exclusion (u : K) (hu : u ^ 2 = 1 ∨ u ^ 2 = -1)
    (hv : (u - 1) ^ 2 = 1 ∨ (u - 1) ^ 2 = -1) : False := by
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2
  · have : (3 : K) = 0 := by linear_combination (2 * u + 1) * (h1 - h2) - 4 * h1
    exact three_ne_zero this
  · have : (5 : K) = 0 := by linear_combination 4 * h1 - (2 * u + 3) * (h1 - h2)
    norm_num at this
  · have : (5 : K) = 0 := by linear_combination 4 * h1 - (2 * u - 1) * (h1 - h2)
    norm_num at this
  · have : (5 : K) = 0 := by linear_combination 4 * h1 - (2 * u + 1) * (h1 - h2)
    norm_num at this

omit [CharZero K] in
/-- **Cube-root phases** (4.10 `Q ≡ 0`, 4.12). Zero square sum and zero reciprocal sum force
`e₁ = e₂ = 0`, hence `a³ = b³ = c³ (= abc)`. -/
theorem cube_phases {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 0) (hrec : a⁻¹ + b⁻¹ + c⁻¹ = 0) :
    a + b + c = 0 ∧ a * b + b * c + c * a = 0 ∧ a ^ 3 = b ^ 3 ∧ b ^ 3 = c ^ 3 := by
  have e2 : a * b + b * c + c * a = 0 := by
    have : a * b + b * c + c * a = (a * b * c) * (a⁻¹ + b⁻¹ + c⁻¹) := by field_simp; ring
    rw [this, hrec, mul_zero]
  have e1 : a + b + c = 0 := by
    have : (a + b + c) ^ 2 = 0 := by linear_combination hsq + 2 * e2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨e1, e2, ?_, ?_⟩
  · linear_combination (a - b) * (a + b) * e1 - (a - b) * e2
  · linear_combination (b - c) * (b + c) * e1 - (b - c) * e2

/-- **Centered null column** (4.12). A nonzero centered triple with zero square sum has nonzero,
pairwise distinct entries (up to scale, the cube roots of unity). -/
theorem centered_null_column {p₀ p₁ p₂ : K} (hs : p₀ + p₁ + p₂ = 0)
    (hq : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 = 0) (hne : ¬(p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0)) :
    (p₀ ≠ 0 ∧ p₁ ≠ 0 ∧ p₂ ≠ 0) ∧ (p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₀ ≠ p₂) := by
  have e2 : p₀ * p₁ + p₁ * p₂ + p₂ * p₀ = 0 := by
    have : (2 : K) * (p₀ * p₁ + p₁ * p₂ + p₂ * p₀) = 0 := by
      linear_combination (p₀ + p₁ + p₂) * hs - hq
    simpa using this
  -- each entry is a cube root of `e₃ = p₀ p₁ p₂`
  have c0 : p₀ ^ 3 = p₀ * p₁ * p₂ := by
    linear_combination p₀ ^ 2 * hs - p₀ * e2
  have c1 : p₁ ^ 3 = p₀ * p₁ * p₂ := by
    linear_combination p₁ ^ 2 * hs - p₁ * e2
  have c2 : p₂ ^ 3 = p₀ * p₁ * p₂ := by
    linear_combination p₂ ^ 2 * hs - p₂ * e2
  have nz : p₀ ≠ 0 ∧ p₁ ≠ 0 ∧ p₂ ≠ 0 := by
    by_contra hcon
    have e3 : p₀ * p₁ * p₂ = 0 := by
      rcases not_and_or.mp hcon with h | h
      · rw [not_not.mp h]; ring
      rcases not_and_or.mp h with h | h
      · rw [not_not.mp h]; ring
      · rw [not_not.mp h]; ring
    exact hne ⟨pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (c0.trans e3),
      pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (c1.trans e3),
      pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (c2.trans e3)⟩
  refine ⟨nz, ?_, ?_, ?_⟩
  · intro h
    have : (6 : K) * p₀ ^ 2 = 0 := by
      rw [← h] at hs hq; linear_combination hq - (p₂ - 2 * p₀) * hs
    exact nz.1 (by simpa using this)
  · intro h
    have : (6 : K) * p₁ ^ 2 = 0 := by
      rw [← h] at hs hq; linear_combination hq - (p₀ - 2 * p₁) * hs
    exact nz.2.1 (by simpa using this)
  · intro h
    have : (6 : K) * p₀ ^ 2 = 0 := by
      rw [← h] at hs hq; linear_combination hq - (p₁ - 2 * p₀) * hs
    exact nz.1 (by simpa using this)

omit [CharZero K] in
/-- **Potential labelling** (4.10). With signed lengths `a`, `a λ`, `c` (all nonzero) and zero
reciprocal sum, `1 + λ ≠ 0` and `c = -a λ / (1 + λ)`. -/
theorem star_third_length {a l c : K} (ha : a ≠ 0) (hl : l ≠ 0) (hc : c ≠ 0)
    (hrec : a⁻¹ + (a * l)⁻¹ + c⁻¹ = 0) : 1 + l ≠ 0 ∧ c = -(a * l) / (1 + l) := by
  have key : (1 + l) * c = -(a * l) := by
    field_simp at hrec; linear_combination hrec
  have h1 : 1 + l ≠ 0 := by
    intro h; rw [h, zero_mul] at key
    exact mul_ne_zero ha hl (by linear_combination key)
  exact ⟨h1, by field_simp; linear_combination key⟩

omit [CharZero K] in
/-- **Shape equations** (4.10). Circular relative vectors `(a, a)` and `(aX, aY)` from body one with
squared lengths `(aλ)²` and `c² = (aλ/(1+λ))²` give `XY = λ²` and `X + Y = 1 + λ² - λ²/(1+λ)²`. -/
theorem star_shape {a l X Y : K} (ha : a ≠ 0) (hl1 : 1 + l ≠ 0)
    (h13 : (a * X) * (a * Y) = (a * l) ^ 2)
    (h23 : (a - a * X) * (a - a * Y) = (-(a * l) / (1 + l)) ^ 2) :
    X * Y = l ^ 2 ∧ X + Y = 1 + l ^ 2 - l ^ 2 / (1 + l) ^ 2 := by
  have hXY : X * Y = l ^ 2 := by
    have : a ^ 2 * (X * Y - l ^ 2) = 0 := by linear_combination h13
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) ha
    · linear_combination h
  refine ⟨hXY, ?_⟩
  field_simp at h23
  field_simp
  linear_combination (-1 : K) * h23 + (1 + l) ^ 2 * hXY

/-- **Opposite balances** (4.15, 4.17, unequal growth exponents). The two leading force balances
`X r (r - 1) = -Y` and `X r (r + 1) = Y` with `Y ≠ 0`, `r ≠ 0` are incompatible. -/
theorem opposite_balance {X Y r : K} (h1 : X * r * (r - 1) = -Y) (h2 : X * r * (r + 1) = Y)
    (hY : Y ≠ 0) (hr : r ≠ 0) : False := by
  have : (2 : K) * X * r ^ 2 = 0 := by linear_combination h1 + h2
  have hX : X = 0 := by simpa [hr] using this
  exact hY (by rw [← h2, hX]; ring)

/-- **Exponent balance** (4.15, 4.17): `r - 2 = -3(1 + r)/2` iff `r = 1/5`. -/
theorem exponent_balance {r : K} (h : r - 2 = -3 * (1 + r) / 2) : r = 1 / 5 := by
  field_simp at h ⊢; linear_combination h

/-- **Attached exponent** (4.17): `r - 2 = -3(d+1)/2` with `d ∈ {0,1}` and `r > d` leaves only
`d = 0`, `r = 1/2`. -/
theorem attached_exponent {r d : ℝ} (hd : d = 0 ∨ d = 1) (hrd : d < r)
    (h : r - 2 = -3 * (d + 1) / 2) : d = 0 ∧ r = 1 / 2 := by
  rcases hd with rfl | rfl
  · exact ⟨rfl, by linarith⟩
  · exfalso; linarith

/-- **Equal exponents in `(0,1)`** (4.15). With `η² = -1`, `ρ (1 + η) = -η`, `r = 1/5`, the leading
`d''` coefficient `-ρ⁻¹ (r + 1)/(r - 1)` cannot equal the force coefficient `η⁻³ - 1`. -/
theorem path_equal_exponent {η ρ r : K} (hη : η ^ 2 = -1) (hρ : ρ * (1 + η) = -η)
    (hr : r = 1 / 5) (h : -ρ⁻¹ * (r + 1) / (r - 1) = η⁻¹ ^ 3 - 1) : False := by
  have hη0 : η ≠ 0 := by rintro rfl; norm_num at hη
  have hρ0 : ρ ≠ 0 := by rintro rfl; exact hη0 (by linear_combination hρ)
  have hinv : η⁻¹ = -η := by
    field_simp; linear_combination hη
  have hρinv : ρ⁻¹ = η - 1 := by
    have : ρ⁻¹ = -(1 + η) * η⁻¹ := by
      field_simp; linear_combination hρ
    rw [this, hinv]; linear_combination hη
  rw [hρinv, hinv, hr] at h
  have h2 : (η - 1) / 2 = 0 := by linear_combination h - η * hη
  have : η = 1 := by linear_combination 2 * h2
  rw [this] at hη; norm_num at hη

/-- **Next-order balance** (4.15 bounded exponents, 4.17 `d = 0`). The force equations
`(5/16) κ α = -w γ⁻³`, `(3/4) κ γ² / w = -T` and the reciprocal-sum normalisation `α γ T = 2`
are incompatible (the first two force `α γ T = 12/5`). -/
theorem fifth_sixteenth_balance {κ α γ w T : K} (hα : α ≠ 0) (hγ : γ ≠ 0) (hw : w ≠ 0)
    (h1 : 5 / 16 * κ * α = -(w * γ⁻¹ ^ 3)) (h2 : 3 / 4 * κ * γ ^ 2 / w = -T)
    (h3 : α * γ * T = 2) : False := by
  have hκ : κ = -(16 * w) / (5 * α * γ ^ 3) := by
    field_simp at h1 ⊢; linear_combination h1
  rw [hκ] at h2
  field_simp at h2
  have : (8 : K) = 0 := by linear_combination -h2 + 20 * h3
  norm_num at this

/-- **Attached leading ratio** (4.17 `d = 0`). `η²/(1+η)² = 2(1+η²)` (with `η ≠ 0`, `1 + η ≠ 0`)
excludes `η³ = 1`, i.e. `η⁻³ ≠ 1`. -/
theorem attached_eta_not_cube_root {η : K} (h0 : η ≠ 0) (h1 : 1 + η ≠ 0)
    (h : η ^ 2 / (1 + η) ^ 2 = 2 * (1 + η ^ 2)) : η ^ 3 ≠ 1 := by
  intro h3
  have h' : η ^ 2 = 2 * (1 + η ^ 2) * (1 + η) ^ 2 := by
    field_simp at h; linear_combination h
  have hfac : (η - 1) * (η ^ 2 + η + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp hfac with h4 | h4
  · have : η = 1 := by linear_combination h4
    rw [this] at h'; norm_num at h'
  · -- `1 + η = -η²`, `(1+η)² = η⁴ = η`, `1 + η² = -η`
    have : (3 : K) * η ^ 2 = 0 := by linear_combination h' + 2 * (η ^ 2 + η + 1) * h4
    exact h0 (by simpa using this)

/-- **Half-exponent attached case** (4.17 `d = 0`, `r = 1/2`). With `η² = -1`, the `Z''` constant
from the expansion, `-3(1 + η⁻¹)/(2β₀³)`, differs from the force constant `-(1 - η⁻³)/β₀³`. -/
theorem attached_half_exponent {η β₀ : K} (hη : η ^ 2 = -1) (hβ : β₀ ≠ 0)
    (h : -3 * (1 + η⁻¹) / (2 * β₀ ^ 3) = -(1 - η⁻¹ ^ 3) / β₀ ^ 3) : False := by
  have hη0 : η ≠ 0 := by rintro rfl; norm_num at hη
  have hinv : η⁻¹ = -η := by field_simp; linear_combination hη
  rw [hinv] at h
  have hb3 : β₀ ^ 3 ≠ 0 := pow_ne_zero 3 hβ
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hb3) hb3] at h
  have : (η - 1) * β₀ ^ 3 = 0 := by linear_combination h - 2 * η * β₀ ^ 3 * hη
  rcases mul_eq_zero.mp this with h1 | h1
  · have : η = 1 := by linear_combination h1
    rw [this] at hη; norm_num at hη
  · exact hb3 h1

/-- **End maxima at `δ = 0`** (4.14). `p'' = -2pF`, `k'' = 2kF`, `k = -p` (so `k'' = -p''`) and `F ≠ 0`
force `p = 0`. -/
theorem path_end_maxima_delta_zero {p k p₂ k₂ F : K} (hF : F ≠ 0) (hp : p₂ = -2 * p * F)
    (hk : k₂ = 2 * k * F) (hkp : k = -p) (hk₂ : k₂ = -p₂) : p = 0 := by
  have : (4 : K) * F * p = 0 := by linear_combination hk - hk₂ + 2 * F * hkp + hp
  simpa [hF] using this

end Leading

end DimTwoTan
end Saari.EqualMass
