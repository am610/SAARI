import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.SimpleRing.Basic

/-!
The reference-vertex Gram determinant and its complementary-pair expansion.
The edge order throughout is 12, 13, 14, 23, 24, 34.
-/
namespace SaariVerification

variable {R : Type*} [CommRing R]

/-- The determinant of twice the Gram matrix based at body 4. -/
def doubledGram (d12 d13 d14 d23 d24 d34 : R) : R :=
  let u := 2 * d14
  let v := 2 * d24
  let w := 2 * d34
  let p := d14 + d24 - d12
  let q := d14 + d34 - d13
  let r := d24 + d34 - d23
  u * v * w + 2 * p * q * r - u * r ^ 2 - v * q ^ 2 - w * p ^ 2

/-- Squared planar distance, with the bilinear convention over a general ring. -/
def squaredDistance (p q : R × R) : R := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem planarGram_zero (a b c d : R × R) :
    doubledGram (squaredDistance a b) (squaredDistance a c) (squaredDistance a d)
      (squaredDistance b c) (squaredDistance b d) (squaredDistance c d) = 0 := by
  let x₁ := a.1 - d.1
  let x₂ := b.1 - d.1
  let x₃ := c.1 - d.1
  let y₁ := a.2 - d.2
  let y₂ := b.2 - d.2
  let y₃ := c.2 - d.2
  have h₁₂ : squaredDistance a b = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    dsimp [squaredDistance, x₁, x₂, y₁, y₂]
    ring
  have h₁₃ : squaredDistance a c = (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2 := by
    dsimp [squaredDistance, x₁, x₃, y₁, y₃]
    ring
  have h₂₃ : squaredDistance b c = (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 := by
    dsimp [squaredDistance, x₂, x₃, y₂, y₃]
    ring
  rw [h₁₂, h₁₃, h₂₃]
  change doubledGram _ _ (x₁ ^ 2 + y₁ ^ 2) _ (x₂ ^ 2 + y₂ ^ 2) (x₃ ^ 2 + y₃ ^ 2) = 0
  unfold doubledGram
  ring

/-- The even part, expressed using squared differences as independent inputs. -/
def gramEven (x y z a₂ b₂ c₂ : R) : R :=
  -(x ^ 3 + y ^ 3 + z ^ 3) + x ^ 2 * (y + z) + y ^ 2 * (x + z) +
    z ^ 2 * (x + y) - 2 * x * y * z +
    (x - y - z) * a₂ + (y - x - z) * b₂ + (z - x - y) * c₂

/-- Here x, y, z are the half-sums and a, b, c the half-differences of
    complementary squared edges. In the ordinary Gram determinant the odd
    term is a*b*c, or 1/8 of the product of the full differences. -/
theorem gram_complementary (x y z a b c : R) :
    doubledGram (x + a) (y + b) (z + c) (z - c) (y - b) (x - a) =
      4 * gramEven x y z (a ^ 2) (b ^ 2) (c ^ 2) + 8 * a * b * c := by
  unfold doubledGram gramEven
  ring

/-- The squared difference of signed lengths whose product equals the
    sum times the inverse of the partial potential. -/
theorem pair_discriminant (r b k : R) (h : r * b = k * (r + b)) :
    (r - b) ^ 2 = (r + b) * (r + b - 4 * k) := by
  linear_combination -4 * h

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The rational expression from Gram parity in terms of the three pair sums
    and the inverse partial potentials. -/
def gramFromSums (x y z k₁ k₂ k₃ : K) : K :=
  gramEven ((x ^ 2 - 2 * k₁ * x) / 2) ((y ^ 2 - 2 * k₂ * y) / 2)
    ((z ^ 2 - 2 * k₃ * z) / 2) (x ^ 3 * (x - 4 * k₁) / 4)
    (y ^ 3 * (y - 4 * k₂) / 4) (z ^ 3 * (z - 4 * k₃) / 4)

/-- The complementary product relations and the planar Gram equation produce
    an explicit square using only pair sums and inverse partial potentials. -/
theorem gram_forces_square (r₁ r₂ r₃ b₁ b₂ b₃ k₁ k₂ k₃ : K)
    (h₁ : r₁ * b₁ = k₁ * (r₁ + b₁))
    (h₂ : r₂ * b₂ = k₂ * (r₂ + b₂))
    (h₃ : r₃ * b₃ = k₃ * (r₃ + b₃))
    (hg : doubledGram (r₁ ^ 2) (r₂ ^ 2) (r₃ ^ 2) (b₃ ^ 2) (b₂ ^ 2) (b₁ ^ 2) = 0) :
    let x := r₁ + b₁
    let y := r₂ + b₂
    let z := r₃ + b₃
    (4 * gramFromSums x y z k₁ k₂ k₃) ^ 2 =
      (x * y * z) ^ 2 * (x * (x - 4 * k₁) * (y * (y - 4 * k₂)) * (z * (z - 4 * k₃))) := by
  have hs (r b k : K) (h : r * b = k * (r + b)) :
      (r ^ 2 + b ^ 2) / 2 = ((r + b) ^ 2 - 2 * k * (r + b)) / 2 := by
    linear_combination -h
  have hd (r b k : K) (h : r * b = k * (r + b)) :
      ((r ^ 2 - b ^ 2) / 2) ^ 2 = (r + b) ^ 3 * (r + b - 4 * k) / 4 := by
    linear_combination (r + b) ^ 2 / 4 * pair_discriminant r b k h
  have hp := gram_complementary ((r₁ ^ 2 + b₁ ^ 2) / 2) ((r₂ ^ 2 + b₂ ^ 2) / 2)
    ((r₃ ^ 2 + b₃ ^ 2) / 2) ((r₁ ^ 2 - b₁ ^ 2) / 2) ((r₂ ^ 2 - b₂ ^ 2) / 2)
    ((r₃ ^ 2 - b₃ ^ 2) / 2)
  have hplus (r b : K) : (r ^ 2 + b ^ 2) / 2 + (r ^ 2 - b ^ 2) / 2 = r ^ 2 := by ring
  have hminus (r b : K) : (r ^ 2 + b ^ 2) / 2 - (r ^ 2 - b ^ 2) / 2 = b ^ 2 := by ring
  rw [hplus, hplus, hplus, hminus, hminus, hminus, hg] at hp
  simp only [hs _ _ _ h₁, hs _ _ _ h₂, hs _ _ _ h₃,
    hd _ _ _ h₁, hd _ _ _ h₂, hd _ _ _ h₃] at hp
  dsimp
  calc
    (4 * gramFromSums (r₁ + b₁) (r₂ + b₂) (r₃ + b₃) k₁ k₂ k₃) ^ 2 =
        (((r₁ ^ 2 - b₁ ^ 2) / 2) ^ 2 * ((r₂ ^ 2 - b₂ ^ 2) / 2) ^ 2 *
          ((r₃ ^ 2 - b₃ ^ 2) / 2) ^ 2) * 64 := by
      have he := congrArg (fun u : K => u ^ 2)
        (eq_sub_of_add_eq (Eq.symm hp))
      unfold gramFromSums
      linear_combination he
    _ = _ :=
      by rw [hd _ _ _ h₁, hd _ _ _ h₂, hd _ _ _ h₃]; ring

end Field

/-- If the pair sums lie in the base field, the Gram square root lies
    there as well, even when the individual signed lengths lie in an extension. -/
theorem gram_square_in_base {F K : Type*} [Field F] [Field K] [CharZero K]
    (f : F →+* K) (x y z k₁ k₂ k₃ : F) (r₁ r₂ r₃ b₁ b₂ b₃ : K)
    (hx : r₁ + b₁ = f x) (hy : r₂ + b₂ = f y) (hz : r₃ + b₃ = f z)
    (hxyz : x * y * z ≠ 0)
    (h₁ : r₁ * b₁ = f k₁ * (r₁ + b₁))
    (h₂ : r₂ * b₂ = f k₂ * (r₂ + b₂))
    (h₃ : r₃ * b₃ = f k₃ * (r₃ + b₃))
    (hg : doubledGram (r₁ ^ 2) (r₂ ^ 2) (r₃ ^ 2) (b₃ ^ 2) (b₂ ^ 2) (b₁ ^ 2) = 0) :
    IsSquare (x * (x - 4 * k₁) * (y * (y - 4 * k₂)) * (z * (z - 4 * k₃))) := by
  have he := gram_forces_square r₁ r₂ r₃ b₁ b₂ b₃ (f k₁) (f k₂) (f k₃) h₁ h₂ h₃ hg
  dsimp only at he
  rw [hx, hy, hz] at he
  have hbase : (4 * gramFromSums x y z k₁ k₂ k₃) ^ 2 =
      (x * y * z) ^ 2 * (x * (x - 4 * k₁) * (y * (y - 4 * k₂)) * (z * (z - 4 * k₃))) := by
    apply f.injective
    simpa only [gramFromSums, gramEven, map_mul, map_pow, map_div₀, map_add, map_sub,
      map_neg, map_ofNat] using he
  refine ⟨(4 * gramFromSums x y z k₁ k₂ k₃) / (x * y * z), ?_⟩
  rw [← sq, div_pow, eq_comm, div_eq_iff (pow_ne_zero _ hxyz), hbase, mul_comm]

end SaariVerification
