import Saari.EqualMassDimOne.TriangleGauge

/-!
# Equal-Mass: Gauge dilation of the potential offset (`0 sorry`)
-/

open scoped LaurentSeries

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K]

/-- The interior potential offset dilates by the scalar `z⁵ b⁴ = z⁻⁷` under the
gauge `X ↦ x⁻¹ bⁿ X`, `Y ↦ x z² bⁿ Y`, `zOf ↦ z⁻¹ zOf`, `b = (z⁻¹)³`. -/
theorem mOffset_dil (I I' : TriInit K) (X X' Y Y' : Fin 3 → ℕ → K) (x z b : K)
    (hx : x ≠ 0) (hz : z ≠ 0) (hb : b = (z⁻¹)^3)
    (hI : ∀ e, I'.zOf e = z⁻¹ * I.zOf e)
    (hX : ∀ i n, X' i n = triangleDilation x⁻¹ b (X i) n)
    (hY : ∀ i n, Y' i n = triangleDilation (x * z^2) b (Y i) n) (e : Fin 3) :
    mOffset I' X' Y' e = (z^5 * b^4) * mOffset I X Y e := by
  unfold mOffset
  simp only [hI, hX, hY, triangleDilation]
  subst hb
  field_simp

end FiniteInertialLaurentModel
end Saari.EqualMass
