import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import SaariVerification.PolynomialSylvesterUnit

namespace SaariVerification

open Polynomial

private theorem finite_irreducible_dvd_frobenius {p : ℕ} [Fact p.Prime]
    (g : (ZMod p)[X]) (hg : Irreducible g) :
    g ∣ X ^ (p ^ g.natDegree) - X := by
  classical
  letI : Fact (Irreducible g) := ⟨hg⟩
  let B := AdjoinRoot.powerBasis hg.ne_zero
  letI : Module.Finite (ZMod p) (AdjoinRoot g) := B.finite
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv (Fin B.dim → ZMod p) B.basis.equivFun.toEquiv.symm
  have hDim : Module.finrank (ZMod p) (AdjoinRoot g) = g.natDegree := B.finrank
  have hCard : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hDim]
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow]
  simpa only [hCard, sub_self] using congrArg (fun y => y - AdjoinRoot.root g)
    (FiniteField.pow_card (AdjoinRoot.root g))

/-- In a finite prime field it suffices to rule out each possible
small-degree irreducible factor by a coprimality check. -/
theorem irreducible_of_frobenius_coprime {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)[X]) (hMonic : H.Monic) (hPos : 0 < H.natDegree)
    (hCoprime : ∀ k, 0 < k → k ≤ H.natDegree / 2 → IsCoprime H (X ^ (p ^ k) - X)) :
    Irreducible H := by
  have hNe : H ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hPos
    omega
  apply (hMonic.irreducible_iff_lt_natDegree_lt hNe).mpr
  intro q _ hq hDvd
  obtain ⟨hq₀, hq₁⟩ := Finset.mem_Ioc.mp hq
  obtain ⟨g, hg, hgDvd⟩ := exists_irreducible_of_natDegree_pos hq₀
  have hSmall := (natDegree_le_of_dvd hgDvd (ne_zero_of_natDegree_gt hq₀)).trans hq₁
  exact hg.not_isUnit ((hCoprime g.natDegree hg.natDegree_pos hSmall).isUnit_of_dvd'
    (hgDvd.trans hDvd) (finite_irreducible_dvd_frobenius g hg))

/-- A unit test performed in the quotient converts to the corresponding
Frobenius coprimality criterion. -/
theorem irreducible_of_frobenius_quotient_units {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)[X]) (hMonic : H.Monic) (hPos : 0 < H.natDegree)
    (hUnits : ∀ k, 0 < k → k ≤ H.natDegree / 2 →
      IsUnit (AdjoinRoot.root H ^ (p ^ k) - AdjoinRoot.root H)) :
    Irreducible H := by
  apply irreducible_of_frobenius_coprime H hMonic hPos
  intro k hk hk'
  apply isCoprime_of_adjoinRoot_isUnit
  simpa only [map_sub, map_pow] using hUnits k hk hk'

end SaariVerification
