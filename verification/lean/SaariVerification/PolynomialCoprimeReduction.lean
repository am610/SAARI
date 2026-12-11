import SaariVerification.PolynomialSylvesterCoprime
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace SaariVerification

open Polynomial

/-- Coprimality in the residue field lifts to the characteristic-zero
coefficient field under the same degree hypotheses as the Sylvester
common-root exclusion. -/
theorem isCoprime_of_coprime_reduction_of_left_degree {R F K : Type*}
    [CommRing R] [Field F] [Field K] (red : R →+* F) (f : R →+* K)
    (hf : Function.Injective f) (p q : R[X]) (m n : ℕ)
    (hSize : 0 < m + n) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hpm : (p.map red).natDegree = m) (hp₀ : p.map red ≠ 0)
    (hPQ : IsCoprime (p.map red) (q.map red)) : IsCoprime (p.map f) (q.map f) := by
  classical
  let e := algebraMap K (AlgebraicClosure K)
  let g := e.comp f
  have hg : Function.Injective g := e.injective.comp hf
  rw [← Polynomial.isCoprime_map e, Polynomial.map_map, Polynomial.map_map]
  change IsCoprime (p.map g) (q.map g)
  by_contra h
  let d := EuclideanDomain.gcd (p.map g) (q.map g)
  have hd : d.degree ≠ 0 := by
    intro he
    apply h
    exact EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr (by simpa only [d] using he))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root d hd
  have hRootP : (p.map g).IsRoot x :=
    dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans
      (show d ∣ p.map g from EuclideanDomain.gcd_dvd_left _ _))
  have hRootQ : (q.map g).IsRoot x :=
    dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans
      (show d ∣ q.map g from EuclideanDomain.gcd_dvd_right _ _))
  apply no_common_root_of_coprime_reduction_of_left_degree red g hg p q m n hSize hp hq hpm hp₀ hPQ x
  · exact (eval_map g x).symm.trans hRootP
  · exact (eval_map g x).symm.trans hRootQ

end SaariVerification
