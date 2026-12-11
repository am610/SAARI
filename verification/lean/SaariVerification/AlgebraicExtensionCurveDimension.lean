import SaariVerification.AlgebraicDifferentialExtensions

namespace SaariVerification

open AlgebraicIndependent

universe u

/-- Enlarging the ambient field algebraically and then recomputing its
    differential constants preserves an upper bound of one on the
    transcendence degree over those constants. -/
theorem derivation_constants_trdeg_le_one_of_algebraic_extension {k F L : Type u}
    [CommRing k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [Algebra.IsAlgebraic F L]
    (D : Derivation k F F) (E : Derivation k L L)
    (he : ∀ a, E (algebraMap F L a) = algebraMap F L (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1) :
    Algebra.trdeg (derivationConstantSubfield E) L ≤ 1 := by
  let C := derivationConstantSubfield D
  let K := derivationConstantSubfield E
  let f : C →+* L := (algebraMap F L).comp C.subtype
  let j : C →+* K := f.codRestrict K (by
    intro a
    change E (algebraMap F L (a : F)) = 0
    rw [he, show D (a : F) = 0 from a.property, map_zero])
  letI : Algebra C L := f.toAlgebra
  letI : Algebra C K := j.toAlgebra
  letI : @IsScalarTower C F L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : @IsScalarTower C K L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hAlg : Algebra.trdeg F L = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have hSame : Algebra.trdeg C L = Algebra.trdeg C F := by
    rw [← trdeg_add_eq C F (A := L), hAlg, add_zero]
  calc
    Algebra.trdeg K L ≤ Algebra.trdeg C K + Algebra.trdeg K L := le_add_self
    _ = Algebra.trdeg C L := trdeg_add_eq C K (A := L)
    _ = Algebra.trdeg C F := hSame
    _ ≤ 1 := hDim

end SaariVerification
