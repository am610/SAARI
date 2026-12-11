import SaariVerification.FiniteTriangleIndependentBoundedSlope
import SaariVerification.FiniteTriangleIndependentShapeHorner

namespace SaariVerification.IndependentPhysicalShape.BoundedGrid

open PhysicalJetGrid
noncomputable section

def numerator (i : Fin 4) (s t : Fin 7) : B :=
  let h := coeff ((s.val : ℚ)+1)
  let w := coeff (t.val : ℚ)
  DenseMonicQuotient.scale (h^(i.val%2))
    (archiveWith true i (fun zs => liftShape (intShape zs))
      (DenseMonicQuotient.scale (BoundedSlopePolynomial.X radix))
      (DenseMonicQuotient.scale h) (DenseMonicQuotient.scale w))

private theorem constant_eq (r : ℚ) : liftShape (scalar r) = DenseMonicQuotient.C (coeff r) :=
  DenseMonicQuotient.map_C coeff (h := relation) (k := rel) (fun _ => rfl) r

theorem numerator_eq (i : Fin 4) (s t : Fin 7) :
    let h := DenseMonicQuotient.C (h := rel) (coeff ((s.val : ℚ)+1))
    let w := DenseMonicQuotient.C (h := rel) (coeff (t.val : ℚ))
    numerator i s t = h^(i.val%2) * archive true i (liftShape root) qVar h w := by
  dsimp only
  let h := coeff ((s.val : ℚ)+1)
  let w := coeff (t.val : ℚ)
  have hn := archiveWith_eq true i (liftShape root) qVar (DenseMonicQuotient.C h) (DenseMonicQuotient.C w)
    (fun zs => liftShape (intShape zs)) (DenseMonicQuotient.scale (BoundedSlopePolynomial.X radix))
    (DenseMonicQuotient.scale h) (DenseMonicQuotient.scale w)
    (fun zs => (congrArg liftShape (intShape_eq zs)).trans (map_intHorner liftShape root zs))
    (fun v => (DenseMonicQuotient.C_mul_eq_scale _ v).symm)
    (fun v => (DenseMonicQuotient.C_mul_eq_scale _ v).symm)
    (fun v => (DenseMonicQuotient.C_mul_eq_scale _ v).symm)
  unfold numerator
  rw [← DenseMonicQuotient.C_mul_eq_scale, hn, map_pow]

theorem rhs_fast (i : Fin 4) (s t : Fin 7) : rhs i s t = liftSlope (numerator i s t) := by
  let h := coeff ((s.val : ℚ)+1)
  let w := coeff (t.val : ℚ)
  have hp (r : ℚ) : liftSlope (DenseMonicQuotient.C (coeff r)) = rational r :=
    congrArg liftSlope (constant_eq r).symm
  rw [numerator_eq, map_mul, map_pow, map_archive]
  change _ = (liftSlope (DenseMonicQuotient.C h)) ^ _ * archive true i _ _ (liftSlope (DenseMonicQuotient.C h)) (liftSlope (DenseMonicQuotient.C w))
  rw [hp, hp]
  rfl

end
end SaariVerification.IndependentPhysicalShape.BoundedGrid
