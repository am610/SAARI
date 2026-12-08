import SaariVerification.FiniteTriangleIndependentIntegerGrid
import SaariVerification.FiniteTriangleArchiveIntegerSpecialization
import SaariVerification.DenseShortCoefficients

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open PhysicalJetGrid
noncomputable section

private def shortShape (zs : List ℤ) : A :=
  if zs.length ≤ 12 then DenseMonicQuotient.ofFn (h := relation) fun i => (zs.getD i.val 0 : ℚ)
  else intShape zs

private theorem shortShape_eq (zs : List ℤ) :
    shortShape zs = evaluateCoefficients (Int.castRingHom A) root zs := by
  unfold shortShape
  split
  · rename_i h
    exact DenseMonicQuotient.ofFn_short_ints zs h
  · exact intShape_eq zs

def compactRhs (i : Fin 4) (s t : Fin 7) : Frac :=
  let h : ℤ := s.val+1
  let w : ℤ := t.val
  liftSlope (baseRat ((s.val : ℚ)+1)^(i.val%2) * hornerCoefficients qVar
    ((IntegerArchive.specialize i h w).map fun zs => liftShape (shortShape zs)))

theorem compactRhs_eq (i : Fin 4) (s t : Fin 7) : compactRhs i s t = rhs i s t := by
  unfold compactRhs rhs
  apply congrArg liftSlope
  apply congrArg (fun v => baseRat ((s.val : ℚ)+1)^(i.val%2) * v)
  rw [archiveWith_eq true i (liftShape root) qVar _ _ _ _ _ _
    (fun zs => (congrArg liftShape (intShape_eq zs)).trans (map_intHorner liftShape root zs))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  have es (zs : List ℤ) : liftShape (shortShape zs) = evaluateCoefficients (Int.castRingHom B) (liftShape root) zs :=
    (congrArg liftShape (shortShape_eq zs)).trans (map_intHorner liftShape root zs)
  simp only [es]
  have eh : baseRat ((s.val : ℚ)+1) = ((s.val+1 : ℤ) : B) := by
    simp only [map_add,map_natCast,map_one,Int.cast_add,Int.cast_natCast,Int.cast_one]
  have ew : baseRat (t.val : ℚ) = ((t.val : ℤ) : B) := by
    simp only [map_natCast,Int.cast_natCast]
  rw [eh,ew]
  exact IntegerArchive.eval_specialize i (liftShape root) qVar _ _

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
