import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior0ThirdForce
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior1ThirdForce
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior2ThirdForce

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

theorem thirdForce_checked (i : Fin 3) :
    thirdExteriorForce coefficients i = ![Edge0.force, Edge1.force, Edge2.force] i := by
  fin_cases i
  · exact Edge0.thirdForce_checked
  · exact Edge1.thirdForce_checked
  · exact Edge2.thirdForce_checked

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
