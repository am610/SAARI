import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 55. -/
def independent55 : TriangleModularCertificate 389 where
  data := ⟨![51, 52, 286], ![130, 131, 128], ![1, 55, 333], ![269, 337, 1], 336, 319, 22, 50, 385⟩
  jetTwo := [[267, 69, 191, 304], [0, 12, 0], [208, 380]]
  jetFour := [[120, 0, 178, 341, 180, 179], [266, 329, 102, 132, 0], [146, 114, 103, 290], [39, 211, 0], [191, 164]]
  jetSix := [[180, 129, 41, 48, 372, 62, 70, 263], [344, 0, 222, 269, 307, 353, 0], [235, 277, 372, 383, 323, 27], [0, 374, 352, 216, 0], [232, 23, 383, 308], [23, 239, 0], [101, 232]]
  resultantFour := [6, 363, 114, 315, 288, 275, 265, 281, 108, 18, 191, 211, 38, 67, 64]
  resultantSix := [210, 180, 203, 346, 141, 343, 27, 337, 109, 230, 228, 59, 296, 131, 194, 94, 154, 5, 44, 259, 74]
  bezoutFour := [126, 276, 197, 229, 262, 21, 72, 180, 46, 36, 96, 13, 22, 112, 385, 173, 255, 43, 181, 294]
  bezoutSix := [265, 114, 375, 0, 103, 350, 194, 5, 177, 105, 289, 89, 299, 345]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent55_verified : independent55.Verified := by
  constructor
  · change TriangleModularCertificate.CoefficientBounds _
    unfold TriangleModularCertificate.CoefficientBounds
    decide +kernel
  · unfold TriangleExteriorPolynomialData.PotentialGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.PotentialGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.PotentialGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.ResultantGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.ResultantGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleModularCertificate.BezoutCheck
    decide +kernel

end SaariVerification.TriangleModularCertificates
