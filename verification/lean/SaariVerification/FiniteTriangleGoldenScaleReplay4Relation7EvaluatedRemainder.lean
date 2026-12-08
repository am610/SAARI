import SaariVerification.FiniteTriangleGoldenScaleReplay4Data7
import SaariVerification.EvaluatedBivariateIdentity

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

noncomputable def relation7Remainder : EvaluatedBivariateIdentity 3 1000000000000 := .rows [[⟨[1], 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel⟩]]

end SaariVerification.FiniteTriangleGoldenScaleReplay4
