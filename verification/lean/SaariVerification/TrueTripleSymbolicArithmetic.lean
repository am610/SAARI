import SaariVerification.TrueTripleSymbolicVariables

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

noncomputable section

noncomputable def seed (signs : Fin 3 → ℤ) : CartesianSeed Ring :=
  ⟨omega, imaginary, x, y, spin, p, q, fun i => rational (signs i : ℚ)⟩

noncomputable def inertia (signs : Fin 3 → ℤ) (n : ℕ) : Ring := CartesianSeed.replayInertia (R := Ring) rational (seed signs) n

noncomputable def uniformSecondMode (signs : Fin 3 → ℤ) : Ring :=
  ((3 - root) * rational (1 / 12)) * (rational (3 / 4) * spin ^ 2 - rational (2 * (signs 0 : ℚ) / 9))

noncomputable def zeroSecondSeed (signs : Fin 3 → ℤ) : CartesianSeed Ring :=
  { seed signs with alongSecond := 0 }

noncomputable def zeroFirstSolvedSeed (signs : Fin 3 → ℤ) : CartesianSeed Ring :=
  { seed signs with alongFirst := 0, alongSecond := uniformSecondMode signs }

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic
