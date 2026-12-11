import SaariVerification.FiniteTriangleGoldenScalePower8Residue0
import SaariVerification.FiniteTriangleGoldenScalePower8Residue1
import SaariVerification.FiniteTriangleGoldenScalePower8Residue2
import SaariVerification.FiniteTriangleGoldenScalePower8Residue3
import SaariVerification.FiniteTriangleGoldenScalePower8Residue4
import SaariVerification.FiniteTriangleGoldenScalePower8Residue5
import SaariVerification.FiniteTriangleGoldenScalePower8Residue6
import SaariVerification.FiniteTriangleGoldenScalePower8Residue7
import SaariVerification.FiniteTriangleGoldenScalePower8Residue8
import SaariVerification.FiniteTriangleGoldenScalePower8Residue9
import SaariVerification.FiniteTriangleGoldenScalePower8Residue10
import SaariVerification.FiniteTriangleGoldenScalePower8Residue11
import SaariVerification.FiniteTriangleGoldenScalePower8Residue12
import SaariVerification.FiniteTriangleGoldenScalePower8Residue13
import SaariVerification.FiniteTriangleGoldenScalePower8Residue14
import SaariVerification.FiniteTriangleGoldenScalePower8Residue15
import SaariVerification.FiniteTriangleGoldenScalePower8Residue16
import SaariVerification.FiniteTriangleGoldenScalePower8Residue17
import SaariVerification.FiniteTriangleGoldenScalePower8Residue18
import SaariVerification.FiniteTriangleGoldenScalePower8Residue19
import SaariVerification.FiniteTriangleGoldenScalePower8Residue20
import SaariVerification.FiniteTriangleGoldenScalePower8Residue21
import SaariVerification.FiniteTriangleGoldenScalePower8Residue22
import SaariVerification.FiniteTriangleGoldenScalePower8Residue23
import SaariVerification.FiniteTriangleGoldenScalePower8Residue24
import SaariVerification.FiniteTriangleGoldenScalePower8Residue25
import SaariVerification.FiniteTriangleGoldenScalePower8Residue26
import SaariVerification.FiniteTriangleGoldenScalePower8Residue27

namespace SaariVerification.FiniteTriangleGoldenScalePower8Residue

open Polynomial

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000

private def residues : Finset (ZMod 89) := {5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32}

private theorem left_length : left.flatten.length ≤ 3584 := by
  rw [List.length_flatten]
  decide +kernel

private theorem output_length : output.flatten.length ≤ 6912 := by
  rw [List.length_flatten]
  decide +kernel

theorem power_eight_product :
    polynomialOfCoefficients left.flatten * polynomialOfCoefficients left.flatten = polynomialOfCoefficients output.flatten := by
  have hLeft := natDegree_polynomialOfCoefficients_le left.flatten 3583 left_length
  have hOutput := natDegree_polynomialOfCoefficients_le output.flatten 6911 output_length
  apply polynomial_eq_of_power_residue_divisibility _ _ 256 7167 residues (by decide) (by decide +kernel)
    (natDegree_mul_le.trans ((Nat.add_le_add hLeft hLeft).trans (by decide))) (hOutput.trans (by decide))
  intro a ha
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Case0.residue_product
  · exact Case1.residue_product
  · exact Case2.residue_product
  · exact Case3.residue_product
  · exact Case4.residue_product
  · exact Case5.residue_product
  · exact Case6.residue_product
  · exact Case7.residue_product
  · exact Case8.residue_product
  · exact Case9.residue_product
  · exact Case10.residue_product
  · exact Case11.residue_product
  · exact Case12.residue_product
  · exact Case13.residue_product
  · exact Case14.residue_product
  · exact Case15.residue_product
  · exact Case16.residue_product
  · exact Case17.residue_product
  · exact Case18.residue_product
  · exact Case19.residue_product
  · exact Case20.residue_product
  · exact Case21.residue_product
  · exact Case22.residue_product
  · exact Case23.residue_product
  · exact Case24.residue_product
  · exact Case25.residue_product
  · exact Case26.residue_product
  · exact Case27.residue_product

end SaariVerification.FiniteTriangleGoldenScalePower8Residue
