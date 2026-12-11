import Saari.EqualMassDimThree.RuppertDefs

/-!
# Equal-Mass `d = 3`: Pure-`Nat` Shifted Row-Packing Certificates 1 & 2 (`0 sorry`)
-/

set_option maxRecDepth 16384

namespace Saari.EqualMass

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b0_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 0 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b1_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 28 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b2_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 56 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b3_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 84 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b4_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 112 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b5_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 140 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b6_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 168 28 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k0_mul_n0_b7_cert :
    checkCombZeroBlock k0PackBase 131072 396 9 196 23 41 n0ShiftNat k0PosAt k0NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma k1_mul_n1_zero_cert :
    checkCombZeroBlock k1PackBase 1024 396 9 0 219 94 n1ShiftNat k1PosAt k1NegAt = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma c8_n1_idxB_cert : checkC8OnN1IdxB = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma c8_k1_n0_cert : checkC8OnK1N0 = true := by decide +kernel

end Saari.EqualMass
