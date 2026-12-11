import SaariVerification.RectangleZeroPCriticalNorm
import SaariVerification.FinitePolynomialIrreducibility
import SaariVerification.PolynomialModularListReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

noncomputable section

open Polynomial RectangleCertificates CoefficientList
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private abbrev F := ZMod 11
private abbrev P := polynomialOfCoefficients (R := F)
private abbrev addList := CoefficientList.add (A := F) (· + ·)
private abbrev mulList := CoefficientList.mul (A := F) (· + ·) (· * ·) 0

private def h : List F := [10, 3, 5, 0, 2, 8, 2, 2, 9, 3, 4, 9, 1]
private def z : List F := [0, 1]
private def negZ : List F := [0, -1]

private abbrev H := P h
private abbrev mk := AdjoinRoot.mk H
private abbrev root := AdjoinRoot.root H

private theorem pow_eq_expand (f : F[X]) : f ^ 11 = expand F 11 f := by
  have hf : frobenius F 11 = RingHom.id F := by
    ext c
    exact ZMod.pow_card c
  simpa only [hf, Polynomial.map_id] using (expand_char (p := 11) f).symm

private theorem step (r q s : List F)
    (hEq : trim 0 (addList (mulList h q) s) = trim 0 (zeroSpacedCoefficients 10 r)) :
    (mk (P r)) ^ 11 = mk (P s) := by
  have hp := congrArg P hEq
  simp only [polynomialOfCoefficients_listTrim, polynomialOfCoefficients_listAdd,
    polynomialOfCoefficients_listMul, polynomialOfCoefficients_zeroSpaced] at hp
  change P h * P q + P s = expand F 11 (P r) at hp
  rw [← pow_eq_expand] at hp
  have he := congrArg mk hp
  simpa only [map_add, map_mul, map_pow, AdjoinRoot.mk_self, zero_mul, zero_add] using he.symm

private theorem inv (r a b : List F)
    (hEq : trim 0 (addList (mulList a (addList r negZ)) (mulList h b)) = [1]) :
    IsUnit (mk (P r) - root) := by
  have hp := congrArg P hEq
  simp only [polynomialOfCoefficients_listTrim, polynomialOfCoefficients_listAdd,
    polynomialOfCoefficients_listMul] at hp
  have hn : P negZ = -X := by simp [negZ, polynomialOfCoefficients]
  have hOne : P [1] = 1 := by simp [polynomialOfCoefficients]
  change P a * (P r + P negZ) + H * P b = P [1] at hp
  rw [hn, hOne] at hp
  have he := congrArg mk hp
  simp only [map_add, map_mul, map_neg, map_one, AdjoinRoot.mk_self, zero_mul, add_zero] at he
  exact isUnit_iff_exists_inv.mpr ⟨mk (P a), by
    rw [mul_comm, sub_eq_add_neg]
    exact he⟩

private def r1 : List F := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def q1 : List F := []
private def a1 : List F := [10, 6, 10, 7, 3, 3, 9, 2, 0, 2, 0, 7]
private def b1 : List F := [10, 9, 5, 6, 1, 7, 4, 7, 9, 8, 4]
private theorem step1 : (mk (P z)) ^ 11 = mk (P r1) :=
  step z q1 r1 (by decide +kernel)
private theorem inv1 : IsUnit (mk (P r1) - root) :=
  inv r1 a1 b1 (by decide +kernel)

private def r2 : List F := [10, 4, 0, 3, 8, 6, 9, 4, 3, 8, 10, 2]
private def q2 : List F := [10, 1, 9, 2, 2, 5, 3, 4, 6, 1, 1, 8, 3, 1, 4, 8, 1, 8, 10, 10, 6, 0, 3, 8, 8, 10, 5, 0, 0, 9, 3, 0, 5, 7, 9, 8, 1, 8, 7, 9, 1, 0, 6, 7, 6, 2, 9, 10, 6, 3, 3, 0, 9, 6, 8, 7, 4, 8, 10, 10, 1, 0, 9, 2, 2, 1, 1, 6, 7, 1, 10, 4, 2, 4, 2, 2, 5, 9, 1, 10, 5, 5, 3, 9, 7, 0, 0, 7, 2, 8, 10, 10, 6, 5, 6, 1, 9, 5, 10, 7, 9, 7, 9, 9, 5, 7, 0, 0, 2, 1]
private def a2 : List F := [2, 5, 9, 4, 3, 7, 5, 6, 9, 10, 3, 7]
private def b2 : List F := [8, 3, 0, 0, 1, 0, 6, 10, 6, 6, 8]
private theorem step2 : (mk (P r1)) ^ 11 = mk (P r2) :=
  step r1 q2 r2 (by decide +kernel)
private theorem inv2 : IsUnit (mk (P r2) - root) :=
  inv r2 a2 b2 (by decide +kernel)

private def r3 : List F := [7, 2, 5, 10, 4, 9, 1, 7, 1, 10, 9, 2]
private def q3 : List F := [8, 4, 2, 3, 6, 4, 7, 6, 9, 6, 0, 6, 1, 0, 2, 9, 4, 7, 9, 10, 7, 7, 1, 1, 8, 2, 9, 1, 9, 8, 3, 3, 1, 9, 9, 0, 8, 6, 8, 10, 2, 6, 8, 10, 1, 10, 1, 0, 4, 1, 4, 4, 2, 9, 4, 9, 4, 4, 4, 5, 2, 6, 7, 7, 3, 10, 8, 3, 6, 5, 2, 5, 9, 9, 10, 6, 9, 6, 0, 0, 6, 10, 8, 2, 2, 2, 0, 1, 8, 7, 2, 0, 3, 5, 5, 2, 7, 8, 8, 3, 7, 3, 7, 7, 10, 3, 0, 0, 4, 2]
private def a3 : List F := [2, 2, 7, 3, 2, 2, 3, 3, 5, 10, 5, 2]
private def b3 : List F := [2, 0, 5, 7, 9, 7, 4, 8, 2, 8, 7]
private theorem step3 : (mk (P r2)) ^ 11 = mk (P r3) :=
  step r2 q3 r3 (by decide +kernel)
private theorem inv3 : IsUnit (mk (P r3) - root) :=
  inv r3 a3 b3 (by decide +kernel)

private def r4 : List F := [10, 2, 2, 3, 5, 5, 9, 2, 0, 5, 1, 6]
private def q4 : List F := [3, 0, 6, 10, 5, 6, 4, 8, 8, 8, 8, 9, 5, 8, 1, 1, 7, 0, 3, 9, 2, 6, 0, 8, 0, 2, 9, 3, 7, 3, 6, 7, 4, 3, 2, 8, 0, 5, 5, 3, 3, 2, 1, 4, 5, 1, 5, 6, 5, 10, 7, 3, 9, 10, 10, 10, 0, 7, 9, 9, 9, 9, 4, 9, 8, 2, 0, 0, 2, 2, 2, 2, 9, 4, 6, 1, 9, 7, 10, 4, 3, 0, 2, 10, 1, 4, 10, 4, 1, 9, 6, 2, 5, 0, 9, 2, 7, 6, 7, 3, 7, 3, 7, 7, 10, 3, 0, 0, 4, 2]
private def a4 : List F := [2, 3, 9, 1, 1, 5, 9, 4, 5, 1, 5]
private def b4 : List F := [8, 1, 8, 5, 9, 3, 8, 10, 6, 3]
private theorem step4 : (mk (P r3)) ^ 11 = mk (P r4) :=
  step r3 q4 r4 (by decide +kernel)
private theorem inv4 : IsUnit (mk (P r4) - root) :=
  inv r4 a4 b4 (by decide +kernel)

private def r5 : List F := [7, 10, 7, 0, 0, 9, 4, 0, 2, 7, 3, 7]
private def q5 : List F := [8, 1, 6, 1, 5, 7, 9, 9, 2, 5, 5, 9, 7, 1, 5, 10, 2, 9, 3, 9, 9, 10, 7, 8, 4, 0, 10, 8, 9, 10, 2, 9, 7, 0, 8, 0, 2, 4, 5, 10, 8, 1, 8, 10, 5, 0, 4, 0, 2, 6, 4, 9, 7, 10, 4, 3, 9, 9, 5, 3, 2, 6, 5, 3, 7, 4, 3, 0, 3, 6, 7, 8, 7, 3, 2, 4, 10, 3, 4, 6, 8, 4, 4, 7, 10, 9, 4, 2, 8, 2, 1, 3, 1, 2, 10, 6, 10, 10, 6, 9, 10, 9, 10, 10, 8, 9, 0, 0, 1, 6]
private def a5 : List F := [3, 5, 10, 5, 9, 1, 2, 7, 9, 9, 4, 8]
private def b5 : List F := [9, 1, 8, 2, 0, 3, 7, 0, 7, 1, 10]
private theorem step5 : (mk (P r4)) ^ 11 = mk (P r5) :=
  step r4 q5 r5 (by decide +kernel)
private theorem inv5 : IsUnit (mk (P r5) - root) :=
  inv r5 a5 b5 (by decide +kernel)

private def r6 : List F := [2, 7, 1, 9, 1, 3, 5, 7, 9, 2, 10, 5]
private def q6 : List F := [6, 3, 7, 1, 7, 6, 9, 8, 9, 0, 2, 2, 2, 3, 2, 4, 6, 5, 7, 6, 5, 9, 9, 5, 3, 9, 8, 2, 6, 0, 4, 10, 1, 2, 2, 3, 10, 5, 6, 9, 5, 4, 6, 7, 6, 7, 8, 10, 1, 1, 4, 3, 6, 4, 2, 9, 3, 2, 7, 4, 6, 4, 5, 5, 8, 3, 7, 9, 9, 0, 2, 5, 9, 1, 0, 9, 7, 8, 6, 6, 7, 6, 5, 9, 8, 5, 7, 9, 2, 6, 3, 9, 3, 6, 8, 7, 8, 8, 7, 5, 8, 5, 8, 8, 2, 5, 0, 0, 3, 7]
private def a6 : List F := [2, 2, 1, 7, 4, 7, 1, 2, 1, 10, 1]
private def b6 : List F := [3, 3, 7, 10, 10, 7, 1, 4, 7, 6]
private theorem step6 : (mk (P r5)) ^ 11 = mk (P r6) :=
  step r5 q6 r6 (by decide +kernel)
private theorem inv6 : IsUnit (mk (P r6) - root) :=
  inv r6 a6 b6 (by decide +kernel)

private theorem X_eq : P z = X := by simp [z, polynomialOfCoefficients]

private theorem hMonic : H.Monic := by
  unfold Polynomial.Monic
  exact leadingCoeff_polynomialOfCoefficients_append (h.take 12) (by decide : (1 : F) ≠ 0)

private theorem hDegree : H.natDegree = 12 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_polynomialOfCoefficients_le h 12 (by decide)
  · rw [coeff_polynomialOfCoefficients]
    decide

private theorem hIrreducible : Irreducible H := by
  apply irreducible_of_frobenius_quotient_units H hMonic (by rw [hDegree]; decide)
  intro k hk hk'
  rw [hDegree] at hk'
  have h1 : root ^ (11 ^ 1 : ℕ) = mk (P r1) := by simpa only [X_eq, pow_one] using step1
  have h2 : root ^ (11 ^ 2 : ℕ) = mk (P r2) := by
    calc
      _ = (root ^ (11 ^ 1 : ℕ)) ^ 11 := pow_mul root _ _
      _ = _ := by rw [h1, step2]
  have h3 : root ^ (11 ^ 3 : ℕ) = mk (P r3) := by
    calc
      _ = (root ^ (11 ^ 2 : ℕ)) ^ 11 := pow_mul root _ _
      _ = _ := by rw [h2, step3]
  have h4 : root ^ (11 ^ 4 : ℕ) = mk (P r4) := by
    calc
      _ = (root ^ (11 ^ 3 : ℕ)) ^ 11 := pow_mul root _ _
      _ = _ := by rw [h3, step4]
  have h5 : root ^ (11 ^ 5 : ℕ) = mk (P r5) := by
    calc
      _ = (root ^ (11 ^ 4 : ℕ)) ^ 11 := pow_mul root _ _
      _ = _ := by rw [h4, step5]
  have h6 : root ^ (11 ^ 6 : ℕ) = mk (P r6) := by
    calc
      _ = (root ^ (11 ^ 5 : ℕ)) ^ 11 := pow_mul root _ _
      _ = _ := by rw [h5, step6]
  interval_cases k
  · rw [h1]; exact inv1
  · rw [h2]; exact inv2
  · rw [h3]; exact inv3
  · rw [h4]; exact inv4
  · rw [h5]; exact inv5
  · rw [h6]; exact inv6

/-- The degree-twelve critical parameter remains irreducible modulo 11. -/
theorem zeroPCriticalParameter_mod11_irreducible :
    Irreducible (zeroPCriticalParameter.map (Int.castRingHom F)) := by
  have he : zeroPCriticalParameter.map (Int.castRingHom F) = C (3 : F) * H := by
    have h3 : P [3] = C 3 := by simp [polynomialOfCoefficients]
    rw [zeroPCriticalParameter, map_polynomialOfCoefficients, ← h3, ← polynomialOfCoefficients_listMul]
    congr 1
  rw [he]
  exact (associated_unit_mul_left H (C 3) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide)))).symm.irreducible hIrreducible

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
