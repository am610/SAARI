import Saari.EqualMassDimThree.RectModBridge

open Polynomial
open scoped Polynomial

namespace Saari.EqualMass

/-- Recover the modular hypotheses of the split-prime theorem from the
existing integer-list Bézout checker. Keeping the polynomial identity in
the residue field lets it be used on each specialized profile. -/
theorem triangle_modular_bezout_of_check {p m : ℕ} [Fact p.Prime]
    {P_list Q_list S_list T_list : List ℤ} (hlen : P_list.length = m + 1)
    (hchk : checkModPBezout p P_list Q_list S_list T_list = true) :
    let red := Int.castRingHom (ZMod p)
    let F := (listToPolyInt P_list).map red
    let G := (listToPolyInt Q_list).map red
    F.natDegree = m ∧ F.coeff m ≠ 0 ∧ IsCoprime F G := by
  unfold checkModPBezout at hchk
  rw [hlen] at hchk
  dsimp only at hchk
  set pz : ℤ := (p : ℤ)
  by_cases hz : (P_list.getD m 0 % pz == 0) = true
  · rw [ite_eq_left hz] at hchk
    contradiction
  rw [ite_eq_right hz] at hchk
  have hcoeff : ((listToPolyInt P_list).map (Int.castRingHom (ZMod p))).coeff m ≠ 0 := by
    rw [coeff_map, coeff_listToPolyInt_eq_getD]
    intro h
    exact hz (beq_iff_eq.mpr (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)))
  have hbound : (listToPolyInt P_list).natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_listToPolyInt_eq_zero_of_ge P_list (by omega)
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hbound) hcoeff, hcoeff, ?_⟩
  set Pm := modPList pz P_list
  set Qm := modPList pz Q_list
  set L := max S_list.length T_list.length + 1
  set M : ℤ := (L : ℤ) * pz * pz + (L : ℤ) * pz * pz + 1
  set B : ℤ := Int.ofNat (2 ^ 38)
  set halfB : ℤ := Int.ofNat (2 ^ 37)
  set N : ℕ := max (S_list.length + Pm.length) (T_list.length + Qm.length) + 2
  set V : ℤ := evalListInt B S_list * evalListInt B Pm +
               evalListInt B T_list * evalListInt B Qm - 1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hpz0, bPm⟩, bQm⟩, bS⟩, bT⟩, hB⟩, ⟨qs, hqs⟩⟩
  have hM0 : 0 ≤ M := by
    dsimp only [M]; positivity
  obtain ⟨hev_q, hbnd_q⟩ := extractModPQuot_sound hM0 N V qs hqs
  let LHS : Polynomial ℤ :=
    listToPolyInt S_list * listToPolyInt Pm +
      listToPolyInt T_list * listToPolyInt Qm - 1
  have hdegS : PolyDegLt L (listToPolyInt S_list) :=
    polyDegLt_listToPolyInt S_list (by dsimp [L]; omega)
  have hdegT : PolyDegLt L (listToPolyInt T_list) :=
    polyDegLt_listToPolyInt T_list (by dsimp [L]; omega)
  have hbnd_LHS : PolyCoeffBound M LHS := by
    have h1 := polyCoeffBound_mul hdegS
      (polyCoeffBound_listToPolyInt hpz0 S_list bS)
      (polyCoeffBound_listToPolyInt hpz0 Pm bPm) hpz0 hpz0
    have h2 := polyCoeffBound_mul hdegT
      (polyCoeffBound_listToPolyInt hpz0 T_list bT)
      (polyCoeffBound_listToPolyInt hpz0 Qm bQm) hpz0 hpz0
    have h3 : PolyCoeffBound 1 (1 : Polynomial ℤ) := by
      simpa using polyCoeffBound_C (1 : ℤ)
    exact polyCoeffBound_sub (polyCoeffBound_add h1 h2) h3
  have hev_LHS : LHS.eval B = (Polynomial.C pz * listToPolyInt qs).eval B := by
    rw [hev_q]
    dsimp only [LHS, V]
    simp [eval_listToPolyInt]
  have hLHS_eq : LHS = Polynomial.C pz * listToPolyInt qs :=
    polyInt_eq_of_kronecker hM0 hM0 hB hbnd_LHS hbnd_q hev_LHS
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap0 := congrArg (Polynomial.map φ) hLHS_eq
  rw [map_C_natCast_mul_mod_p p] at hmap0
  dsimp only [LHS, φ] at hmap0
  rw [show Pm = modPList (p : ℤ) P_list from rfl,
      show Qm = modPList (p : ℤ) Q_list from rfl] at hmap0
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_one, map_listToPolyInt_modPList] at hmap0
  exact ⟨_, _, sub_eq_zero.mp hmap0⟩

end Saari.EqualMass
