import Saari.EqualMassDimOne.TriangleElimMem

/-!
# Equal-Mass, dimension one: the packed resultant of a profile on single natural numbers

`VF_eq`: the packed `w`-resultant `Fast.VF` (twelve component lists, schoolbook products) is the
decoded value `VN` of the same formula evaluated modulo `P(2^s)` on one natural number.
-/

namespace Saari.EqualMass
namespace Elim
namespace Mem
open RP ElimDet Cert Fast Pk

/-- Parameters of the evaluation: slot width per resultant, size exponents of the leaves, an
exponent `w` with `(2 + pmax P)^d ≤ 2^w`. -/
structure MP where
  s : ℕ → ℕ
  o : ℕ → ℕ → ℕ
  w : ℕ

section EAops
variable {P : List ℤ} {L D H M s w : ℕ}

lemma EA.vz_add (a b : EA P L D H) : vz M s (a + b).z = vz M s a.z + vz M s b.z := vz_ladd _ _ _ _

lemma EA.vz_sub (a b : EA P L D H) : vz M s (a - b).z = vz M s a.z - vz M s b.z := vz_lsub _ _ _ _

lemma EA.vz_mul (hM : ((M : ℕ) : ℤ) = NZ P s) (hd : 1 ≤ P.length) (hD : 0 < D)
    (a b : EA P L D H) : vz M s (a * b).z = vz M s a.z * vz M s b.z :=
  vz_rmul hM hd _ _ (EA.length_z hd hD b)

lemma vz_resG2 (hM : ((M : ℕ) : ℤ) = NZ P s) (hd : 1 ≤ P.length) (hD : 0 < D)
    (two a b c b0 b1 b2 : EA P L D H) :
    vz M s (resG2 two a b c b0 b1 b2).z =
      resG2 (vz M s two.z) (vz M s a.z) (vz M s b.z) (vz M s c.z) (vz M s b0.z) (vz M s b1.z)
        (vz M s b2.z) := by
  simp only [resG2, EA.vz_mul hM hd hD, EA.vz_add, EA.vz_sub]

lemma vz_resG4 (hM : ((M : ℕ) : ℤ) = NZ P s) (hd : 1 ≤ P.length) (hD : 0 < D)
    (two a b c b0 b1 b2 b3 b4 : EA P L D H) :
    vz M s (resG4 two a b c b0 b1 b2 b3 b4).z =
      resG4 (vz M s two.z) (vz M s a.z) (vz M s b.z) (vz M s c.z) (vz M s b0.z) (vz M s b1.z)
        (vz M s b2.z) (vz M s b3.z) (vz M s b4.z) := by
  simp only [resG4, EA.vz_mul hM hd hD, EA.vz_add, EA.vz_sub]

lemma EA.good_add {a b : EA P L D H} {τa τb : TB w} (ha : Good P a.z τa) (hb : Good P b.z τb) :
    Good P (a + b).z (τa + τb) := ha.add hb

lemma EA.good_sub {a b : EA P L D H} {τa τb : TB w} (ha : Good P a.z τa) (hb : Good P b.z τb) :
    Good P (a - b).z (τa - τb) := ha.sub hb

lemma EA.good_mul (hd : 1 ≤ P.length) (hw : (2 + pmax P) ^ P.length ≤ ((2 ^ w : ℕ) : ℤ))
    {a b : EA P L D H} {τa τb : TB w} (ha : Good P a.z τa) (hb : Good P b.z τb) :
    Good P (a * b).z (τa * τb) := ha.mul hd hw hb

lemma good_resG2 (hd : 1 ≤ P.length) (hw : (2 + pmax P) ^ P.length ≤ ((2 ^ w : ℕ) : ℤ))
    {two a b c b0 b1 b2 : EA P L D H} {t2 ta tb tc t0 t1 u2 : TB w}
    (h2 : Good P two.z t2) (ha : Good P a.z ta) (hb : Good P b.z tb) (hc : Good P c.z tc)
    (h0 : Good P b0.z t0) (h1 : Good P b1.z t1) (hu2 : Good P b2.z u2) :
    Good P (resG2 two a b c b0 b1 b2).z (resG2 t2 ta tb tc t0 t1 u2) := by
  simp only [resG2]
  repeat' first
    | assumption
    | apply EA.good_add
    | apply EA.good_sub
    | apply EA.good_mul hd hw

lemma good_resG4 (hd : 1 ≤ P.length) (hw : (2 + pmax P) ^ P.length ≤ ((2 ^ w : ℕ) : ℤ))
    {two a b c b0 b1 b2 b3 b4 : EA P L D H} {t2 ta tb tc t0 t1 u2 t3 t4 : TB w}
    (h2 : Good P two.z t2) (ha : Good P a.z ta) (hb : Good P b.z tb) (hc : Good P c.z tc)
    (h0 : Good P b0.z t0) (h1 : Good P b1.z t1) (hu2 : Good P b2.z u2) (h3 : Good P b3.z t3)
    (h4 : Good P b4.z t4) :
    Good P (resG4 two a b c b0 b1 b2 b3 b4).z (resG4 t2 ta tb tc t0 t1 u2 t3 t4) := by
  simp only [resG4]
  repeat' first
    | assumption
    | apply EA.good_add
    | apply EA.good_sub
    | apply EA.good_mul hd hw

end EAops

section Defs
variable (Pr : Prof) (Y : FX) (Q : MP)

/-- The leaf `fS m i` modulo `M`. -/
def lf (j M m i : ℕ) : ℕ := leafN Pr.P (Q.s j) (Q.o m i) M (fsL Pr Y m i).z

/-- The `w`-resultant of `F_2` and `F_j` modulo `P(2^s)`. -/
def RN (j : ℕ) : ℕ :=
  let M := nN Pr.P (Q.s j)
  if j = 3 then
    resG2N M ((M * M) <<< 2) 2 (lf Pr Y Q j M 2 2) (lf Pr Y Q j M 2 1) (lf Pr Y Q j M 2 0)
      (lf Pr Y Q j M 3 0) (lf Pr Y Q j M 3 1) (lf Pr Y Q j M 3 2)
  else
    resG4N M ((M * M) <<< 2) ((M * M * M) <<< 2) 2 (lf Pr Y Q j M 2 2) (lf Pr Y Q j M 2 1) (lf Pr Y Q j M 2 0)
      (lf Pr Y Q j M j 0) (lf Pr Y Q j M j 1) (lf Pr Y Q j M j 2) (lf Pr Y Q j M j 3)
      (lf Pr Y Q j M j 4)

/-- The packed resultant, decoded. -/
def VN (j : ℕ) : List ℤ := dec Pr.P (Q.s j) (nN Pr.P (Q.s j)) (RN Pr Y Q j)

/-- Properties of a leaf. -/
def lt (m i : ℕ) : TB Q.w := ⟨Q.o m i, true, true⟩

/-- Properties of the constant `2`. -/
def tw : TB Q.w := ⟨1, false, false⟩

/-- Properties of the resultant. -/
def tR (j : ℕ) : TB Q.w :=
  if j = 3 then
    resG2 (tw Q) (lt Q 2 2) (lt Q 2 1) (lt Q 2 0) (lt Q 3 0) (lt Q 3 1) (lt Q 3 2)
  else
    resG4 (tw Q) (lt Q 2 2) (lt Q 2 1) (lt Q 2 0) (lt Q j 0) (lt Q j 1) (lt Q j 2) (lt Q j 3)
      (lt Q j 4)

/-- Kernel test of a leaf. -/
def leafM (j m i : ℕ) : Bool :=
  abOK (Q.o m i) (fsL Pr Y m i).z && Nat.beq (fsL Pr Y m i).z.length Pr.P.length &&
    Nat.ble (gsN (Q.s j) (fsL Pr Y m i).z.length <<< Q.o m i) (nN Pr.P (Q.s j))

/-- All conditions of `VF_eq`. -/
def vnOK (j : ℕ) : Bool :=
  nNok Pr.P (Q.s j) && decide (1 ≤ Pr.P.length) && decide (0 < Pr.D) &&
  decide ((2 + pmax Pr.P) ^ Pr.P.length ≤ ((2 ^ Q.w : ℕ) : ℤ)) &&
  decide ((slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z = [2]) &&
  leafM Pr Y Q j 2 0 && leafM Pr Y Q j 2 1 && leafM Pr Y Q j 2 2 &&
  (if j = 3 then leafM Pr Y Q j 3 0 && leafM Pr Y Q j 3 1 && leafM Pr Y Q j 3 2
    else leafM Pr Y Q j j 0 && leafM Pr Y Q j j 1 && leafM Pr Y Q j j 2 && leafM Pr Y Q j j 3 &&
      leafM Pr Y Q j j 4) &&
  (tR Q j).full && Nat.ble ((tR Q j).t + 2) (Q.s j)

end Defs

section Sound
variable {Pr : Prof} {Y : FX} {Q : MP}

lemma leafM_spec {j m i : ℕ} (hs : 0 < Q.s j) (hd : 1 ≤ Pr.P.length)
    (h : leafM Pr Y Q j m i = true) :
    Good Pr.P (fsL Pr Y m i).z (lt Q m i) ∧
      ((lf Pr Y Q j (nN Pr.P (Q.s j)) m i : ℕ) : ZMod (nN Pr.P (Q.s j))) =
        vz (nN Pr.P (Q.s j)) (Q.s j) (fsL Pr Y m i).z := by
  simp only [leafM, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2'⟩, h3⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2'
  have hab := abOK_AB h1
  exact ⟨⟨hab, fun _ => ne_nil_of_length_pos (by rw [h2]; exact hd), fun _ => h2, h2.le⟩,
    leafN_val hs hab h3⟩

lemma two_spec {M s : ℕ} (hd : 1 ≤ Pr.P.length)
    (h : (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z = [2]) :
    Good Pr.P (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z (tw Q) ∧
      (((2 : ℕ) : ℕ) : ZMod M) = vz M s (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z := by
  rw [h]
  refine ⟨⟨?_, fun h' => by simp [tw] at h', fun h' => by simp [tw] at h', by simpa using hd⟩, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    simp [tw]
  · simp [vz, lev]

/-- **The packed resultant is the decoded value of the evaluation on natural numbers**, and it has
full length. -/
theorem VF_spec {j : ℕ} (h : vnOK Pr Y Q j = true) :
    VF Pr Y j = VN Pr Y Q j ∧ (VF Pr Y j).length = Pr.P.length := by
  simp only [vnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hd⟩, hD⟩, hw⟩, h2⟩, a0⟩, a1⟩, a2⟩, hb⟩, hfull⟩, ht⟩ := h
  obtain ⟨hs, hM, hP⟩ := nN_eq hn
  have hM0 : 0 < nN Pr.P (Q.s j) := by
    have h0 : (0 : ℤ) < ((2 ^ Q.s j : ℕ) : ℤ) ^ Pr.P.length := by positivity
    have : (0 : ℤ) < ((nN Pr.P (Q.s j) : ℕ) : ℤ) := by rw [hM]; linarith
    exact_mod_cast this
  have hK0 : 0 < (nN Pr.P (Q.s j) * nN Pr.P (Q.s j)) <<< 2 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (Nat.mul_pos hM0 hM0) (by norm_num)
  have hK : (((nN Pr.P (Q.s j) * nN Pr.P (Q.s j)) <<< 2 : ℕ) : ZMod (nN Pr.P (Q.s j))) = 0 := by
    rw [Nat.shiftLeft_eq]; push_cast; simp
  have hK30 : 0 < (nN Pr.P (Q.s j) * nN Pr.P (Q.s j) * nN Pr.P (Q.s j)) <<< 2 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM0 hM0) hM0) (by norm_num)
  have hK3 : (((nN Pr.P (Q.s j) * nN Pr.P (Q.s j) * nN Pr.P (Q.s j)) <<< 2 : ℕ) :
      ZMod (nN Pr.P (Q.s j))) = 0 := by
    rw [Nat.shiftLeft_eq]; push_cast; simp
  obtain ⟨g2, v2⟩ := two_spec (Q := Q) (M := nN Pr.P (Q.s j)) (s := Q.s j) hd h2
  obtain ⟨ga0, va0⟩ := leafM_spec hs hd a0
  obtain ⟨ga1, va1⟩ := leafM_spec hs hd a1
  obtain ⟨ga2, va2⟩ := leafM_spec hs hd a2
  have ht' : (tR Q j).t + 2 ≤ Q.s j := Nat.le_of_ble_eq_true ht
  have key : ((RN Pr Y Q j : ℕ) : ZMod (nN Pr.P (Q.s j))) =
      vz (nN Pr.P (Q.s j)) (Q.s j) (VF Pr Y j) ∧ Good Pr.P (VF Pr Y j) (tR Q j) := by
    unfold RN VF resEA tR
    by_cases hj : j = 3
    · subst hj
      simp only [ite_true, Bool.and_eq_true] at hb ⊢
      obtain ⟨⟨b0, b1⟩, b2⟩ := hb
      obtain ⟨gb0, vb0⟩ := leafM_spec hs hd b0
      obtain ⟨gb1, vb1⟩ := leafM_spec hs hd b1
      obtain ⟨gb2, vb2⟩ := leafM_spec hs hd b2
      refine ⟨?_, good_resG2 hd hw g2 ga2 ga1 ga0 gb0 gb1 gb2⟩
      rw [cast_resG2N hK0 hK, vz_resG2 hM hd hD, v2, va0, va1, va2, vb0, vb1, vb2]
    · simp only [ite_eq_right hj, Bool.and_eq_true] at hb ⊢
      obtain ⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩ := hb
      obtain ⟨gb0, vb0⟩ := leafM_spec hs hd b0
      obtain ⟨gb1, vb1⟩ := leafM_spec hs hd b1
      obtain ⟨gb2, vb2⟩ := leafM_spec hs hd b2
      obtain ⟨gb3, vb3⟩ := leafM_spec hs hd b3
      obtain ⟨gb4, vb4⟩ := leafM_spec hs hd b4
      refine ⟨?_, good_resG4 hd hw g2 ga2 ga1 ga0 gb0 gb1 gb2 gb3 gb4⟩
      rw [cast_resG4N hM0 hK0 hK hK30 hK3, vz_resG4 hM hd hD, v2, va0, va1, va2, vb0, vb1, vb2, vb3, vb4]
  exact ⟨(dec_eq hs hM hP key.1 key.2.ab ht' (key.2.full hfull)).symm, key.2.full hfull⟩

theorem VF_eq {j : ℕ} (h : vnOK Pr Y Q j = true) : VF Pr Y j = VN Pr Y Q j := (VF_spec h).1

end Sound

end Mem
end Elim
end Saari.EqualMass
