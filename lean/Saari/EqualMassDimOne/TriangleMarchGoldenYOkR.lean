import Saari.EqualMassDimOne.TriangleMarchGoldenYGlue

/-!
# Equal-Mass: the read-back check of the golden march program (`0 sorry`)

`okR_all`: the kernel check that the `196` relations of the march are the ones computed and tested
by the program `GoldenY.prog` (14 chunks of at most 14 relations).  Consequently
`golden_F_of_node_traces`: traces of the program at the `27` nodes give `F_2 = … = F_5 = 0` along
every golden-gauge jet.
This module was produced mechanically from data computed by external computer algebra; everything
in it is checked here by the kernel.
-/

-- sequential elaboration: one kernel check at a time, few threads
set_option Elab.async false

namespace Saari.EqualMass
namespace RP
namespace GoldenY

open NC FiniteInertialLaurentModel

def recsC (its : List (Item MAtom)) (z : List (ℕ × ℕ)) : List TRec := mkRecs dexp 13 intT its z

set_option maxHeartbeats 204800000 in
theorem okR0 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (marchItems.take 14)
    (recsC (marchItems.take 14) (zs.take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR1 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    ((marchItems.drop 14).take 14)
    (recsC ((marchItems.drop 14).take 14) ((zs.drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR2 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((marchItems.drop 14).drop 14).take 14)
    (recsC (((marchItems.drop 14).drop 14).take 14) (((zs.drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR3 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    ((((marchItems.drop 14).drop 14).drop 14).take 14)
    (recsC ((((marchItems.drop 14).drop 14).drop 14).take 14) ((((zs.drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR4 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((((marchItems.drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC (((((marchItems.drop 14).drop 14).drop 14).drop 14).take 14) (((((zs.drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR5 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    ((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC ((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR6 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC (((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR7 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    ((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC ((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR8 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC (((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR9 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    ((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC ((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR10 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC (((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR11 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    ((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC ((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR12 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)
    (recsC (((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14)) = true := by
  decide +kernel

set_option maxHeartbeats 204800000 in
theorem okR13 : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp
    (((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14)
    (recsC (((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) (((((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14)) = true := by
  decide +kernel

/-- The records of all tested relations. -/
def recsAll : List TRec :=
  recsC (marchItems.take 14) (zs.take 14) ++
      (recsC ((marchItems.drop 14).take 14) ((zs.drop 14).take 14) ++
      (recsC (((marchItems.drop 14).drop 14).take 14) (((zs.drop 14).drop 14).take 14) ++
      (recsC ((((marchItems.drop 14).drop 14).drop 14).take 14) ((((zs.drop 14).drop 14).drop 14).take 14) ++
      (recsC (((((marchItems.drop 14).drop 14).drop 14).drop 14).take 14) (((((zs.drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC ((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC (((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC ((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC (((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC ((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC (((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC ((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC (((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ++
      (recsC (((((((((((((marchItems.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) (((((((((((((zs.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14))))))))))))))

theorem okR_all : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp marchItems
    recsAll = true := by
  have h := recsOK_append _ _ _ _ _ _ _ _ _ _ okR0
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR1
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR2
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR3
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR4
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR5
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR6
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR7
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR8
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR9
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR10
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR11
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR12
    (okR13)))))))))))))
  simp only [List.take_append_drop] at h
  exact h

variable {K : Type*} [Field K] [CharZero K]

/-- **Golden profile, from traces of the program at the nodes.** -/
theorem golden_F_of_node_traces
    (hTr : ∀ nn ∈ nodes, ∀ x q : K, evL1 x Pl = 0 →
      ∃ kv : ℕ → K, Trace x q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv)
    (T : TriJet K) (α : K) (hα : α ^ 2 - α - 1 = 0) (hI : T.I = goldenInit α) :
    ∀ m, 2 ≤ m → m ≤ 5 →
      litVal α T.q T.h T.w (unpackLit (Elim.GoldenData.Fp.getD (m - 2) (0, []))) = 0 :=
  golden_F_of_traces okR_all hTr T α hα hI

end GoldenY
end RP
end Saari.EqualMass
