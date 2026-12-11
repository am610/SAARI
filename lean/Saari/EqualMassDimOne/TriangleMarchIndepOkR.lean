import Saari.EqualMassDimOne.TriangleMarchIndep

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass: the read-back check of the independent march program (`0 sorry`)

`okR_all`: the kernel check that the `196` relations of the march are the ones computed and tested
by the program `IndepMarch.prog` (three chunks).  Consequently
`indepFVanish_of_nodes : (∀ nn ∈ nodes, okN nn.1 nn.2 = true) → Elim.IndepFVanish K`.
-/

namespace Saari.EqualMass
namespace RP
namespace IndepMarch

open NC

def recsC (its : List (Item MAtom)) (z : List (ℕ × ℕ)) : List TRec := mkRecs dexp 12 intT its z

set_option maxHeartbeats 0 in
theorem okR1 : recsOK (lookI (mkIdx prog)) 12 100000 (List.range 12) num dexp
    (marchItems.take 70) (recsC (marchItems.take 70) (zs.take 70)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem okR2 : recsOK (lookI (mkIdx prog)) 12 100000 (List.range 12) num dexp
    ((marchItems.drop 70).take 60) (recsC ((marchItems.drop 70).take 60) ((zs.drop 70).take 60)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
theorem okR3 : recsOK (lookI (mkIdx prog)) 12 100000 (List.range 12) num dexp
    ((marchItems.drop 70).drop 60) (recsC ((marchItems.drop 70).drop 60) ((zs.drop 70).drop 60)) =
      true := by decide +kernel

theorem okR_all : recsOK (lookI (mkIdx prog)) 12 100000 (List.range 12) num dexp marchItems
    (recsC (marchItems.take 70) (zs.take 70) ++
      (recsC ((marchItems.drop 70).take 60) ((zs.drop 70).take 60) ++
        recsC ((marchItems.drop 70).drop 60) ((zs.drop 70).drop 60))) = true := by
  have h := recsOK_append _ _ _ _ _ _ _ _ _ _ okR1
    (recsOK_append _ _ _ _ _ _ _ _ _ _ okR2 okR3)
  rwa [List.take_append_drop, List.take_append_drop] at h

variable {K : Type*} [Field K] [CharZero K]

/-- **Independent profile, from the node runs.** -/
theorem indepFVanish_of_nodes (hN : ∀ nn ∈ nodes, okN nn.1 nn.2 = true) : Elim.IndepFVanish K :=
  indepFVanish_of_checks okR_all hN

/-- **Independent profile, from traces of the program at the nodes.** -/
theorem indepFVanish_of_node_traces
    (hTr : ∀ nn ∈ nodes, ∀ x q : K, evL1 x Pl = 0 →
      ∃ kv : ℕ → K, Trace x q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv) :
    Elim.IndepFVanish K :=
  indepFVanish_of_traces okR_all hTr

end IndepMarch
end RP
end Saari.EqualMass
