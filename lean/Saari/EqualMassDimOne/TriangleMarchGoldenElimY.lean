import Saari.EqualMassDimOne.TriangleMarchGoldenYNode00
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode01
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode02
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode03
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode04
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode05
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode06
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode07
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode08
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode09
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode10
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode11
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode12
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode13
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode14
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode15
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode16
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode17
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode18
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode19
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode20
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode21
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode22
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode23
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode24
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode25
import Saari.EqualMassDimOne.TriangleMarchGoldenYNode26
import Saari.EqualMassDimOne.TriangleMarchGoldenYOkR
import Saari.EqualMassDimOne.TriangleElimGoldenC

/-!
# Equal-Mass: the golden profile through the node march (`0 sorry`)

Drop-in replacement of `…TriangleMarchGoldenElimC` (namespace `NodeRun` instead of
`FastRun`): `goldenFVanish`, `goldenElimLink`, `golden_triJet_false`, with the march link proved by
the `27` node runs `gnode00 … gnode26` of the degree-two node checker, ONE bound walk
(`GoldenY.okB_true`) and the read-back check `GoldenY.okR_all`, instead of the single kernel check
`GoldenData.ok_true`.  The `F` literals are read from `Elim.GoldenData.Fp` only: the modules
`…MarchGoldenData`, `…MarchGoldenCheck`, `…MarchGolden`, `…MarchGoldenElim(C)` are not imported.
-/

namespace Saari.EqualMass

open FiniteInertialLaurentModel

namespace RP.GoldenY

/-- All fast value walks succeed. -/
theorem gnodes_ok : ∀ nn ∈ nodes, okYn nn.1 nn.2 = true :=
  List.forall_mem_cons.mpr ⟨gnode00,
    List.forall_mem_cons.mpr ⟨gnode01,
    List.forall_mem_cons.mpr ⟨gnode02,
    List.forall_mem_cons.mpr ⟨gnode03,
    List.forall_mem_cons.mpr ⟨gnode04,
    List.forall_mem_cons.mpr ⟨gnode05,
    List.forall_mem_cons.mpr ⟨gnode06,
    List.forall_mem_cons.mpr ⟨gnode07,
    List.forall_mem_cons.mpr ⟨gnode08,
    List.forall_mem_cons.mpr ⟨gnode09,
    List.forall_mem_cons.mpr ⟨gnode10,
    List.forall_mem_cons.mpr ⟨gnode11,
    List.forall_mem_cons.mpr ⟨gnode12,
    List.forall_mem_cons.mpr ⟨gnode13,
    List.forall_mem_cons.mpr ⟨gnode14,
    List.forall_mem_cons.mpr ⟨gnode15,
    List.forall_mem_cons.mpr ⟨gnode16,
    List.forall_mem_cons.mpr ⟨gnode17,
    List.forall_mem_cons.mpr ⟨gnode18,
    List.forall_mem_cons.mpr ⟨gnode19,
    List.forall_mem_cons.mpr ⟨gnode20,
    List.forall_mem_cons.mpr ⟨gnode21,
    List.forall_mem_cons.mpr ⟨gnode22,
    List.forall_mem_cons.mpr ⟨gnode23,
    List.forall_mem_cons.mpr ⟨gnode24,
    List.forall_mem_cons.mpr ⟨gnode25,
    List.forall_mem_cons.mpr ⟨gnode26,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end RP.GoldenY

namespace NodeRun

variable {K : Type*} [Field K] [CharZero K]

/-- **The march link of the golden profile.** -/
theorem goldenFVanish : Elim.GoldenFVanish K := by
  intro T α hα hI m h2 h5
  exact RP.GoldenY.golden_F_of_node_traces (fun nn hnn x q hx =>
    RP.GoldenY.trace_of_okYn (RP.GoldenY.gnodes_ok nn hnn) x q hx) T α hα hI m h2 h5

/-- **The golden elimination link.** -/
theorem goldenElimLink : GoldenElimLink K := Elim.goldenElimLink_of_FVanish goldenFVanish

/-- No triangle jet exists in the golden gauge. -/
theorem golden_triJet_false (T : TriJet K) (α : K) (hP : α ^ 2 - α - 1 = 0)
    (hT : T.I = goldenInit α) : False :=
  golden_triJet_false_of_link goldenElimLink T α hP hT

end NodeRun

end Saari.EqualMass
