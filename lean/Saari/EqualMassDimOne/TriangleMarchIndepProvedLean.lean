import Saari.EqualMassDimOne.TriangleMarchIndepYNode00
import Saari.EqualMassDimOne.TriangleMarchIndepYNode01
import Saari.EqualMassDimOne.TriangleMarchIndepYNode02
import Saari.EqualMassDimOne.TriangleMarchIndepYNode03
import Saari.EqualMassDimOne.TriangleMarchIndepYNode04
import Saari.EqualMassDimOne.TriangleMarchIndepYNode05
import Saari.EqualMassDimOne.TriangleMarchIndepYNode06
import Saari.EqualMassDimOne.TriangleMarchIndepYNode07
import Saari.EqualMassDimOne.TriangleMarchIndepYNode08
import Saari.EqualMassDimOne.TriangleMarchIndepYNode09
import Saari.EqualMassDimOne.TriangleMarchIndepYNode10
import Saari.EqualMassDimOne.TriangleMarchIndepYNode11
import Saari.EqualMassDimOne.TriangleMarchIndepYNode12
import Saari.EqualMassDimOne.TriangleMarchIndepYNode13
import Saari.EqualMassDimOne.TriangleMarchIndepYNode14
import Saari.EqualMassDimOne.TriangleMarchIndepYNode15
import Saari.EqualMassDimOne.TriangleMarchIndepYNode16
import Saari.EqualMassDimOne.TriangleMarchIndepYNode17
import Saari.EqualMassDimOne.TriangleMarchIndepYNode18
import Saari.EqualMassDimOne.TriangleMarchIndepYNode19
import Saari.EqualMassDimOne.TriangleMarchIndepYNode20
import Saari.EqualMassDimOne.TriangleMarchIndepYNode21
import Saari.EqualMassDimOne.TriangleMarchIndepYNode22
import Saari.EqualMassDimOne.TriangleMarchIndepYNode23
import Saari.EqualMassDimOne.TriangleMarchIndepYNode24
import Saari.EqualMassDimOne.TriangleMarchIndepYNode25
import Saari.EqualMassDimOne.TriangleMarchIndepYNode26
import Saari.EqualMassDimOne.TriangleElimMemIndep

/-!
# Equal-Mass: the independent profile, unconditionally, fast node runs (`0 sorry`)

Same statements as `…TriangleMarchIndepProvedZ` (in the namespace `LeanRun`; elimination link from `…ElimMemIndep`), from
ONE bound walk `okB_true` and the `27` fast value walks `ynode00 … ynode26`.
-/

namespace Saari.EqualMass

open FiniteInertialLaurentModel

namespace RP.IndepMarch

/-- All fast value walks succeed. -/
theorem ynodes_ok : ∀ nn ∈ nodes, okYn nn.1 nn.2 = true :=
  List.forall_mem_cons.mpr ⟨ynode00,
    List.forall_mem_cons.mpr ⟨ynode01,
    List.forall_mem_cons.mpr ⟨ynode02,
    List.forall_mem_cons.mpr ⟨ynode03,
    List.forall_mem_cons.mpr ⟨ynode04,
    List.forall_mem_cons.mpr ⟨ynode05,
    List.forall_mem_cons.mpr ⟨ynode06,
    List.forall_mem_cons.mpr ⟨ynode07,
    List.forall_mem_cons.mpr ⟨ynode08,
    List.forall_mem_cons.mpr ⟨ynode09,
    List.forall_mem_cons.mpr ⟨ynode10,
    List.forall_mem_cons.mpr ⟨ynode11,
    List.forall_mem_cons.mpr ⟨ynode12,
    List.forall_mem_cons.mpr ⟨ynode13,
    List.forall_mem_cons.mpr ⟨ynode14,
    List.forall_mem_cons.mpr ⟨ynode15,
    List.forall_mem_cons.mpr ⟨ynode16,
    List.forall_mem_cons.mpr ⟨ynode17,
    List.forall_mem_cons.mpr ⟨ynode18,
    List.forall_mem_cons.mpr ⟨ynode19,
    List.forall_mem_cons.mpr ⟨ynode20,
    List.forall_mem_cons.mpr ⟨ynode21,
    List.forall_mem_cons.mpr ⟨ynode22,
    List.forall_mem_cons.mpr ⟨ynode23,
    List.forall_mem_cons.mpr ⟨ynode24,
    List.forall_mem_cons.mpr ⟨ynode25,
    List.forall_mem_cons.mpr ⟨ynode26,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end RP.IndepMarch

namespace LeanRun

variable {K : Type*} [Field K] [CharZero K]

/-- **The march link of the independent profile.** -/
theorem indepFVanish : Elim.IndepFVanish K :=
  RP.IndepMarch.indepFVanish_of_node_traces fun nn hnn x q hx =>
    RP.IndepMarch.trace_of_okYn (RP.IndepMarch.ynodes_ok nn hnn) x q hx

/-- **The independent elimination link.** -/
theorem indepElimLink : IndepElimLink K := Elim.indepElimLink_of_FVanish indepFVanish

/-- No triangle jet exists in the independent gauge. -/
theorem indep_triJet_false (T : TriJet K) (a : K)
    (ha : ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0) (hT : T.I = indepInit a) :
    False :=
  indep_triJet_false_of_link indepElimLink T a ha hT

end LeanRun

end Saari.EqualMass
