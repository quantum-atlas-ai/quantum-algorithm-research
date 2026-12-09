import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecordMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecordCost
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Native field preservation and the actual typed gate branch. This is not
a serialized controller state transition: framing, word-length headers and
consumption of the returned event remain separate operations. -/
namespace Tests.CouplingCPScanGateRecord
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.RegisteredScanGateRecord General.RegisteredScanController

open scoped Classical

example (g : FiniteGateCode) (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    read (bits g ++ tail) = some (g,tail) := read_complete g tail

-- The second CX address and independent T-adjoint tag survive real parsing.
example (a b : ℕ) (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    read (bits (.cx a b) ++ tail) = some (.cx a b,tail) :=
  read_complete (.cx a b) tail

example : bits (.cx 7 11) ≠ bits (.cx 11 7) := by
  intro h
  have he := bits_injective h
  cases he

example : bits (.tdg 0) ≠ bits (.t 0) := by
  intro h
  have he := bits_injective h
  cases he

example (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    read (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 5 ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 42 ++ tail) = none := by
  apply read_unknown_tag _ 5 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 42 ++ tail)
  · simpa only [List.append_assoc] using
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat_complete 5 (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 42 ++ tail)
  · decide

-- A noncanonical natural field is not silently normalized to another record.
example : read ([true,false,false] ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0) = none := by decide

-- Syntax parsing and physical address legality are distinct checks.
example : read (bits (.h 0)) = some (.h 0,[]) ∧ finiteCodeLegal 0 (.h 0) = false := by
  constructor
  · simpa only [List.append_nil] using read_complete (.h 0) []
  · decide

example (g h : FiniteGateCode) (s t : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (he : bits g ++ s = bits h ++ t) : g=h ∧ s=t := prefix_unique g h s t he

-- A record of an actual source-word head yields the same native gate that
-- the typed controller emits; its legality comes from the actual word.
example {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (RegisteredScanMass.slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : GrandDAGScan.Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1)
    (head : FiniteGateCode) (rest : List FiniteGateCode)
    (hhead : RegisteredScanPartialCleanup.word g image pre b hb hcap=head::rest)
    (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    let W := RegisteredScanPartialCleanup.word g image pre b hb hcap
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
      (GrandDAGScan.block image pre).nodes
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    read (bits head++tail)=some (head,tail) ∧
      finiteCodeLegal (RegisteredScanCleanupLayout.Width g b hb pre.nodes
        (GrandDAGScan.block image pre).nodes) head=true ∧
      advance W ws V (.running [.word (head::rest)]) none=
        .ok (.gate head,.running [.word rest]) := by
  dsimp only
  have hl := (RegisteredScanPartialCleanup.resources g image pre b hb hcap).1
  unfold finiteWordLegal at hl
  have hh := (List.all_eq_true.mp hl) head (by rw [hhead]; exact List.mem_cons_self)
  exact ⟨read_complete head tail,hh,rfl⟩

-- The prefix is actually consumed by a fixed finite stack machine. The
-- emitted record and unread suffix remain separate; out is not free history.
example (g : FiniteGateCode) (tail out : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (v : RegisteredScanGateRecordMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanGateRecordMachine.program
      ⟨some (.read .tagReady (.read .unary)),v,
        RegisteredScanGateRecordMachine.store (bits g++tail) [] [] out⟩
      ⟨none,last,RegisteredScanGateRecordMachine.store tail [] [] ((bits g).reverse++out)⟩
      (RegisteredScanGateRecordMachine.prefixBudget g tail out) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g :=
  RegisteredScanGateRecordMachine.prefix_complete g tail out v

-- A useful compositional boundary: the machine separates the very native
-- gate emitted by the controller, without asserting encoded-state progress.
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (gs : List FiniteGateCode)
    (tasks : List (Task N)) (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (v : RegisteredScanGateRecordMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanGateRecordMachine.program
      ⟨some (.read .tagReady (.read .unary)),v,
        RegisteredScanGateRecordMachine.store (bits g++tail) [] [] []⟩
      ⟨none,last,RegisteredScanGateRecordMachine.store tail [] [] (bits g).reverse⟩
      (RegisteredScanGateRecordMachine.prefixBudget g tail []) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g ∧
      advance W ws V (.running (.word (g::gs)::tasks)) none=
        .ok (.gate g,.running (.word gs::tasks)) := by
  obtain ⟨last,he,ht⟩ := RegisteredScanGateRecordMachine.prefix_complete g tail [] v
  refine ⟨last,?_,ht,rfl⟩
  simpa only [List.append_nil] using he

-- Every unread/output bit is charged in this genuine stack execution.
example (g : FiniteGateCode) (tail out : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits)
    (v : RegisteredScanGateRecordMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanGateRecordMachine.program
      ⟨some (.read .tagReady (.read .unary)),v,
        RegisteredScanGateRecordMachine.store (bits g++tail) [] [] out⟩
      ⟨none,last,RegisteredScanGateRecordMachine.store tail [] [] ((bits g).reverse++out)⟩
      (2000*(1+(bits g).length+tail.length+out.length)^2) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g :=
  RegisteredScanGateRecordCost.prefix_complete_poly g tail out v

end Tests.CouplingCPScanGateRecord
