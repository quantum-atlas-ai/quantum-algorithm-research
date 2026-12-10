import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredRootConstruction
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredArithmeticSelectors
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The shared root constructor preserves its actual dependent graph and
every selector, including both retained constants. Literal multiplier output
addresses distinguish the final carry from the preceding sum bits. -/
namespace Tests.CouplingCPRootConstruction
set_option autoImplicit false
set_option warningAsError true
open QuantumAlgorithmResearch.CouplingCPCharacterization.General

-- The equality covers arbitrary incoming root states, not just evaluated
-- Boolean outputs or a chosen clean input to the generated circuit.
example (w i : ℕ) (p : BooleanDAGRootState w i) :
    RegisteredRootConstruction.round w i p=booleanRootRound w i p :=
  RegisteredRootConstruction.round_eq w i p

example (w b : ℕ) :
    RegisteredRootConstruction.buildPrefix w b=booleanRootPrefix w b :=
  RegisteredRootConstruction.prefix_eq w b

example (w b : ℕ) :
    let p := RegisteredRootConstruction.buildPrefix w b
    let q := booleanRootPrefix w b
    (⟨p.nodes,p.graph⟩ : Σ k,BooleanDAG (2*w) k)=⟨q.nodes,q.graph⟩ ∧
      (∀ j,(p.output j).val=(q.output j).val) ∧
      p.zero.val=q.zero.val ∧ p.one.val=q.one.val := by
  dsimp only
  rw [RegisteredRootConstruction.prefix_eq]
  exact ⟨rfl,fun _ => rfl,rfl,rfl⟩

example (w b : ℕ) :
    RegisteredRootConstruction.program w b=booleanRootProgram w b :=
  RegisteredRootConstruction.program_eq w b

example (w b : ℕ) :
    let p := RegisteredRootConstruction.program w b
    let q := booleanRootProgram w b
    (⟨p.nodes,p.graph⟩ : Σ k,BooleanDAG (2*w) k)=⟨q.nodes,q.graph⟩ ∧
      (∀ j,(p.output j).val=(q.output j).val) ∧ p.zero.val=q.zero.val := by
  dsimp only
  rw [RegisteredRootConstruction.program_eq]
  exact ⟨rfl,fun _ => rfl,rfl⟩

-- Both constants survive the empty prefix; its output domain is empty.
example : (RegisteredRootConstruction.buildPrefix 0 0).zero.val=0 := rfl
example : (RegisteredRootConstruction.buildPrefix 0 0).one.val=1 := rfl
example : (RegisteredRootConstruction.program 22 12).nodes=60529 := by
  rw [RegisteredRootConstruction.program_eq,RegisteredNodeCounts.rootProgram_nodes]
  decide

-- The replacement has the entire original dependent function type. Width
-- zero is included and needs no fabricated output address.
example : @booleanWordMulSelect=@RegisteredArithmeticSelectors.mulSelectFast :=
  RegisteredArithmeticSelectors.mulSelect_function_eq.symm

example : RegisteredArithmeticSelectors.mulSelectFast 0=
    (fun j : Fin 0 => Fin.elim0 j) := by
  funext j
  exact Fin.elim0 j

example (j : Fin 2) :
    RegisteredArithmeticSelectors.mulSelectFast 1 j=booleanWordMulSelect 1 j :=
  congrFun (RegisteredArithmeticSelectors.mulSelectFast_eq 1) j

example (j : Fin 48) :
    RegisteredArithmeticSelectors.mulSelectFast 24 j=booleanWordMulSelect 24 j :=
  congrFun (RegisteredArithmeticSelectors.mulSelectFast_eq 24) j

-- Width one has one low product bit and the separate final carry.
example : (booleanWordMulSelect 1 0).val=6 := by
  rw [RegisteredArithmeticSelectors.mulSelect_val]
  decide
example : (booleanWordMulSelect 1 1).val=9 := by
  rw [RegisteredArithmeticSelectors.mulSelect_val]
  decide

-- The width-24 last adder begins at address 4673. Its final sum bit and
-- carry are at 4905 and 4908, respectively, not two adjacent output wires.
example : (booleanWordMulSelect 24 0).val=4675 := by
  rw [RegisteredArithmeticSelectors.mulSelect_val]
  decide
example : (booleanWordMulSelect 24 46).val=4905 := by
  rw [RegisteredArithmeticSelectors.mulSelect_val]
  decide
example : (booleanWordMulSelect 24 47).val=4908 := by
  rw [RegisteredArithmeticSelectors.mulSelect_val]
  decide
example : (booleanWordMulSelect 24 47).val≠4910 := by
  rw [RegisteredArithmeticSelectors.mulSelect_val]
  decide

end Tests.CouplingCPRootConstruction
