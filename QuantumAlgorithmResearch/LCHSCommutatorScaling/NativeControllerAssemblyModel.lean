import QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridControllerModel
import Qatlib.Papers.ProjectorQAOA26.StageStability.ActualWord
open Qatlib.Papers.ProjectorQAOA26.StageStability
set_option backward.isDefEq.respectTransparency false
/-! Static finite-bank assembly for the concrete native controller.
This only renames fixed code indices. It does not parse, evaluate or construct
input-dependent words. Callee return substitution remains explicit StackCall.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly
open Turing

abbrev Local := HybridController.Local
abbrev GateTag := HybridController.GateTag
abbrev Mark := HybridController.Mark

inductive Instruction (Bank Label : Type) where
  | classical (body : TM2.Stmt (fun _ : Bank => Bool) Label Local)
  | coin (destination : Bank) (next : Label)
  | forward (next : Label)
  | backward (next : Label)
  | known (tag : GateTag) (next : Label)
  | measure (zero one : Label)
  | note (mark : Mark) (next : Label)
  | halt (accepted : Bool)

def mapStmt {Bank Label Bank' Label' : Type}
    (banks : Bank → Bank') (labels : Label → Label') :
    TM2.Stmt (fun _ : Bank => Bool) Label Local →
      TM2.Stmt (fun _ : Bank' => Bool) Label' Local
  | .push k f q => .push (banks k) f (mapStmt banks labels q)
  | .peek k f q => .peek (banks k) f (mapStmt banks labels q)
  | .pop k f q => .pop (banks k) f (mapStmt banks labels q)
  | .load f q => .load f (mapStmt banks labels q)
  | .branch f a b => .branch f (mapStmt banks labels a) (mapStmt banks labels b)
  | .goto f => .goto (fun s => labels (f s))
  | .halt => .halt

def mapInstruction {Bank Label Bank' Label' : Type}
    (banks : Bank → Bank') (labels : Label → Label') :
    Instruction Bank Label → Instruction Bank' Label'
  | .classical body => .classical (mapStmt banks labels body)
  | .coin destination next => .coin (banks destination) (labels next)
  | .forward next => .forward (labels next)
  | .backward next => .backward (labels next)
  | .known tag next => .known tag (labels next)
  | .measure zero one => .measure (labels zero) (labels one)
  | .note mark next => .note mark (labels next)
  | .halt accepted => .halt accepted

structure Program (Bank Label : Type) where
  code : Label → Instruction Bank Label
  entry : Label
  initialLocal : Local
  input : Bank
  operands : Fin 5 → Bank
  window : Bank
  retries : Bank
  rounds : Bank
  rawWord : Bank
  chronologicalWord : Bank

def lowerInstruction {pc bankCount : ℕ} :
    Instruction (Fin bankCount) (Fin pc) →
      HybridController.Instruction pc bankCount
  | .classical body => .classical body
  | .coin destination next => .coin destination next
  | .forward next => .forward next
  | .backward next => .backward next
  | .known tag next => .known tag next
  | .measure zero one => .measure zero one
  | .note mark next => .note mark next
  | .halt accepted => .halt accepted

/-- Both equivalences depend only on finite code types, never on an input. -/
def Program.lower {Bank Label : Type} [Fintype Bank] [Fintype Label]
    (P : Program Bank Label) :
    HybridController.Program (Fintype.card Label) (Fintype.card Bank) where
  code := fun l => lowerInstruction
    (mapInstruction (Fintype.equivFin Bank) (Fintype.equivFin Label)
      (P.code ((Fintype.equivFin Label).symm l)))
  entry := Fintype.equivFin Label P.entry
  initialLocal := P.initialLocal
  input := Fintype.equivFin Bank P.input
  operands := fun j => Fintype.equivFin Bank (P.operands j)
  window := Fintype.equivFin Bank P.window
  retries := Fintype.equivFin Bank P.retries
  rounds := Fintype.equivFin Bank P.rounds
  rawWord := Fintype.equivFin Bank P.rawWord
  chronologicalWord := Fintype.equivFin Bank P.chronologicalWord

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly
