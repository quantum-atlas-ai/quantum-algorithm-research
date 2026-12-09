import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSelectModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual finite SELECT phase codes. The three signed sources are retained;
canonical integer encodings are supplied by the preceding real table producer.
The middle magnitude's empty/nonempty test is paid and its popped bit restored.
All phase parameters emitted here are two literal bits, with no rational normalization. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def binarySelectPhaseProgram : Fin 32 → BitStackInstruction 32 7 := fun pc => match pc.val with
  | 0 => .pop 0 1 1 2
  | 1 => .push 0 false 3
  | 2 => .push 0 true 4
  | 3 => .push 3 false 5
  | 4 => .push 3 false 6
  | 5 => .push 3 false 7
  | 6 => .push 3 true 7
  | 7 => .pop 1 8 8 9
  | 8 => .pop 1 10 11 12
  | 9 => .pop 1 13 14 15
  | 10 => .push 1 false 16
  | 11 => .push 1 false 17
  | 12 => .push 1 true 17
  | 13 => .push 1 true 16
  | 14 => .push 1 false 18
  | 15 => .push 1 true 18
  | 16 => .push 4 false 21
  | 17 => .push 1 false 19
  | 18 => .push 1 true 20
  | 19 => .push 4 true 23
  | 20 => .push 4 true 24
  | 21 => .push 4 false 22
  | 22 => .pop 2 25 25 26
  | 23 => .push 4 false 22
  | 24 => .push 4 true 22
  | 25 => .push 2 false 27
  | 26 => .push 2 true 28
  | 27 => .push 5 false 29
  | 28 => .push 5 false 30
  | 29 => .push 5 false 31
  | 30 => .push 5 true 31
  | _ => .halt

def selectPhaseCode (C : Fin 3 → ℤ) (j : Fin 3) : List Bool := match j.val with
  | 0 => [decide (C 0<0),false]
  | 1 => if C 1=0 then [false,false] else [decide (C 1<0),true]
  | _ => [decide (C 2<0),false]

def selectPhaseCodeValue : List Bool → GaussianRat
  | [false,false] => (1,0)
  | [true,false] => (-1,0)
  | [false,true] => (0,1)
  | [true,true] => (0,-1)
  | _ => (0,0)

def binarySelectPhaseInput (C : Fin 3 → ℤ) : BitStackConfig 32 7 :=
  ⟨0,![decide (C 0<0)::(C 0).natAbs.bits,decide (C 1<0)::(C 1).natAbs.bits,
    decide (C 2<0)::(C 2).natAbs.bits,[],[],[],[]]⟩
def binarySelectPhaseOutput (C : Fin 3 → ℤ) : BitStackConfig 32 7 :=
  ⟨31,![decide (C 0<0)::(C 0).natAbs.bits,decide (C 1<0)::(C 1).natAbs.bits,
    decide (C 2<0)::(C 2).natAbs.bits,selectPhaseCode C 0,selectPhaseCode C 1,selectPhaseCode C 2,[]]⟩

def selectPhaseTableData (run : BitStackConfig 32 7) : Matrix (Reg 2) (Reg 2) GaussianRat := fun x y =>
  if x=y then
    if x=explicitThreeLabelCode none then selectPhaseCodeValue (run.tapes 3)
    else if x=explicitThreeLabelCode (some 0) then selectPhaseCodeValue (run.tapes 4)
    else if x=explicitThreeLabelCode (some 1) then selectPhaseCodeValue (run.tapes 5)
    else (1,0)
  else (0,0)

/-- Every integer table, including zeros and either nonzero low bit. -/
def BinarySelectPhaseContract : Prop :=
  ∀ C : Fin 3 → ℤ,
    let input := binarySelectPhaseInput C
    let run := bitStackRun binarySelectPhaseProgram 14 input
    run=binarySelectPhaseOutput C ∧
    (∀ i : Fin 3, run.tapes ⟨i.val,by omega⟩ = decide (C i<0)::(C i).natAbs.bits) ∧
    (∀ i : Fin 3, run.tapes ⟨3+i.val,by omega⟩ = selectPhaseCode C i) ∧
    (∀ i : Fin 3, (run.tapes ⟨3+i.val,by omega⟩).length=2) ∧
    selectPhaseTableData run=rationalSelectPhaseTable (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) ∧
    binarySelectPhaseProgram run.pc=.halt ∧
    (∀ extra, bitStackRun binarySelectPhaseProgram (14+extra) input=binarySelectPhaseOutput C) ∧
    (∀ j, (bitStackRun binarySelectPhaseProgram j input).tapes 6=[]) ∧
    (∀ j, j ≤ 14 → bitStackStoredBits (bitStackRun binarySelectPhaseProgram j input) ≤
      (C 0).natAbs.size+(C 1).natAbs.size+(C 2).natAbs.size+3+14)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
