import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFTData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamilyData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Complete original-coordinate access word; correctness is a separate obligation. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

abbrev q1NodalDirectAccessProgram (n p : ℕ) :
    BooleanDAGWord (2*(2^n).size+4) (q1NodalDirectEntryThresholdBits p) :=
  q1NodalDirectEntryProgram (2^n) p

def q1NodalDirectAccessWidth (n p : ℕ) : ℕ :=
  q1ComputedMeanWires (q1NodalDirectAccessProgram n p)

/-- The two padded frequency high bits stay zero; actual alias data occupy
the tail's two column wires. Every other low-frequency wire keeps its address. -/
def q1NodalDirectAccessDataWires (n p : ℕ) :
    Fin (q1NodalQFTWidth n) ↪ Fin (q1NodalDirectAccessWidth n p) where
  toFun i :=
    if i.val=n then ⟨2*(2^n).size+2,by
      dsimp only [q1NodalDirectAccessWidth,q1ComputedMeanWires,
        q1FrequencyRitzInputWidth]
      omega⟩
    else if i.val=2*n+1 then ⟨2*(2^n).size+3,by
      dsimp only [q1NodalDirectAccessWidth,q1ComputedMeanWires,
        q1FrequencyRitzInputWidth]
      omega⟩
    else ⟨i.val,by
      have hi := i.isLt
      dsimp only [q1NodalQFTWidth] at hi
      dsimp only [q1NodalDirectAccessWidth,q1ComputedMeanWires,
        q1FrequencyRitzInputWidth]
      have hs : (2^n).size=n+1 := Nat.size_pow
      omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [q1NodalQFTWidth] at hi hj
    dsimp only at hv
    have hs : (2^n).size=n+1 := Nat.size_pow
    split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega

noncomputable def q1NodalDirectAccessFamilyFrame (n p : ℕ) :
    Matrix (Reg (q1NodalDirectAccessWidth n p)) (Q1AliasCoords (2^n)) ℂ :=
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+4) (q1NodalDirectEntryThresholdBits p) :=
    q1NodalDirectAccessProgram n p
  show Matrix (Reg (q1ComputedMeanWires P))
      ((Fin 2 × Fin 2) × (Fin (2^n) × Fin (2^n))) ℂ from
    q1TailFamilyFrame (2*((2:ℕ)^n).size) (q1NodalDirectEntryThresholdBits p) P
      (fun k : Fin (2^n) × Fin (2^n) =>
        booleanWordAdderInput ((2:ℕ)^n).size
          (booleanWordEncode ((2:ℕ)^n).size k.1.val)
          (booleanWordEncode ((2:ℕ)^n).size k.2.val))

noncomputable def q1NodalDirectAccessNodeFrame (n p : ℕ) :
    Matrix (Reg (q1NodalDirectAccessWidth n p)) (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  q1NodalQFTLiftNodeFrame n (q1NodalDirectAccessDataWires n p) (fun _ => false)

noncomputable def q1NodalDirectAccessFrequencySteps (n p : ℕ) :
    List (ReflectionGate (q1NodalDirectAccessWidth n p)) :=
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+4) (q1NodalDirectEntryThresholdBits p) :=
    q1NodalDirectAccessProgram n p
  show List (ReflectionGate (q1ComputedMeanWires P)) from
    q1TailMatrixSteps (2*((2:ℕ)^n).size) (q1NodalDirectEntryThresholdBits p) P

/-- Chronological inverse QFT, same actual entry/mean/uncompute/SWAP word,
then positive QFT. No transformed target is supplied as an input oracle. -/
noncomputable def q1NodalDirectAccessSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalDirectAccessWidth n p)) :=
  q1NodalQFTLiftAdjointSteps n (q1NodalDirectAccessDataWires n p) ++
    q1NodalDirectAccessFrequencySteps n p ++
      q1NodalQFTLiftSteps n (q1NodalDirectAccessDataWires n p)

end QuantumAlgorithmResearch.RitzQuantumAccess
