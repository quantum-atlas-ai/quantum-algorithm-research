import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodePhaseData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFTData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamilyData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual new-node J word and explicit unequal literal input/output ports.
Correctness and resources are separate proof obligations. The right input port
encodes the (detail parity, coarse node) tuple, while the left is fine-node LSB. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalNewNodeEntryProgram q1NodalNewNodeEntryFullProgram
  q1NodalDirectEntryPrefix q1FrequencyRitzPrefix q1FrequencyRitzPrefix0 q1CosWordProgram

abbrev q1NodalNewNodeAccessProgram (n p : ℕ) :
    BooleanDAGWord (2*(2^n).size+4) (q1NodalNewNodeEntryThresholdBits p) :=
  q1NodalNewNodeEntryProgram (2^n) p

def q1NodalNewNodeAccessWidth (n p : ℕ) : ℕ :=
  q1ComputedMeanWires (q1NodalNewNodeAccessProgram n p)

/-- Fine aliases use old tail column slots M+2/+3, not Green's M/+1. -/
def q1NodalNewNodeAccessFineWires (n p : ℕ) :
    Fin (q1NodalQFTWidth n) ↪ Fin (q1NodalNewNodeAccessWidth n p) where
  toFun i :=
    if i.val=n then ⟨2*(2^n).size+2,by
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires,
        q1FrequencyRitzInputWidth]
      omega⟩
    else if i.val=2*n+1 then ⟨2*(2^n).size+3,by
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires,
        q1FrequencyRitzInputWidth]
      omega⟩
    else ⟨i.val,by
      have hi := i.isLt
      dsimp only [q1NodalQFTWidth] at hi
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires,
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

/-- The first coarse axis uses only n low raw-frequency wires. -/
def q1NodalNewNodeAccessCoarseFirstWires (n p : ℕ) :
    Fin n ↪ Fin (q1NodalNewNodeAccessWidth n p) where
  toFun i := ⟨i.val,by
    have hi := i.isLt
    have hs : (2^n).size=n+1 := Nat.size_pow
    dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
    omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin (q1NodalNewNodeAccessWidth n p) => x.val) h

/-- The second axis starts after the first raw word's permanent padding bit. -/
def q1NodalNewNodeAccessCoarseSecondWires (n p : ℕ) :
    Fin n ↪ Fin (q1NodalNewNodeAccessWidth n p) where
  toFun i := ⟨(2^n).size+i.val,by
    have hi := i.isLt
    have hs : (2^n).size=n+1 := Nat.size_pow
    dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
    omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)

/-- Compact G113 [k1(n),k2(n),p1,p2] to actual raw lows and tail columns. -/
def q1NodalNewNodeAccessPhaseWires (n p : ℕ) :
    Fin (q1NodalNewNodePhaseWidth n) ↪ Fin (q1NodalNewNodeAccessWidth n p) where
  toFun i :=
    if i.val<n then ⟨i.val,by
      have hs : (2^n).size=n+1 := Nat.size_pow
      have hi := i.isLt
      dsimp only [q1NodalNewNodePhaseWidth] at hi
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
      omega⟩
    else if i.val<2*n then ⟨(2^n).size+(i.val-n),by
      have hs : (2^n).size=n+1 := Nat.size_pow
      have hi := i.isLt
      dsimp only [q1NodalNewNodePhaseWidth] at hi
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
      omega⟩
    else if i.val=2*n then ⟨2*(2^n).size+2,by
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
      omega⟩
    else ⟨2*(2^n).size+3,by
      dsimp only [q1NodalNewNodeAccessWidth,q1ComputedMeanWires]
      omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    have hs : (2^n).size=n+1 := Nat.size_pow
    dsimp only [q1NodalNewNodePhaseWidth] at hi hj
    dsimp only at hv
    split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega

/-- The actual retained raw frequency prefix, with one high zero bit per axis. -/
noncomputable def q1NodalNewNodeAccessPrefix (n : ℕ)
    (k : Fin (2^n) × Fin (2^n)) : Reg (2*(2^n).size) :=
  booleanWordAdderInput (2^n).size
    (booleanWordEncode (2^n).size k.1.val) (booleanWordEncode (2^n).size k.2.val)

/-- Literal padded tail family success ports: row 00, column aliases e. -/
noncomputable def q1NodalNewNodeAccessFamilyFrame (n p : ℕ) :
    Matrix (Reg (q1NodalNewNodeAccessWidth n p)) (Q1AliasCoords (2^n)) ℂ := by
  exact q1TailFamilyFrame (2*(2^n).size) (q1NodalNewNodeEntryThresholdBits p)
    (q1NodalNewNodeAccessProgram n p) (q1NodalNewNodeAccessPrefix n)

/-- Fin3 actual parity 01/10/11, then unchanged original coarse label. -/
def q1NodalNewNodeAccessDetailLabel (n : ℕ) (a : Q1NodalNewNodeCoords (2^n)) :
    Q1AliasCoords (2^n) := (q1DetailIndex a.1,a.2)

/-- Original coefficient-domain input tuple, as one literal full physical basis word.
The j bits are on raw lows, p bits on M+2/+3, rows/padding/scratch all zero. -/
noncomputable def q1NodalNewNodeAccessTupleWord (n p : ℕ)
    (a : Q1NodalNewNodeCoords (2^n)) : Reg (q1NodalNewNodeAccessWidth n p) :=
  q1ComputedMeanInput (q1NodalNewNodeAccessProgram n p)
    (q1TailInput (2*(2^n).size) (q1NodalNewNodeAccessPrefix n a.2)
      (q1FormedEntryBits (0,0) (q1DetailIndex a.1)))

noncomputable def q1NodalNewNodeAccessRightFrame (n p : ℕ) :
    Matrix (Reg (q1NodalNewNodeAccessWidth n p)) (Q1NodalNewNodeCoords (2^n)) ℂ :=
  fun x a => Qatlib.Foundations.PureStateMath.Ket (q1NodalNewNodeAccessTupleWord n p a) x

/-- Output uses the existing literal full fine-node LSB labels on actual fine wires. -/
noncomputable def q1NodalNewNodeAccessLeftFrame (n p : ℕ) :
    Matrix (Reg (q1NodalNewNodeAccessWidth n p))
      (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  q1NodalQFTLiftNodeFrame n (q1NodalNewNodeAccessFineWires n p) (fun _ => false)

/-- Whole padded real R, independently defined by G114 from original G112 R. -/
noncomputable def q1NodalNewNodeAccessPaddedRealFamily (n : ℕ) :
    Matrix (Q1AliasCoords (2^n)) (Q1AliasCoords (2^n)) ℂ :=
  Matrix.blockDiagonal (fun k : Fin (2^n) × Fin (2^n) =>
    (q1NodalNewNodePaddedRationalLiftBlock (2^n) k).map Complex.ofReal)

noncomputable def q1NodalNewNodeAccessInputPhase (n : ℕ) :
    Matrix (Q1NodalNewNodeCoords (2^n)) (Q1NodalNewNodeCoords (2^n)) ℂ :=
  Matrix.diagonal (fun a => q1NodalNewNodeColumnPhase (2^n) a.2 a.1)

/-- Exactly the same G114 program's real four-by-four row/column SWAP tail. -/
noncomputable def q1NodalNewNodeAccessFrequencySteps (n p : ℕ) :
    List (ReflectionGate (q1NodalNewNodeAccessWidth n p)) :=
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+4) (q1NodalNewNodeEntryThresholdBits p) :=
    q1NodalNewNodeAccessProgram n p
  show List (ReflectionGate (q1ComputedMeanWires P)) from
    q1TailMatrixSteps (2*((2:ℕ)^n).size) (q1NodalNewNodeEntryThresholdBits p) P

/-- Two actual n-bit inverse coarse QFT words, parity untouched. -/
noncomputable def q1NodalNewNodeAccessCoarseAdjointSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalNewNodeAccessWidth n p)) :=
  (q1LSBQFTAdjointSteps n).map
    (knownWireGateMap (q1NodalNewNodeAccessCoarseFirstWires n p)) ++
  (q1LSBQFTAdjointSteps n).map
    (knownWireGateMap (q1NodalNewNodeAccessCoarseSecondWires n p))

/-- Actual G113 negative phase moved to its specified compact/raw wire injection. -/
noncomputable def q1NodalNewNodeAccessPhaseSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalNewNodeAccessWidth n p)) :=
  (q1NodalNewNodePhaseSteps n).map
    (knownWireGateMap (q1NodalNewNodeAccessPhaseWires n p))

/-- Actual (n+1)-bit fine QFT on each output coordinate; no transpose shortcut. -/
noncomputable def q1NodalNewNodeAccessFineSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalNewNodeAccessWidth n p)) :=
  q1NodalQFTLiftSteps n (q1NodalNewNodeAccessFineWires n p)

/-- Chronological: F_new†, negative input phase, same real R tail, W_fine.
This is rectangular transport between distinct literal right and left ports. -/
noncomputable def q1NodalNewNodeAccessSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalNewNodeAccessWidth n p)) :=
  q1NodalNewNodeAccessCoarseAdjointSteps n p ++
    q1NodalNewNodeAccessPhaseSteps n p ++
      q1NodalNewNodeAccessFrequencySteps n p ++ q1NodalNewNodeAccessFineSteps n p

end QuantumAlgorithmResearch.RitzQuantumAccess
