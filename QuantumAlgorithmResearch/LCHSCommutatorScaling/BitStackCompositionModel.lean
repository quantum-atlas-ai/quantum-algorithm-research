import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompare
import Mathlib.Logic.Function.Basic
/-! Finite-control program composition with a paid transfer step.
The program uses only the existing bit-stack instructions. `portTapes` is a
specification embedding, not a runtime whole-stack operation. The extra last
stack is explicitly empty, never addressed by either operand program, and the
single transfer pop is charged. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
open QuantumAlgorithmResearch.LCHSCommutatorScaling

def mapInstruction {s t k h : ℕ} (pc : Fin s → Fin t) (port : Fin k → Fin h) :
    BitStackInstruction s k → BitStackInstruction t h
  | .halt => .halt
  | .push i b next => .push (port i) b (pc next)
  | .pop i empty zero one => .pop (port i) (pc empty) (pc zero) (pc one)

def framedTapes {k h : ℕ} (port : Fin k ↪ Fin h)
    (payload : Fin k → List Bool) (frame : Fin h → List Bool) : Fin h → List Bool :=
  Function.extend port payload frame

def seqProgram {p q kp kq K : ℕ}
    (P : Fin p → BitStackInstruction p kp)
    (Q : Fin q → BitStackInstruction q kq)
    (portsP : Fin kp ↪ Fin K) (portsQ : Fin kq ↪ Fin K) (q₀ : Fin q) :
    Fin (p+q) → BitStackInstruction (p+q) (K+1) :=
  Fin.addCases
    (fun i => match P i with
      | .halt => .pop (Fin.last K) (Fin.natAdd p q₀)
          (Fin.natAdd p q₀) (Fin.natAdd p q₀)
      | instr => mapInstruction (Fin.castAdd q)
          (fun i => (portsP i).castSucc) instr)
    (fun j => mapInstruction (Fin.natAdd p)
      (fun i => (portsQ i).castSucc) (Q j))

def seqInput {p q K : ℕ} (p₀ : Fin p) (frame : Fin K → List Bool) :
    BitStackConfig (p+q) (K+1) :=
  ⟨Fin.castAdd q p₀, Fin.snoc frame []⟩

/-- Generic actual port-and-control-state simulation, with arbitrary framed
stacks preserved. The concrete consumer must prove this interface from the actual instructions. -/
def PortSimulation : Prop :=
  ∀ (s t k h : ℕ) (pc : Fin s ↪ Fin t) (port : Fin k ↪ Fin h)
    (P : Fin s → BitStackInstruction s k)
    (R : Fin t → BitStackInstruction t h),
    (∀ i, R (pc i) = mapInstruction pc port (P i)) →
    ∀ (x : BitStackConfig s k) (frame : Fin h → List Bool) (steps : ℕ),
      bitStackRun R steps ⟨pc x.pc, framedTapes port x.tapes frame⟩ =
        let y := bitStackRun P steps x
        ⟨pc y.pc, framedTapes port y.tapes frame⟩

/-- The claimed left budget need not be the earliest halt. Once a halt has
been reached, exactly one paid pop transfers control, and surplus left budget
is absorbed by the already halted right program. -/
def SequentialExecution : Prop :=
  ∀ (p q kp kq K : ℕ)
    (P : Fin p → BitStackInstruction p kp)
    (Q : Fin q → BitStackInstruction q kq)
    (portsP : Fin kp ↪ Fin K) (portsQ : Fin kq ↪ Fin K)
    (p₀ : Fin p) (q₀ : Fin q) (frame : Fin K → List Bool) (m n : ℕ),
    let left := bitStackRun P m ⟨p₀, fun i => frame (portsP i)⟩
    let middle := framedTapes portsP left.tapes frame
    let right := bitStackRun Q n ⟨q₀, fun i => middle (portsQ i)⟩
    let final : BitStackConfig (p+q) (K+1) :=
      ⟨Fin.natAdd p right.pc, Fin.snoc (framedTapes portsQ right.tapes middle) []⟩
    let program := seqProgram P Q portsP portsQ q₀
    let input := seqInput (q := q) p₀ frame
    P left.pc = .halt → Q right.pc = .halt →
    bitStackRun program (m+1+n) input = final ∧
    program final.pc = .halt ∧
    (∀ extra, bitStackRun program (m+1+n+extra) input = final) ∧
    (∀ j, (bitStackRun program j input).tapes (Fin.last K) = []) ∧
    (∀ j, j ≤ m+1+n →
      bitStackStoredBits (bitStackRun program j input) ≤ bitStackStoredBits input + j)

def copyPorts : Fin 3 ↪ Fin 5 :=
  ⟨![0,1,2], by decide⟩

def comparePorts : Fin 3 ↪ Fin 5 :=
  ⟨![1,3,4], by decide⟩

def copyThenCompareProgram : Fin 24 → BitStackInstruction 24 6 :=
  seqProgram binaryCopyProgram binaryUnsignedLeProgram copyPorts comparePorts 0

def copyThenCompareInput (xs ys : List Bool) : BitStackConfig 24 6 :=
  ⟨0, ![xs, [], [], ys, [], []]⟩

def copyThenCompareOutput (xs ys : List Bool) : BitStackConfig 24 6 :=
  ⟨23, ![xs, [], [], [], [decide (binaryLSBValue xs ≤ binaryLSBValue ys)], []]⟩

/-- Actual compiled consumer: preserve xs, consume its duplicate and ys,
return one comparison bit, and clear both scratch and transfer stacks. -/
def CopyThenCompareExecution : Prop :=
  ∀ xs ys : List Bool,
    let budget := 5*xs.length + 2*max xs.length ys.length + 6
    bitStackRun copyThenCompareProgram budget (copyThenCompareInput xs ys) =
      copyThenCompareOutput xs ys ∧
    copyThenCompareProgram (copyThenCompareOutput xs ys).pc = .halt ∧
    (∀ extra, bitStackRun copyThenCompareProgram (budget+extra)
      (copyThenCompareInput xs ys) = copyThenCompareOutput xs ys) ∧
    (∀ j, (bitStackRun copyThenCompareProgram j
      (copyThenCompareInput xs ys)).tapes 5 = []) ∧
    (∀ j, j ≤ budget →
      bitStackStoredBits (bitStackRun copyThenCompareProgram j
        (copyThenCompareInput xs ys)) ≤ xs.length+ys.length+budget)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
