import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmeticModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
set_option backward.isDefEq.respectTransparency false
/-! One actual restoring-division digit: shift the remainder by an input bit,
copy/compare with the preserved divisor, then conditionally subtract once.
Even the no-subtraction branch runs the paid canonicalizer. Arithmetic and
Nat.bits occur in specifications only; the table uses primitive bit operations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def divisionDigitPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 67) : Fin s ↪ Fin 67 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 67 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def divisionDigitCopyDivisor : Fin 3 ↪ Fin 9 := ⟨![1,5,7],by decide⟩
def divisionDigitCopyRemainder : Fin 3 ↪ Fin 9 := ⟨![0,6,7],by decide⟩
def divisionDigitComparePorts : Fin 3 ↪ Fin 9 := ⟨![5,6,8],by decide⟩
def divisionDigitSubPorts : Fin 4 ↪ Fin 9 := ⟨![0,5,7,4],by decide⟩

def divisionDigitBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 67) (ports : Fin k ↪ Fin 9)
    (next : Fin 67) (i : Fin s) : BitStackInstruction 67 10 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (divisionDigitPC offset h) (reservedPorts ports) instr

def divisionDigitController : Fin 7 → BitStackInstruction 67 10 :=
  ![.pop 2 1 1 2, .push 0 false 7, .push 0 true 7,
    .pop 8 4 4 5, .push 3 false 49, .push 3 true 40, .halt]

def binaryDivisionDigitProgram : Fin 67 → BitStackInstruction 67 10 := fun pc =>
  if h : pc.val < 7 then divisionDigitController ⟨pc.val,h⟩
  else if h : pc.val < 16 then
    divisionDigitBlock binaryCopyProgram 7 (by decide) divisionDigitCopyDivisor 16
      ⟨pc.val-7,by omega⟩
  else if h : pc.val < 25 then
    divisionDigitBlock binaryCopyProgram 16 (by decide) divisionDigitCopyRemainder 25
      ⟨pc.val-16,by omega⟩
  else if h : pc.val < 40 then
    divisionDigitBlock binaryUnsignedLeProgram 25 (by decide) divisionDigitComparePorts 3
      ⟨pc.val-25,by omega⟩
  else if h : pc.val < 49 then
    divisionDigitBlock binaryCopyProgram 40 (by decide) divisionDigitCopyDivisor 49
      ⟨pc.val-40,by omega⟩
  else divisionDigitBlock binaryStackSubProgram 49 (by decide) divisionDigitSubPorts 6
    ⟨pc.val-49,by omega⟩

def binaryDivisionDigitInput (rs ds : List Bool) (b : Bool) : BitStackConfig 67 10 :=
  ⟨0, ![rs,ds,[b],[],[],[],[],[],[],[]]⟩

def binaryDivisionDigitOutput (ds : List Bool) (q : Bool) (r : ℕ) : BitStackConfig 67 10 :=
  ⟨6, ![[],ds,[],[q],r.bits,[],[],[],[],[]]⟩

def binaryDivisionDigitBudget (rs ds : List Bool) : ℕ :=
  32*(rs.length+ds.length+1)+32

/-- Physical execution is unconditional. The restoring invariant is needed
only to identify the single output bit with the quotient of the shifted value. -/
def BinaryDivisionDigitContract : Prop :=
  ∀ (rs ds : List Bool) (b : Bool),
    let t := 2*binaryLSBValue rs+b.toNat
    let d := binaryLSBValue ds
    let q := decide (d ≤ t)
    let r := if d ≤ t then t-d else t
    let fuel := binaryDivisionDigitBudget rs ds
    let input := binaryDivisionDigitInput rs ds b
    let run := bitStackRun binaryDivisionDigitProgram fuel input
    run = binaryDivisionDigitOutput ds q r ∧
    run.tapes 1 = ds ∧ run.tapes 3 = [q] ∧
    binaryLSBValue (run.tapes 4) = r ∧ (run.tapes 4).length = r.size ∧
    (∀ i : Fin 10, i ≠ 1 → i ≠ 3 → i ≠ 4 → run.tapes i = []) ∧
    binaryDivisionDigitProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryDivisionDigitProgram (fuel+extra) input =
      binaryDivisionDigitOutput ds q r) ∧
    (∀ k : ℕ, (bitStackRun binaryDivisionDigitProgram k input).tapes 9 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryDivisionDigitProgram k input) ≤
        rs.length+ds.length+1+fuel) ∧
    (binaryLSBValue rs < d → q.toNat = t/d ∧ r = t%d ∧ r < d)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
