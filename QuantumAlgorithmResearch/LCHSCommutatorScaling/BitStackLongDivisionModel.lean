import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionDigitModel
set_option backward.isDefEq.respectTransparency false
/-! A real MSB-first restoring long divider. Dividend0 is reversed into4;
each actual digit invokes the same restoring step and the canonical remainder
is physically returned to2. Quotient bits accumulate at3 in LSB order; a paid
final reversal/canonicalizer removes leading zeros. Divisor1 is retained.
No division, list reversal or Nat.bits operation is a runtime instruction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def longDivisionPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 104) : Fin s ↪ Fin 104 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 104 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def longDivisionDigitPorts : Fin 10 ↪ Fin 13 :=
  ⟨![2,1,5,6,7,8,9,10,11,12],by decide⟩
def longDivisionCanonicalPorts : Fin 4 ↪ Fin 13 := ⟨![8,9,0,3],by decide⟩

def longDivisionBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 104) (ports : Fin k ↪ Fin 13)
    (next : Fin 104) (i : Fin s) : BitStackInstruction 104 14 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (longDivisionPC offset h) (reservedPorts ports) instr

def longDivisionController : Fin 19 → BitStackInstruction 104 14 :=
  ![.pop 0 3 1 2, .push 4 false 0, .push 4 true 0,
    .pop 4 15 4 5, .push 5 false 19, .push 5 true 19,
    .pop 6 7 7 8, .push 3 false 9, .push 3 true 9,
    .pop 7 12 10 11, .push 0 false 9, .push 0 true 9,
    .pop 0 3 13 14, .push 2 false 12, .push 2 true 12,
    .pop 3 99 16 17, .push 0 false 15, .push 0 true 15, .halt]

def binaryLongDivisionProgram : Fin 104 → BitStackInstruction 104 14 := fun pc =>
  if h : pc.val < 19 then longDivisionController ⟨pc.val,h⟩
  else if h : pc.val < 86 then
    longDivisionBlock binaryDivisionDigitProgram 19 (by decide) longDivisionDigitPorts 6
      ⟨pc.val-19,by omega⟩
  else longDivisionBlock binaryStackSubProgram 86 (by decide) longDivisionCanonicalPorts 18
    ⟨pc.val-86,by omega⟩

def binaryLongDivisionInput (xs ds : List Bool) : BitStackConfig 104 14 :=
  ⟨0, ![xs,ds,[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryLongDivisionOutput (ds : List Bool) (q r : ℕ) : BitStackConfig 104 14 :=
  ⟨18, ![[],ds,r.bits,q.bits,[],[],[],[],[],[],[],[],[],[]]⟩

/-- A uniform quadratic bit bound, independent of the numerical quotient.
Both operands may contain arbitrary high-zero padding. -/
def binaryLongDivisionBudget (xs ds : List Bool) : ℕ :=
  128*(xs.length+1)*(ds.length+1)+64

def BinaryLongDivisionContract : Prop :=
  ∀ (xs ds : List Bool), 0 < binaryLSBValue ds →
    let a := binaryLSBValue xs
    let d := binaryLSBValue ds
    let fuel := binaryLongDivisionBudget xs ds
    let input := binaryLongDivisionInput xs ds
    let run := bitStackRun binaryLongDivisionProgram fuel input
    run = binaryLongDivisionOutput ds (a/d) (a%d) ∧
    run.tapes 1 = ds ∧
    binaryLSBValue (run.tapes 3) = a/d ∧ binaryLSBValue (run.tapes 2) = a%d ∧
    (run.tapes 3).length = (a/d).size ∧ (run.tapes 2).length = (a%d).size ∧
    a = d*binaryLSBValue (run.tapes 3)+binaryLSBValue (run.tapes 2) ∧
    binaryLSBValue (run.tapes 2) < d ∧
    (∀ i : Fin 14, i ≠ 1 → i ≠ 2 → i ≠ 3 → run.tapes i = []) ∧
    binaryLongDivisionProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryLongDivisionProgram (fuel+extra) input =
      binaryLongDivisionOutput ds (a/d) (a%d)) ∧
    (∀ k : ℕ, (bitStackRun binaryLongDivisionProgram k input).tapes 13 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryLongDivisionProgram k input) ≤
        xs.length+ds.length+fuel)

def BinaryLongDivisionAllNatConsumer : Prop :=
  ∀ (a d : ℕ), 0 < d →
    let run := bitStackRun binaryLongDivisionProgram (binaryLongDivisionBudget a.bits d.bits)
      (binaryLongDivisionInput a.bits d.bits)
    run = binaryLongDivisionOutput d.bits (a/d) (a%d) ∧
    binaryLSBValue (run.tapes 3) = a/d ∧ binaryLSBValue (run.tapes 2) = a%d

def BinaryLongDivisionPackage : Prop := BinaryLongDivisionContract ∧ BinaryLongDivisionAllNatConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
