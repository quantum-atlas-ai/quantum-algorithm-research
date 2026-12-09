import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackLongDivisionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
set_option backward.isDefEq.respectTransparency false
/-! Physical signed floor division by a supplied positive unsigned divisor.
The sign chooses two static copies of the same unsigned long divider. The
remainder is actually scanned/drained; a negative nonzero remainder triggers
an in-place carry increment. The final sign is physically normalized at zero.
No free signed arithmetic, remainder test, increment or data deletion is added. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def signedDivisionPC (offset : ℕ) (h : offset+104 ≤ 223) : Fin 104 ↪ Fin 223 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 223 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def signedDivisionPorts : Fin 14 ↪ Fin 14 := Function.Embedding.refl _

def signedDivisionBlock (offset : ℕ) (h : offset+104 ≤ 223)
    (next : Fin 223) (i : Fin 104) : BitStackInstruction 223 15 :=
  match binaryLongDivisionProgram i with
  | .halt => paidJump next
  | instr => mapInstruction (signedDivisionPC offset h) (reservedPorts signedDivisionPorts) instr

def signedDivisionController : Fin 15 → BitStackInstruction 223 15 :=
  ![.pop 0 15 15 119,
    .pop 2 2 1 1, .push 3 false 14,
    .pop 2 9 3 4, .pop 2 5 4 4,
    .pop 3 6 6 7, .push 3 true 8, .push 0 false 5,
    .pop 0 9 10 10, .pop 3 2 11 12, .push 3 false 8,
    .push 3 false 13, .push 3 true 13, .push 3 true 14, .halt]

def binarySignedDivisionProgram : Fin 223 → BitStackInstruction 223 15 := fun pc =>
  if h : pc.val < 15 then signedDivisionController ⟨pc.val,h⟩
  else if h : pc.val < 119 then
    signedDivisionBlock 15 (by decide) 1 ⟨pc.val-15,by omega⟩
  else signedDivisionBlock 119 (by decide) 3 ⟨pc.val-119,by omega⟩

def binarySignedDivisionInput (neg : Bool) (xs ds : List Bool) : BitStackConfig 223 15 :=
  ⟨0, ![neg::xs,ds,[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binarySignedDivisionOutput (ds : List Bool) (z : ℤ) : BitStackConfig 223 15 :=
  ⟨14, ![[],ds,[],decide (z<0)::z.natAbs.bits,[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Charges sign read, unsigned exit, remainder scan/drain, worst-case quotient
carry, and final sign/zero normalization. All lengths refer to physical inputs. -/
def binarySignedDivisionBudget (xs ds : List Bool) : ℕ :=
  binaryLongDivisionBudget xs ds + 4*xs.length + ds.length + 12

def BinarySignedDivisionContract : Prop :=
  ∀ (neg : Bool) (xs ds : List Bool), 0 < binaryLSBValue ds →
    let z := binarySignedValue neg xs / (binaryLSBValue ds : ℤ)
    let fuel := binarySignedDivisionBudget xs ds
    let input := binarySignedDivisionInput neg xs ds
    let run := bitStackRun binarySignedDivisionProgram fuel input
    run = binarySignedDivisionOutput ds z ∧ run.tapes 1 = ds ∧
    binarySignedTapeValue (run.tapes 3) = z ∧
    (run.tapes 3).length = 1+z.natAbs.size ∧
    (run.tapes 3).headD false = decide (z<0) ∧
    (∀ i : Fin 15, i ≠ 1 → i ≠ 3 → run.tapes i = []) ∧
    binarySignedDivisionProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySignedDivisionProgram (fuel+extra) input =
      binarySignedDivisionOutput ds z) ∧
    (∀ k : ℕ, (bitStackRun binarySignedDivisionProgram k input).tapes 14 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedDivisionProgram k input) ≤
        xs.length+ds.length+1+fuel)

def BinarySignedDivisionAllIntConsumer : Prop :=
  ∀ (x : ℤ) (ds : List Bool), 0 < binaryLSBValue ds →
    let run := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget x.natAbs.bits ds)
      (binarySignedDivisionInput (decide (x<0)) x.natAbs.bits ds)
    run = binarySignedDivisionOutput ds (x / (binaryLSBValue ds : ℤ)) ∧
    binarySignedTapeValue (run.tapes 3) = x / (binaryLSBValue ds : ℤ)

def BinarySignedDivisionPackage : Prop := BinarySignedDivisionContract ∧ BinarySignedDivisionAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
