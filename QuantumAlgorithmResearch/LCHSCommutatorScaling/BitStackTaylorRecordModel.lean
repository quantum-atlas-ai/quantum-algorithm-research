import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoopModel
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! A complete Taylor-record producer from a supplied binary term count.
The count is copied and compared with zero by actual instructions. Positive
counts are copied, decremented by the real unsigned subtractor, and passed to
the initialized Horner loop. Zero counts physically write the zero record.
No precomputed record, free predecessor or zero-test is an input operation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory

def taylorRecordPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 1033) : Fin s ↪ Fin 1033 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 1033 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def taylorRecordCopyPorts : Fin 3 ↪ Fin 25 := ⟨![2,3,5],by decide⟩
def taylorRecordComparePorts : Fin 3 ↪ Fin 25 := ⟨![3,4,5],by decide⟩
def taylorRecordSubPorts : Fin 4 ↪ Fin 25 := ⟨![3,4,5,6],by decide⟩
def taylorRecordLoopPorts : Fin 21 ↪ Fin 25 :=
  ⟨![0,1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],by decide⟩

def taylorRecordBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1033) (ports : Fin k ↪ Fin 25)
    (next : Fin 1033) (i : Fin s) : BitStackInstruction 1033 26 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (taylorRecordPC offset h) (reservedPorts ports) instr

def binaryTaylorRecordProgram : Fin 1033 → BitStackInstruction 1033 26 := fun pc =>
  if h : pc.val < 9 then
    taylorRecordBlock binaryCopyProgram 0 (by decide) taylorRecordCopyPorts 9 ⟨pc.val,h⟩
  else if h : pc.val < 24 then
    taylorRecordBlock binaryUnsignedLeProgram 9 (by decide) taylorRecordComparePorts 24
      ⟨pc.val-9,by omega⟩
  else if pc.val = 24 then .pop 5 1029 25 1029
  else if h : pc.val < 34 then
    taylorRecordBlock binaryCopyProgram 25 (by decide) taylorRecordCopyPorts 34
      ⟨pc.val-25,by omega⟩
  else if pc.val = 34 then .push 4 true 35
  else if h : pc.val < 53 then
    taylorRecordBlock binaryStackSubProgram 35 (by decide) taylorRecordSubPorts 53
      ⟨pc.val-35,by omega⟩
  else if h : pc.val < 1029 then
    taylorRecordBlock binaryHornerLoopProgram 53 (by decide) taylorRecordLoopPorts 1032
      ⟨pc.val-53,by omega⟩
  else if pc.val = 1029 then .push 7 false 1030
  else if pc.val = 1030 then .push 8 false 1031
  else if pc.val = 1031 then .push 9 true 1032
  else .halt

def binaryTaylorRecordInput (nn : Bool) (ns ds ps : List Bool) : BitStackConfig 1033 26 :=
  ⟨0, ![nn::ns,ds,ps,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryTaylorRecordOutput (nn : Bool) (ns ds ps : List Bool) (z : IntegerHornerRecord) :
    BitStackConfig 1033 26 :=
  ⟨1032, ![nn::ns,ds,ps,[],[],[],[],decide (z.re<0)::z.re.natAbs.bits,
    decide (z.im<0)::z.im.natAbs.bits,z.den.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Mathematical budget only. Each branch pays its executed primitives. -/
def binaryTaylorRecordBudget (nn : Bool) (ns ds ps : List Bool) : ℕ :=
  7*ps.length+8+if binaryLSBValue ps = 0 then 3 else
    5*ps.length+5*max ps.length 1+9+
      binaryHornerLoopBudget nn ns ds (binaryLSBValue ps-1).bits

def BinaryTaylorRecordContract : Prop :=
  ∀ (nn : Bool) (ns ds ps : List Bool),
    let N := binarySignedValue nn ns
    let D := binaryLSBValue ds
    let p := binaryLSBValue ps
    let z := integerTaylorRecord N D p
    let fuel := binaryTaylorRecordBudget nn ns ds ps
    let input := binaryTaylorRecordInput nn ns ds ps
    let run := bitStackRun binaryTaylorRecordProgram fuel input
    run = binaryTaylorRecordOutput nn ns ds ps z ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧
    run.tapes 7 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 8 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 9 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 7),binarySignedTapeValue (run.tapes 8)) =
      (z.re,z.im) ∧ binaryLSBValue (run.tapes 9) = z.den ∧
    (∀ i : Fin 26, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 7 → i ≠ 8 → i ≠ 9 → run.tapes i = []) ∧
    binaryTaylorRecordProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryTaylorRecordProgram (fuel+extra) input =
      binaryTaylorRecordOutput nn ns ds ps z) ∧
    (∀ k : ℕ, (bitStackRun binaryTaylorRecordProgram k input).tapes 25 = []) ∧
    (∀ k : ℕ, k ≤ fuel → bitStackStoredBits (bitStackRun binaryTaylorRecordProgram k input) ≤
      ns.length+ds.length+ps.length+1+fuel)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
