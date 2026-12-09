import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmeticModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
set_option backward.isDefEq.respectTransparency false
/-! Actual least dyadic precision of a raw signed fraction. Each iteration
copies the source and current bound, compares them, doubles the physical bound,
and increments a binary counter with the existing unsigned adder. No desired
precision, clock, bit length or precomputed bound is supplied as runtime data. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def rawPrecisionPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 93) : Fin s ↪ Fin 93 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 93 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def rawPrecisionCopyD : Fin 3 ↪ Fin 8 := ⟨![1,3,7],by decide⟩
def rawPrecisionCopyN : Fin 3 ↪ Fin 8 := ⟨![0,4,7],by decide⟩
def rawPrecisionCopyBound : Fin 3 ↪ Fin 8 := ⟨![3,5,7],by decide⟩
def rawPrecisionCompare : Fin 3 ↪ Fin 8 := ⟨![4,5,6],by decide⟩
def rawPrecisionAdd : Fin 4 ↪ Fin 8 := ⟨![2,5,7,4],by decide⟩

def rawPrecisionBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 93) (ports : Fin k ↪ Fin 8)
    (next : Fin 93) (i : Fin s) : BitStackInstruction 93 9 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (rawPrecisionPC offset h) (reservedPorts ports) instr

def binaryRawPrecisionProgram : Fin 93 → BitStackInstruction 93 9 := fun pc =>
  if h : pc.val < 9 then
    rawPrecisionBlock binaryCopyProgram 0 (by decide) rawPrecisionCopyD 9 ⟨pc.val,h⟩
  else if h : pc.val < 18 then
    rawPrecisionBlock binaryCopyProgram 9 (by decide) rawPrecisionCopyN 18 ⟨pc.val-9,by omega⟩
  else if h : pc.val < 27 then
    rawPrecisionBlock binaryCopyProgram 18 (by decide) rawPrecisionCopyBound 27 ⟨pc.val-18,by omega⟩
  else if pc.val = 27 then .push 5 false 55
  else if h : pc.val < 64 then
    rawPrecisionBlock binarySignedLeProgram 28 (by decide) rawPrecisionCompare 64 ⟨pc.val-28,by omega⟩
  else if pc.val = 64 then .pop 6 92 65 92
  else if pc.val = 65 then .push 3 false 66
  else if pc.val = 66 then .push 5 true 67
  else if h : pc.val < 85 then
    rawPrecisionBlock binaryStackAddProgram 67 (by decide) rawPrecisionAdd 85 ⟨pc.val-67,by omega⟩
  else if pc.val = 85 then .pop 4 88 86 87
  else if pc.val = 86 then .push 5 false 85
  else if pc.val = 87 then .push 5 true 85
  else if pc.val = 88 then .pop 5 91 89 90
  else if pc.val = 89 then .push 2 false 88
  else if pc.val = 90 then .push 2 true 88
  else if pc.val = 91 then paidJump 9
  else .halt

def rawPrecisionBoundTape (ds : List Bool) (k : ℕ) : List Bool := List.replicate k false++ds

def rawPrecisionCount (nn : Bool) (ns ds : List Bool) : ℕ :=
  rationalPrecisionBits ((binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ))

def binaryRawPrecisionInput (nn : Bool) (ns ds : List Bool) : BitStackConfig 93 9 :=
  ⟨0,![nn::ns,ds,[],[],[],[],[],[],[]]⟩
def binaryRawPrecisionOutput (nn : Bool) (ns ds : List Bool) : BitStackConfig 93 9 :=
  let k := rawPrecisionCount nn ns ds
  ⟨92,![nn::ns,ds,k.bits,rawPrecisionBoundTape ds k,[],[],[],[],[]]⟩

def binaryRawPrecisionBudget (ns ds : List Bool) : ℕ := 256*(ns.length+ds.length+1)^2

def BinaryRawPrecisionContract : Prop :=
  ∀ (nn : Bool) (ns ds : List Bool), 0 < binaryLSBValue ds →
    let k := rawPrecisionCount nn ns ds
    let fuel := binaryRawPrecisionBudget ns ds
    let input := binaryRawPrecisionInput nn ns ds
    let run := bitStackRun binaryRawPrecisionProgram fuel input
    run = binaryRawPrecisionOutput nn ns ds ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = k.bits ∧
    run.tapes 3 = rawPrecisionBoundTape ds k ∧
    binaryLSBValue (run.tapes 2) = k ∧
    binaryLSBValue (run.tapes 3) = binaryLSBValue ds*2^k ∧
    k ≤ ns.length ∧ (run.tapes 2).length = k.size ∧ (run.tapes 3).length = ds.length+k ∧
    (binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) ≤ (2 : ℚ)^k ∧
    (∀ j : ℕ, j < k → (2 : ℚ)^j < (binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)) ∧
    (∀ i : Fin 9, 4 ≤ i.val → run.tapes i = []) ∧
    binaryRawPrecisionProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryRawPrecisionProgram (fuel+extra) input =
      binaryRawPrecisionOutput nn ns ds) ∧
    (∀ j, (bitStackRun binaryRawPrecisionProgram j input).tapes 8 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryRawPrecisionProgram j input) ≤
      ns.length+ds.length+1+fuel)

def RawPrecisionAllIntConsumer : Prop :=
  ∀ (N : ℤ) (D : ℕ), 0 < D →
    let k := rationalPrecisionBits ((N : ℚ)/(D : ℚ))
    let run := bitStackRun binaryRawPrecisionProgram
      (binaryRawPrecisionBudget N.natAbs.bits D.bits)
      (binaryRawPrecisionInput (decide (N<0)) N.natAbs.bits D.bits)
    run.tapes 2 = k.bits ∧ binaryLSBValue (run.tapes 3) = D*2^k ∧ k ≤ N.natAbs.size

def BinaryRawPrecisionPackage : Prop := BinaryRawPrecisionContract ∧ RawPrecisionAllIntConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
