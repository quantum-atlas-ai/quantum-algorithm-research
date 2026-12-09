import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMulModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
set_option backward.isDefEq.respectTransparency false
/-! In-place body of the original integer square-root bisection. Three copies,
four existing unsigned products and one comparison select the next low bit;
the denominator scale is physically doubled. Low/scale padding is retained,
not silently normalized. Initialization, repeated calls and final high are
separate obligations of the complete bisection producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def bisectionStepPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 405) : Fin s ↪ Fin 405 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 405 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def bisectionStepCopyL : Fin 3 ↪ Fin 16 := ⟨![2,4,11],by decide⟩
def bisectionStepCopyM : Fin 3 ↪ Fin 16 := ⟨![4,5,11],by decide⟩
def bisectionStepCopyF : Fin 3 ↪ Fin 16 := ⟨![3,5,11],by decide⟩
def bisectionStepMulM : Fin 8 ↪ Fin 16 := ⟨![5,4,12,6,13,14,11,15],by decide⟩
def bisectionStepMulLeft : Fin 8 ↪ Fin 16 := ⟨![6,1,12,8,13,14,11,15],by decide⟩
def bisectionStepMulF : Fin 8 ↪ Fin 16 := ⟨![5,3,12,7,13,14,11,15],by decide⟩
def bisectionStepMulRight : Fin 8 ↪ Fin 16 := ⟨![7,0,12,9,13,14,11,15],by decide⟩
def bisectionStepCompare : Fin 3 ↪ Fin 16 := ⟨![8,9,10],by decide⟩

def bisectionStepBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 405) (ports : Fin k ↪ Fin 16)
    (next : Fin 405) (i : Fin s) : BitStackInstruction 405 17 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (bisectionStepPC offset h) (reservedPorts ports) instr

def binaryBisectionStepProgram : Fin 405 → BitStackInstruction 405 17 := fun pc =>
  if h : pc.val < 9 then
    bisectionStepBlock binaryCopyProgram 0 (by decide) bisectionStepCopyL 9 ⟨pc.val,h⟩
  else if pc.val = 9 then .push 4 true 10
  else if pc.val = 10 then .push 3 false 11
  else if h : pc.val < 20 then
    bisectionStepBlock binaryCopyProgram 11 (by decide) bisectionStepCopyM 20 ⟨pc.val-11,by omega⟩
  else if h : pc.val < 109 then
    bisectionStepBlock binaryStackMulProgram 20 (by decide) bisectionStepMulM 109 ⟨pc.val-20,by omega⟩
  else if h : pc.val < 198 then
    bisectionStepBlock binaryStackMulProgram 109 (by decide) bisectionStepMulLeft 198 ⟨pc.val-109,by omega⟩
  else if h : pc.val < 207 then
    bisectionStepBlock binaryCopyProgram 198 (by decide) bisectionStepCopyF 207 ⟨pc.val-198,by omega⟩
  else if h : pc.val < 296 then
    bisectionStepBlock binaryStackMulProgram 207 (by decide) bisectionStepMulF 296 ⟨pc.val-207,by omega⟩
  else if h : pc.val < 385 then
    bisectionStepBlock binaryStackMulProgram 296 (by decide) bisectionStepMulRight 385 ⟨pc.val-296,by omega⟩
  else if h : pc.val < 400 then
    bisectionStepBlock binaryUnsignedLeProgram 385 (by decide) bisectionStepCompare 400 ⟨pc.val-385,by omega⟩
  else if pc.val = 400 then .pop 10 401 401 402
  else if pc.val = 401 then .push 2 false 403
  else if pc.val = 402 then .push 2 true 403
  else if pc.val = 403 then .pop 4 404 403 403
  else .halt

def bisectionStepFlag (ns ds ls fs : List Bool) : Bool :=
  decide ((2*binaryLSBValue ls+1)^2*binaryLSBValue ds ≤
    binaryLSBValue ns*(2*binaryLSBValue fs)^2)

def binaryBisectionStepInput (ns ds ls fs : List Bool) : BitStackConfig 405 17 :=
  ⟨0,![ns,ds,ls,fs,[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryBisectionStepOutput (ns ds ls fs : List Bool) : BitStackConfig 405 17 :=
  ⟨404,![ns,ds,bisectionStepFlag ns ds ls fs::ls,false::fs,[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryBisectionStepBudget (ns ds ls fs : List Bool) : ℕ :=
  4096*(ns.length+ds.length+ls.length+fs.length+1)^2

def BinaryBisectionStepContract : Prop :=
  ∀ (ns ds ls fs : List Bool),
    let l := binaryLSBValue ls
    let f := binaryLSBValue fs
    let test := bisectionStepFlag ns ds ls fs
    let fuel := binaryBisectionStepBudget ns ds ls fs
    let input := binaryBisectionStepInput ns ds ls fs
    let run := bitStackRun binaryBisectionStepProgram fuel input
    run = binaryBisectionStepOutput ns ds ls fs ∧
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧
    run.tapes 2 = test::ls ∧ run.tapes 3 = false::fs ∧
    binaryLSBValue (run.tapes 2) = (if test then 2*l+1 else 2*l) ∧
    binaryLSBValue (run.tapes 3) = 2*f ∧
    (run.tapes 2).length = ls.length+1 ∧ (run.tapes 3).length = fs.length+1 ∧
    (∀ i : Fin 17, 4 ≤ i.val → run.tapes i = []) ∧
    binaryBisectionStepProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryBisectionStepProgram (fuel+extra) input =
      binaryBisectionStepOutput ns ds ls fs) ∧
    (∀ j, (bitStackRun binaryBisectionStepProgram j input).tapes 16 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryBisectionStepProgram j input) ≤
      ns.length+ds.length+ls.length+fs.length+fuel)

def BisectionStepAllNatConsumer : Prop :=
  ∀ (N D L F : ℕ),
    let run := bitStackRun binaryBisectionStepProgram
      (binaryBisectionStepBudget N.bits D.bits L.bits F.bits)
      (binaryBisectionStepInput N.bits D.bits L.bits F.bits)
    binaryLSBValue (run.tapes 2) =
      (if (2*L+1)^2*D ≤ N*(2*F)^2 then 2*L+1 else 2*L) ∧
    binaryLSBValue (run.tapes 3) = 2*F

def BinaryBisectionStepPackage : Prop := BinaryBisectionStepContract ∧ BisectionStepAllNatConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
