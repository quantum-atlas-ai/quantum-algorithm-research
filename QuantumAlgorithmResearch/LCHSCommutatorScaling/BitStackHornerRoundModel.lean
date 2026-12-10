import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionPairModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
set_option backward.isDefEq.respectTransparency false
/-! A single machine rounds a supplied integer Horner record at supplied
unsigned scale F. It copies sources and scale, physically writes scale signs,
multiplies both numerators, then divides the generated tapes with one shared
divisor. It does not generate the original record or F from phase parameters. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def hornerRoundPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 864) : Fin s ↪ Fin 864 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 864 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def hornerCopyXPorts : Fin 3 ↪ Fin 21 := ⟨![0,6,10],by decide⟩
def hornerCopyYPorts : Fin 3 ↪ Fin 21 := ⟨![1,6,10],by decide⟩
def hornerCopyScalePorts : Fin 3 ↪ Fin 21 := ⟨![3,7,10],by decide⟩
def hornerMulXPorts : Fin 9 ↪ Fin 21 := ⟨![6,7,10,8,11,12,13,14,15],by decide⟩
def hornerMulYPorts : Fin 9 ↪ Fin 21 := ⟨![6,7,10,9,11,12,13,14,15],by decide⟩
def hornerDivisionPorts : Fin 18 ↪ Fin 21 :=
  ⟨![8,9,2,4,5,6,7,10,11,12,13,14,15,16,17,18,19,20],by decide⟩

def hornerRoundBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 864) (ports : Fin k ↪ Fin 21)
    (next : Fin 864) (i : Fin s) : BitStackInstruction 864 22 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (hornerRoundPC offset h) (reservedPorts ports) instr

def binaryHornerRoundProgram : Fin 864 → BitStackInstruction 864 22 := fun pc =>
  if h : pc.val < 9 then
    hornerRoundBlock binaryCopyProgram 0 (by decide) hornerCopyXPorts 9 ⟨pc.val,h⟩
  else if h : pc.val < 18 then
    hornerRoundBlock binaryCopyProgram 9 (by decide) hornerCopyScalePorts 18 ⟨pc.val-9,by omega⟩
  else if pc.val = 18 then .push 7 false 19
  else if h : pc.val < 208 then
    hornerRoundBlock binarySignedMulProgram 19 (by decide) hornerMulXPorts 208 ⟨pc.val-19,by omega⟩
  else if h : pc.val < 217 then
    hornerRoundBlock binaryCopyProgram 208 (by decide) hornerCopyYPorts 217 ⟨pc.val-208,by omega⟩
  else if h : pc.val < 226 then
    hornerRoundBlock binaryCopyProgram 217 (by decide) hornerCopyScalePorts 226 ⟨pc.val-217,by omega⟩
  else if pc.val = 226 then .push 7 false 227
  else if h : pc.val < 416 then
    hornerRoundBlock binarySignedMulProgram 227 (by decide) hornerMulYPorts 416 ⟨pc.val-227,by omega⟩
  else if h : pc.val < 863 then
    hornerRoundBlock binaryDivisionPairProgram 416 (by decide) hornerDivisionPorts 863 ⟨pc.val-416,by omega⟩
  else .halt


def binaryHornerRoundInput (nx ny : Bool) (xs ys ds fs : List Bool) :
    BitStackConfig 864 22 :=
  ⟨0, ![nx::xs,ny::ys,ds,fs,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Mathematical output specification; the actual program creates both quotients. -/
def binaryHornerRoundOutput (nx ny : Bool) (xs ys ds fs : List Bool) (a b : ℤ) :
    BitStackConfig 864 22 :=
  ⟨863, ![nx::xs,ny::ys,ds,fs,decide (a<0)::a.natAbs.bits,
    decide (b<0)::b.natAbs.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Physical input-length budget, including four copies, two scale-sign writes,
two multiplications and a shared division pair, with all seven paid exits. -/
def binaryHornerRoundBudget (xs ys ds fs : List Bool) : ℕ :=
  80*((xs.length+fs.length+1)^2+(ys.length+fs.length+1)^2) +
    128*(xs.length+ys.length+2*fs.length+2)*(ds.length+1) +
    9*(xs.length+ys.length)+18*fs.length+2*ds.length+192

def BinaryHornerRoundContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ds fs : List Bool), 0 < binaryLSBValue ds →
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let f := binaryLSBValue fs
    let d := binaryLSBValue ds
    let a := x*(f : ℤ)/(d : ℤ)
    let b := y*(f : ℤ)/(d : ℤ)
    let fuel := binaryHornerRoundBudget xs ys ds fs
    let input := binaryHornerRoundInput nx ny xs ys ds fs
    let run := bitStackRun binaryHornerRoundProgram fuel input
    run = binaryHornerRoundOutput nx ny xs ys ds fs a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧
    run.tapes 2 = ds ∧ run.tapes 3 = fs ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) = (a,b) ∧
    (run.tapes 4).length = 1+a.natAbs.size ∧
    (run.tapes 5).length = 1+b.natAbs.size ∧
    (∀ i : Fin 22, 6 ≤ i.val → run.tapes i = []) ∧
    binaryHornerRoundProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryHornerRoundProgram (fuel+extra) input =
      binaryHornerRoundOutput nx ny xs ys ds fs a b) ∧
    (∀ k : ℕ, (bitStackRun binaryHornerRoundProgram k input).tapes 21 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryHornerRoundProgram k input) ≤
        xs.length+ys.length+ds.length+fs.length+2+fuel)

/-- Canonical signed coordinates with arbitrary physical scale/divisor tapes.
Forming the supplied source encodings is not included as a free instruction. -/
def BinaryHornerRoundAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (ds fs : List Bool), 0 < binaryLSBValue ds →
    let nx := decide (x<0)
    let ny := decide (y<0)
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let a := x*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
    let b := y*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
    let run := bitStackRun binaryHornerRoundProgram (binaryHornerRoundBudget xs ys ds fs)
      (binaryHornerRoundInput nx ny xs ys ds fs)
    run = binaryHornerRoundOutput nx ny xs ys ds fs a b ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) = (a,b)

def BinaryHornerRoundPackage : Prop :=
  BinaryHornerRoundContract ∧ BinaryHornerRoundAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
