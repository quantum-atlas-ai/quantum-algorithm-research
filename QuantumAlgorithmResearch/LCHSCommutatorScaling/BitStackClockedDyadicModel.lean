import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPairModel
set_option backward.isDefEq.respectTransparency false
/-! One actual machine copies binary precision, generates its unary clock,
and executes both signed divisions. No clock tape is supplied initially.
Original signed numerators and precision are retained literally. Generated
clock is in3, results in4/5, scratch6--11 is reused, outer connector12 is fresh.
Numerator arithmetic and original binary precision computation remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def clockedDyadicPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 109) : Fin s ↪ Fin 109 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij; apply Fin.ext
    have hv := congrArg Fin.val hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def clockedCopyPorts : Fin 3 ↪ Fin 12 := ⟨![2,6,7],by decide⟩
def clockedGeneratePorts : Fin 3 ↪ Fin 12 := ⟨![6,3,7],by decide⟩
def clockedPairPorts : Fin 11 ↪ Fin 12 := ⟨![0,1,3,4,5,6,7,8,9,10,11],by decide⟩

def clockedDyadicBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 109) (port : Fin k ↪ Fin 12)
    (next : Fin 109) (i : Fin s) : BitStackInstruction 109 13 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (clockedDyadicPC offset h) (reservedPorts port) instr

def binaryClockedDyadicProgram : Fin 109 → BitStackInstruction 109 13 := fun pc =>
  if h0 : pc.val < 9 then
    clockedDyadicBlock binaryCopyProgram 0 (by decide) clockedCopyPorts 9 ⟨pc.val,h0⟩
  else if h1 : pc.val < 17 then
    clockedDyadicBlock binaryClockProgram 9 (by decide) clockedGeneratePorts 17
      ⟨pc.val-9,by omega⟩
  else if h2 : pc.val < 108 then
    clockedDyadicBlock binaryDyadicPairProgram 17 (by decide) clockedPairPorts 108
      ⟨pc.val-17,by omega⟩
  else .halt

def binaryClockedDyadicInput (nx ny : Bool) (xs ys ps : List Bool) :
    BitStackConfig 109 13 :=
  ⟨0, ![nx::xs,ny::ys,ps,[],[],[],[],[],[],[],[],[],[]]⟩

def binaryClockedDyadicOutput (nx ny : Bool) (xs ys ps : List Bool) (a b : ℤ) :
    BitStackConfig 109 13 :=
  ⟨108, ![nx::xs,ny::ys,ps,List.replicate (binaryLSBValue ps) true,
    decide (a<0)::a.natAbs.bits,decide (b<0)::b.natAbs.bits,[],[],[],[],[],[],[]]⟩

/-- Copy source precision, generate its clock, execute pair, pay three exits. -/
def binaryClockedDyadicBudget (xs ys ps : List Bool) : ℕ :=
  5*ps.length + binaryClockBudget ps +
    13*(xs.length+ys.length+2*binaryLSBValue ps)+79

def BinaryClockedDyadicContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ps : List Bool),
    let p := binaryLSBValue ps
    let a := binarySignedValue nx xs / (2 : ℤ)^p
    let b := binarySignedValue ny ys / (2 : ℤ)^p
    let fuel := binaryClockedDyadicBudget xs ys ps
    let input := binaryClockedDyadicInput nx ny xs ys ps
    let run := bitStackRun binaryClockedDyadicProgram fuel input
    run = binaryClockedDyadicOutput nx ny xs ys ps a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = ps ∧
    run.tapes 3 = List.replicate p true ∧ (run.tapes 3).length = p ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) = (a,b) ∧
    (run.tapes 4).length = 1+a.natAbs.size ∧
    (run.tapes 5).length = 1+b.natAbs.size ∧
    (∀ i : Fin 13, 6 ≤ i.val → run.tapes i = []) ∧
    binaryClockedDyadicProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryClockedDyadicProgram (fuel+extra) input =
        binaryClockedDyadicOutput nx ny xs ys ps a b) ∧
    (∀ k : ℕ, (bitStackRun binaryClockedDyadicProgram k input).tapes 12 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryClockedDyadicProgram k input) ≤
        xs.length+ys.length+ps.length+2+fuel)

def BinaryClockedDyadicAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (p : ℕ),
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binaryClockedDyadicProgram
      (binaryClockedDyadicBudget xs ys p.bits) (binaryClockedDyadicInput nx ny xs ys p.bits)
    run = binaryClockedDyadicOutput nx ny xs ys p.bits
      (x / (2 : ℤ)^p) (y / (2 : ℤ)^p) ∧
    run.tapes 3 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) =
      (x / (2 : ℤ)^p,y / (2 : ℤ)^p)

def BinaryClockedDyadicPackage : Prop :=
  BinaryClockedDyadicContract ∧ BinaryClockedDyadicAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
