import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStepModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockModel
import QuantumAlgorithmResearch.DenseHistory.IntegerPhase
set_option backward.isDefEq.respectTransparency false
/-! A single finite program initializes (1,0,1), generates a physical loop
clock from the binary term count, and executes the same Horner body repeatedly.
The record and work recursions below specify outputs and charged instructions;
they are not runtime arithmetic instructions. The program accepts zero divisors
and padded input, and does not provide the Taylor zero-term branch. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory

def hornerLoopPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 976) : Fin s ↪ Fin 976 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 976 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def hornerLoopCopyPorts : Fin 3 ↪ Fin 20 := ⟨![2,19,6],by decide⟩
def hornerLoopClockPorts : Fin 3 ↪ Fin 20 := ⟨![19,18,6],by decide⟩
def hornerLoopBodyPorts : Fin 18 ↪ Fin 20 :=
  ⟨fun i => ⟨i.val,by omega⟩,by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin 20 => x.val) h⟩

def hornerLoopBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 976) (ports : Fin k ↪ Fin 20)
    (next : Fin 976) (i : Fin s) : BitStackInstruction 976 21 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (hornerLoopPC offset h) (reservedPorts ports) instr

def binaryHornerLoopProgram : Fin 976 → BitStackInstruction 976 21 := fun pc =>
  if h : pc.val < 9 then
    hornerLoopBlock binaryCopyProgram 0 (by decide) hornerLoopCopyPorts 9 ⟨pc.val,h⟩
  else if h : pc.val < 17 then
    hornerLoopBlock binaryClockProgram 9 (by decide) hornerLoopClockPorts 17 ⟨pc.val-9,by omega⟩
  else if pc.val = 17 then .push 3 true 18
  else if pc.val = 18 then .push 3 false 19
  else if pc.val = 19 then .push 4 false 20
  else if pc.val = 20 then .push 5 true 21
  else if pc.val = 21 then .pop 18 975 22 22
  else if h : pc.val < 975 then
    hornerLoopBlock binaryHornerStepProgram 22 (by decide) hornerLoopBodyPorts 21
      ⟨pc.val-22,by omega⟩
  else .halt

structure HornerLoopTapes where
  counter : List Bool
  re : List Bool
  im : List Bool
  den : List Bool
  deriving DecidableEq

def hornerLoopSeed (ms : List Bool) : HornerLoopTapes :=
  ⟨ms,[false,true],[false],[true]⟩

def hornerLoopNext (N : ℤ) (D : ℕ) (t : HornerLoopTapes) : HornerLoopTapes :=
  let j := binaryLSBValue t.counter
  let q := j*D*binaryLSBValue t.den
  let a := (q : ℤ)-N*binarySignedTapeValue t.im
  let b := N*binarySignedTapeValue t.re
  ⟨(j-1).bits,decide (a<0)::a.natAbs.bits,decide (b<0)::b.natAbs.bits,q.bits⟩

def hornerLoopTapes (N : ℤ) (D : ℕ) (t : HornerLoopTapes) (n : ℕ) : HornerLoopTapes :=
  (hornerLoopNext N D)^[n] t

def hornerLoopWork (N : ℤ) (D : ℕ) (ns ds : List Bool) (t : HornerLoopTapes) : ℕ → ℕ
  | 0 => 1
  | n+1 => binaryHornerStepBudget ns ds t.counter t.re.tail t.im.tail t.den + 2 +
      hornerLoopWork N D ns ds (hornerLoopNext N D t) n

def binaryHornerLoopBudget (nn : Bool) (ns ds ms : List Bool) : ℕ :=
  5*ms.length+binaryClockBudget ms+8+
    hornerLoopWork (binarySignedValue nn ns) (binaryLSBValue ds) ns ds
      (hornerLoopSeed ms) (binaryLSBValue ms)

def binaryHornerLoopInput (nn : Bool) (ns ds ms : List Bool) : BitStackConfig 976 21 :=
  ⟨0, ![nn::ns,ds,ms,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryHornerLoopOutput (nn : Bool) (ns ds : List Bool) (t : HornerLoopTapes) :
    BitStackConfig 976 21 :=
  ⟨975, ![nn::ns,ds,t.counter,t.re,t.im,t.den,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def BinaryHornerLoopContract : Prop :=
  ∀ (nn : Bool) (ns ds ms : List Bool),
    let N := binarySignedValue nn ns
    let D := binaryLSBValue ds
    let m := binaryLSBValue ms
    let t := hornerLoopTapes N D (hornerLoopSeed ms) m
    let z := integerHornerTail N D 1 m
    let fuel := binaryHornerLoopBudget nn ns ds ms
    let input := binaryHornerLoopInput nn ns ds ms
    let run := bitStackRun binaryHornerLoopProgram fuel input
    run = binaryHornerLoopOutput nn ns ds t ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧
    run.tapes 2 = (if m = 0 then ms else []) ∧
    run.tapes 3 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 4 = decide (z.im<0)::z.im.natAbs.bits ∧
    run.tapes 5 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (z.re,z.im) ∧ binaryLSBValue (run.tapes 5) = z.den ∧
    (∀ i : Fin 21, 6 ≤ i.val → run.tapes i = []) ∧
    binaryHornerLoopProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryHornerLoopProgram (fuel+extra) input =
      binaryHornerLoopOutput nn ns ds t) ∧
    (∀ k : ℕ, (bitStackRun binaryHornerLoopProgram k input).tapes 20 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryHornerLoopProgram k input) ≤
        ns.length+ds.length+ms.length+1+fuel)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
