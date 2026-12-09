import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRoundModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoopModel
set_option backward.isDefEq.respectTransparency false
/-! A single finite program consumes a supplied unrounded integer record and
binary precision/count. It physically produces 2^p, scales and rounds the
record, and passes those same result tapes to the real repeated-square loop.
Record and parameter production remain outside this input boundary. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory

def recordPhasePC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 1876) : Fin s ↪ Fin 1876 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 1876 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def recordPhaseCopyPorts : Fin 3 ↪ Fin 30 := ⟨![3,8,9],by decide⟩
def recordPhaseClockPorts : Fin 3 ↪ Fin 30 := ⟨![8,9,10],by decide⟩
def recordPhaseHornerPorts : Fin 22 ↪ Fin 30 :=
  ⟨![0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],by decide⟩
def recordPhaseLoopPorts : Fin 26 ↪ Fin 30 :=
  ⟨![6,7,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],by decide⟩

def recordPhaseBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1876) (ports : Fin k ↪ Fin 30)
    (next : Fin 1876) (i : Fin s) : BitStackInstruction 1876 31 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (recordPhasePC offset h) (reservedPorts ports) instr

def binaryRecordPhaseProgram : Fin 1876 → BitStackInstruction 1876 31 := fun pc =>
  if h : pc.val < 9 then
    recordPhaseBlock binaryCopyProgram 0 (by decide) recordPhaseCopyPorts 9 ⟨pc.val,h⟩
  else if h : pc.val < 17 then
    recordPhaseBlock binaryClockProgram 9 (by decide) recordPhaseClockPorts 17 ⟨pc.val-9,by omega⟩
  else if pc.val = 17 then .push 5 true 18
  else if pc.val = 18 then .pop 9 20 19 19
  else if pc.val = 19 then .push 5 false 18
  else if h : pc.val < 884 then
    recordPhaseBlock binaryHornerRoundProgram 20 (by decide) recordPhaseHornerPorts 884
      ⟨pc.val-20,by omega⟩
  else if h : pc.val < 1874 then
    recordPhaseBlock binarySquareLoopProgram 884 (by decide) recordPhaseLoopPorts 1874
      ⟨pc.val-884,by omega⟩
  else if pc.val = 1874 then .pop 5 1875 1874 1874
  else .halt

/-- A specification of the scale produced by actual single-bit pushes. -/
def recordPhaseScaleTape (p : ℕ) : List Bool := List.replicate p false ++ [true]

/-- Mathematical seed used to state the cost/result, not a free input tape. -/
def recordPhaseSeed (nx ny : Bool) (xs ys ds ps : List Bool) : ℤ × ℤ :=
  let f : ℕ := 2^(binaryLSBValue ps)
  (binarySignedValue nx xs*(f : ℤ)/(binaryLSBValue ds : ℤ),
   binarySignedValue ny ys*(f : ℤ)/(binaryLSBValue ds : ℤ))

def binaryRecordPhaseInput (nx ny : Bool) (xs ys ds ps ks : List Bool) :
    BitStackConfig 1876 31 :=
  ⟨0, ![nx::xs,ny::ys,ds,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- A full reachable intermediate state: scale is generated, not supplied. -/
def binaryRecordPhaseScaleReady (nx ny : Bool) (xs ys ds ps ks : List Bool) :
    BitStackConfig 1876 31 :=
  ⟨20, ![nx::xs,ny::ys,ds,ps,ks,recordPhaseScaleTape (binaryLSBValue ps),
    [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryRecordPhaseOutput (nx ny : Bool) (xs ys ds ps ks : List Bool) (z : ℤ × ℤ) :
    BitStackConfig 1876 31 :=
  ⟨1875, ![nx::xs,ny::ys,ds,ps,ks,[],decide (z.1<0)::z.1.natAbs.bits,
    decide (z.2<0)::z.2.natAbs.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Full cost includes scale production/deletion, real Horner scaling/rounding,
and the actual repeated-square trajectory. This recursion is a cost spec only. -/
def binaryRecordPhaseBudget (nx ny : Bool) (xs ys ds ps ks : List Bool) : ℕ :=
  let p := binaryLSBValue ps
  let z := recordPhaseSeed nx ny xs ys ds ps
  binaryClockBudget ps+5*ps.length+3*p+16+
    binaryHornerRoundBudget xs ys ds (recordPhaseScaleTape p)+
    binarySquareLoopBudget (decide (z.1<0)) (decide (z.2<0))
      z.1.natAbs.bits z.2.natAbs.bits ps ks

def BinaryRecordPhaseContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ds ps ks : List Bool), 0 < binaryLSBValue ds →
    let p := binaryLSBValue ps
    let k := binaryLSBValue ks
    let seed := recordPhaseSeed nx ny xs ys ds ps
    let z := integerDyadicSquares (2^p) seed k
    let fuel := binaryRecordPhaseBudget nx ny xs ys ds ps ks
    let input := binaryRecordPhaseInput nx ny xs ys ds ps ks
    let run := bitStackRun binaryRecordPhaseProgram fuel input
    run = binaryRecordPhaseOutput nx ny xs ys ds ps ks z ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = ds ∧
    run.tapes 3 = ps ∧ run.tapes 4 = ks ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = z ∧
    (run.tapes 6).length = 1+z.1.natAbs.size ∧
    (run.tapes 7).length = 1+z.2.natAbs.size ∧
    (∀ i : Fin 31, 5 ≤ i.val → i ≠ 6 → i ≠ 7 → run.tapes i = []) ∧
    binaryRecordPhaseProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryRecordPhaseProgram (fuel+extra) input =
      binaryRecordPhaseOutput nx ny xs ys ds ps ks z) ∧
    (∀ t : ℕ, (bitStackRun binaryRecordPhaseProgram t input).tapes 30 = []) ∧
    (∀ t : ℕ, t ≤ fuel →
      bitStackStoredBits (bitStackRun binaryRecordPhaseProgram t input) ≤
        xs.length+ys.length+ds.length+ps.length+ks.length+2+fuel) ∧
    (∃ scaleSteps : ℕ, scaleSteps ≤ binaryClockBudget ps+5*ps.length+2*p+8 ∧
      bitStackRun binaryRecordPhaseProgram scaleSteps input =
        binaryRecordPhaseScaleReady nx ny xs ys ds ps ks)

/-- Original signed coordinates and natural divisor/precision/count are supplied.
Neither the generated scale nor the rounded seed occurs in the input. -/
def BinaryRecordPhaseAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (D p k : ℕ), 0 < D →
    let nx := decide (x<0)
    let ny := decide (y<0)
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let seed := (x*((2^p : ℕ) : ℤ)/(D : ℤ),y*((2^p : ℕ) : ℤ)/(D : ℤ))
    let z := integerDyadicSquares (2^p) seed k
    let run := bitStackRun binaryRecordPhaseProgram
      (binaryRecordPhaseBudget nx ny xs ys D.bits p.bits k.bits)
      (binaryRecordPhaseInput nx ny xs ys D.bits p.bits k.bits)
    run = binaryRecordPhaseOutput nx ny xs ys D.bits p.bits k.bits z ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = z

def BinaryRecordPhasePackage : Prop :=
  BinaryRecordPhaseContract ∧ BinaryRecordPhaseAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
