import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackGeneratedPhaseModel
set_option backward.isDefEq.respectTransparency false
/-! The original unscaled fraction and supplied LCHS s/p go into one program.
A paid prefix copies D and s, generates a real clock and pushes s low zero bits
into the denominator copy. Those same tapes then enter the full phase program.
No normalized rational representation, scaled denominator or record is supplied. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory

def denominatorScalePC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 29) : Fin s ↪ Fin 29 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 29 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩
def denominatorScaleCopyD : Fin 3 ↪ Fin 6 := ⟨![0,2,5],by decide⟩
def denominatorScaleCopyK : Fin 3 ↪ Fin 6 := ⟨![1,3,5],by decide⟩
def denominatorScaleClock : Fin 3 ↪ Fin 6 := ⟨![3,4,5],by decide⟩
def denominatorScaleBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 29) (ports : Fin k ↪ Fin 6)
    (next : Fin 29) (i : Fin s) : BitStackInstruction 29 7 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (denominatorScalePC offset h) (reservedPorts ports) instr

def binaryDenominatorScaleProgram : Fin 29 → BitStackInstruction 29 7 := fun pc =>
  if h : pc.val < 9 then
    denominatorScaleBlock binaryCopyProgram 0 (by decide) denominatorScaleCopyD 9 ⟨pc.val,h⟩
  else if h : pc.val < 18 then
    denominatorScaleBlock binaryCopyProgram 9 (by decide) denominatorScaleCopyK 18 ⟨pc.val-9,by omega⟩
  else if h : pc.val < 26 then
    denominatorScaleBlock binaryClockProgram 18 (by decide) denominatorScaleClock 26 ⟨pc.val-18,by omega⟩
  else if pc.val = 26 then .pop 4 28 27 27
  else if pc.val = 27 then .push 2 false 26
  else .halt

def denominatorScaleTape (ds ks : List Bool) : List Bool :=
  List.replicate (binaryLSBValue ks) false ++ ds

def binaryDenominatorScaleInput (ds ks : List Bool) : BitStackConfig 29 7 :=
  ⟨0,![ds,ks,[],[],[],[],[]]⟩
def binaryDenominatorScaleOutput (ds ks : List Bool) : BitStackConfig 29 7 :=
  ⟨28,![ds,ks,denominatorScaleTape ds ks,[],[],[],[]]⟩
def binaryDenominatorScaleBudget (ds ks : List Bool) : ℕ :=
  5*ds.length+5*ks.length+binaryClockBudget ks+2*binaryLSBValue ks+8

def BinaryDenominatorScaleContract : Prop :=
  ∀ ds ks : List Bool,
    let fuel := binaryDenominatorScaleBudget ds ks
    let input := binaryDenominatorScaleInput ds ks
    let run := bitStackRun binaryDenominatorScaleProgram fuel input
    run = binaryDenominatorScaleOutput ds ks ∧
    run.tapes 0 = ds ∧ run.tapes 1 = ks ∧ run.tapes 2 = denominatorScaleTape ds ks ∧
    binaryLSBValue (run.tapes 2) = binaryLSBValue ds*2^(binaryLSBValue ks) ∧
    (run.tapes 2).length = ds.length+binaryLSBValue ks ∧
    (∀ i : Fin 7, 3 ≤ i.val → run.tapes i = []) ∧
    binaryDenominatorScaleProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryDenominatorScaleProgram (fuel+extra) input =
      binaryDenominatorScaleOutput ds ks) ∧
    (∀ j, (bitStackRun binaryDenominatorScaleProgram j input).tapes 6 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryDenominatorScaleProgram j input) ≤
      ds.length+ks.length+fuel)

def rawPhaseScalePorts : Fin 7 ↪ Fin 35 := ⟨![1,3,4,5,6,7,8],by decide⟩
def rawPhaseRunPorts : Fin 34 ↪ Fin 35 :=
  ⟨![0,4,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34],by decide⟩

def binaryRawGeneratedPhaseProgram : Fin 2938 → BitStackInstruction 2938 36 :=
  seqProgram binaryDenominatorScaleProgram binaryGeneratedPhaseProgram
    rawPhaseScalePorts rawPhaseRunPorts 0

def rawPhaseFrame (nn : Bool) (ns ds ps ks : List Bool) : Fin 35 → List Bool :=
  ![nn::ns,ds,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def binaryRawGeneratedPhaseInput (nn : Bool) (ns ds ps ks : List Bool) : BitStackConfig 2938 36 :=
  seqInput (q:=2909) 0 (rawPhaseFrame nn ns ds ps ks)

def rawPhaseRecord (nn : Bool) (ns ds ps ks : List Bool) : IntegerHornerRecord :=
  integerTaylorRecord (binarySignedValue nn ns)
    (binaryLSBValue ds*2^(binaryLSBValue ks)) (binaryLSBValue ps)
def rawPhaseValue (nn : Bool) (ns ds ps ks : List Bool) : ℤ × ℤ :=
  integerDyadicSquares (2^(binaryLSBValue ps))
    (integerHornerRound (2^(binaryLSBValue ps)) (rawPhaseRecord nn ns ds ps ks))
    (binaryLSBValue ks)
def binaryRawGeneratedPhaseOutput (nn : Bool) (ns ds ps ks : List Bool)
    (z : IntegerHornerRecord) (y : ℤ × ℤ) : BitStackConfig 2938 36 :=
  ⟨2937,![nn::ns,ds,ps,ks,denominatorScaleTape ds ks,[],
    decide (y.1<0)::y.1.natAbs.bits,decide (y.2<0)::y.2.natAbs.bits,[],
    decide (z.re<0)::z.re.natAbs.bits,decide (z.im<0)::z.im.natAbs.bits,z.den.bits,
    [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryRawGeneratedPhaseBudget (nn : Bool) (ns ds ps ks : List Bool) : ℕ :=
  binaryDenominatorScaleBudget ds ks+1+
    binaryGeneratedPhaseBudget nn ns (denominatorScaleTape ds ks) ps ks

def BinaryRawGeneratedPhaseContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool), 0 < binaryLSBValue ds →
    let z := rawPhaseRecord nn ns ds ps ks
    let y := rawPhaseValue nn ns ds ps ks
    let fuel := binaryRawGeneratedPhaseBudget nn ns ds ps ks
    let input := binaryRawGeneratedPhaseInput nn ns ds ps ks
    let run := bitStackRun binaryRawGeneratedPhaseProgram fuel input
    run = binaryRawGeneratedPhaseOutput nn ns ds ps ks z y ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    run.tapes 4 = denominatorScaleTape ds ks ∧
    binaryLSBValue (run.tapes 4) = binaryLSBValue ds*2^(binaryLSBValue ks) ∧
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    run.tapes 9 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 10 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 11 = z.den.bits ∧
    (∀ i : Fin 36, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 6 →
      i ≠ 7 → i ≠ 9 → i ≠ 10 → i ≠ 11 → run.tapes i = []) ∧
    binaryRawGeneratedPhaseProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryRawGeneratedPhaseProgram (fuel+extra) input =
      binaryRawGeneratedPhaseOutput nn ns ds ps ks z y) ∧
    (∀ j, (bitStackRun binaryRawGeneratedPhaseProgram j input).tapes 35 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryRawGeneratedPhaseProgram j input) ≤
      ns.length+ds.length+ps.length+ks.length+1+fuel)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
