import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedDivisionModel
set_option backward.isDefEq.respectTransparency false
/-! Two signed divisions in one finite program with one retained positive
unsigned divisor. Both input numerators are consumed. The second call frames
the first output; each replaced component halt pays an outer connector pop. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def divisionPairPC (offset : ℕ) (h : offset+223 ≤ 447) : Fin 223 ↪ Fin 447 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 447 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def divisionPairFirstPorts : Fin 15 ↪ Fin 17 :=
  ⟨![0,2,5,3,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def divisionPairSecondPorts : Fin 15 ↪ Fin 17 :=
  ⟨![1,2,5,4,6,7,8,9,10,11,12,13,14,15,16],by decide⟩

def divisionPairBlock (offset : ℕ) (h : offset+223 ≤ 447)
    (ports : Fin 15 ↪ Fin 17) (next : Fin 447) (i : Fin 223) :
    BitStackInstruction 447 18 :=
  match binarySignedDivisionProgram i with
  | .halt => paidJump next
  | instr => mapInstruction (divisionPairPC offset h) (reservedPorts ports) instr

def binaryDivisionPairProgram : Fin 447 → BitStackInstruction 447 18 := fun pc =>
  if h : pc.val < 223 then
    divisionPairBlock 0 (by decide) divisionPairFirstPorts 223 ⟨pc.val,h⟩
  else if h : pc.val < 446 then
    divisionPairBlock 223 (by decide) divisionPairSecondPorts 446 ⟨pc.val-223,by omega⟩
  else .halt

def binaryDivisionPairInput (nx ny : Bool) (xs ys ds : List Bool) :
    BitStackConfig 447 18 :=
  ⟨0,![nx::xs,ny::ys,ds,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryDivisionPairOutput (ds : List Bool) (a b : ℤ) : BitStackConfig 447 18 :=
  ⟨446,![[],[],ds,decide (a<0)::a.natAbs.bits,decide (b<0)::b.natAbs.bits,
    [],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

def binaryDivisionPairBudget (xs ys ds : List Bool) : ℕ :=
  binarySignedDivisionBudget xs ds + binarySignedDivisionBudget ys ds + 2

def BinaryDivisionPairContract : Prop :=
  ∀ (nx ny : Bool) (xs ys ds : List Bool), 0 < binaryLSBValue ds →
    let d := binaryLSBValue ds
    let a := binarySignedValue nx xs / (d : ℤ)
    let b := binarySignedValue ny ys / (d : ℤ)
    let fuel := binaryDivisionPairBudget xs ys ds
    let input := binaryDivisionPairInput nx ny xs ys ds
    let run := bitStackRun binaryDivisionPairProgram fuel input
    run = binaryDivisionPairOutput ds a b ∧
    run.tapes 2 = ds ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (a,b) ∧
    (run.tapes 3).length = 1+a.natAbs.size ∧
    (run.tapes 4).length = 1+b.natAbs.size ∧
    (∀ i : Fin 18, i ≠ 2 → i ≠ 3 → i ≠ 4 → run.tapes i = []) ∧
    binaryDivisionPairProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryDivisionPairProgram (fuel+extra) input =
      binaryDivisionPairOutput ds a b) ∧
    (∀ k : ℕ, (bitStackRun binaryDivisionPairProgram k input).tapes 17 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryDivisionPairProgram k input) ≤
        xs.length+ys.length+ds.length+2+fuel)

def BinaryDivisionPairAllIntConsumer : Prop :=
  ∀ (x y : ℤ) (ds : List Bool), 0 < binaryLSBValue ds →
    let run := bitStackRun binaryDivisionPairProgram
      (binaryDivisionPairBudget x.natAbs.bits y.natAbs.bits ds)
      (binaryDivisionPairInput (decide (x<0)) (decide (y<0))
        x.natAbs.bits y.natAbs.bits ds)
    run = binaryDivisionPairOutput ds (x/(binaryLSBValue ds : ℤ))
      (y/(binaryLSBValue ds : ℤ)) ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (x/(binaryLSBValue ds : ℤ),y/(binaryLSBValue ds : ℤ))

def BinaryDivisionPairPackage : Prop := BinaryDivisionPairContract ∧ BinaryDivisionPairAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
