import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionStepModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisectionModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete unsigned numerator bisection producer. The original binary k is
copied into the real clock generator, low/scale start at empty/physically pushed
one, and the same G90 body is repeated. Actual copies/additions produce canonical
low/high after the loop. No clock, endpoints or scale are supplied initially.
The source-only budget is polynomial in physical lengths and decoded k, not in
the bit length of an arbitrary encoded k alone. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def bisectionPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 471) : Fin s ↪ Fin 471 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 471 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def bisectionCopyK : Fin 3 ↪ Fin 21 := ⟨![2,8,9],by decide⟩
def bisectionClock : Fin 3 ↪ Fin 21 := ⟨![8,5,9],by decide⟩
def bisectionBody : Fin 17 ↪ Fin 21 := ⟨![0,1,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20],by decide⟩
def bisectionCopyLow : Fin 3 ↪ Fin 21 := ⟨![3,8,9],by decide⟩
def bisectionAddLow : Fin 4 ↪ Fin 21 := ⟨![3,9,10,6],by decide⟩
def bisectionAddHigh : Fin 4 ↪ Fin 21 := ⟨![8,9,10,7],by decide⟩

def bisectionBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 471) (ports : Fin k ↪ Fin 21)
    (next : Fin 471) (i : Fin s) : BitStackInstruction 471 22 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (bisectionPC offset h) (reservedPorts ports) instr

def binaryBisectionProgram : Fin 471 → BitStackInstruction 471 22 := fun pc =>
  if h : pc.val < 9 then
    bisectionBlock binaryCopyProgram 0 (by decide) bisectionCopyK 9 ⟨pc.val,h⟩
  else if h : pc.val < 17 then
    bisectionBlock binaryClockProgram 9 (by decide) bisectionClock 17 ⟨pc.val-9,by omega⟩
  else if pc.val = 17 then .push 4 true 18
  else if pc.val = 18 then .pop 5 424 19 19
  else if h : pc.val < 424 then
    bisectionBlock binaryBisectionStepProgram 19 (by decide) bisectionBody 18 ⟨pc.val-19,by omega⟩
  else if h : pc.val < 433 then
    bisectionBlock binaryCopyProgram 424 (by decide) bisectionCopyLow 433 ⟨pc.val-424,by omega⟩
  else if h : pc.val < 451 then
    bisectionBlock binaryStackAddProgram 433 (by decide) bisectionAddLow 451 ⟨pc.val-433,by omega⟩
  else if pc.val = 451 then .push 9 true 452
  else if h : pc.val < 470 then
    bisectionBlock binaryStackAddProgram 452 (by decide) bisectionAddHigh 470 ⟨pc.val-452,by omega⟩
  else .halt

def bisectionScaleTape (k : ℕ) : List Bool := List.replicate k false++[true]
def binaryBisectionInput (ns ds ks : List Bool) : BitStackConfig 471 22 :=
  ⟨0,![ns,ds,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryBisectionOutput (ns ds ks : List Bool) (L H : ℕ) : BitStackConfig 471 22 :=
  ⟨470,![ns,ds,ks,[],bisectionScaleTape (binaryLSBValue ks),[],L.bits,H.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryBisectionBudget (ns ds ks : List Bool) : ℕ :=
  let k := binaryLSBValue ks
  65536*(k+1)*(ns.length+ds.length+ks.length+k+2)^2

def BinaryBisectionContract : Prop :=
  ∀ (ns ds ks : List Bool),
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (binaryLSBValue ns : ℤ) (binaryLSBValue ds) k
    let fuel := binaryBisectionBudget ns ds ks
    let input := binaryBisectionInput ns ds ks
    let run := bitStackRun binaryBisectionProgram fuel input
    run = binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat ∧
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 6 = z.low.toNat.bits ∧ run.tapes 7 = z.high.toNat.bits ∧
    run.tapes 4 = bisectionScaleTape k ∧
    (binaryLSBValue (run.tapes 6) : ℤ) = z.low ∧
    (binaryLSBValue (run.tapes 7) : ℤ) = z.high ∧
    binaryLSBValue (run.tapes 4) = 2^k ∧
    (run.tapes 6).length = z.low.toNat.size ∧ (run.tapes 7).length = z.high.toNat.size ∧
    (run.tapes 4).length = k+1 ∧
    (∀ i : Fin 22, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → run.tapes i = []) ∧
    binaryBisectionProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryBisectionProgram (fuel+extra) input =
      binaryBisectionOutput ns ds ks z.low.toNat z.high.toNat) ∧
    (∀ j, (bitStackRun binaryBisectionProgram j input).tapes 21 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryBisectionProgram j input) ≤
      ns.length+ds.length+ks.length+fuel)

def BisectionAllNatConsumer : Prop :=
  ∀ (N D k : ℕ),
    let z := integerDyadicBisection (N : ℤ) D k
    let run := bitStackRun binaryBisectionProgram (binaryBisectionBudget N.bits D.bits k.bits)
      (binaryBisectionInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 6) : ℤ),(binaryLSBValue (run.tapes 7) : ℤ),
      (binaryLSBValue (run.tapes 4) : ℤ)) = (z.low,z.high,z.scale)

/-- The rational bridge requires an actual positive source denominator. It does
not cover zero raw tails merely by using totalized rational division. -/
def BisectionRationalConsumer : Prop :=
  ∀ (N D k : ℕ), 0 < D →
    let run := bitStackRun binaryBisectionProgram (binaryBisectionBudget N.bits D.bits k.bits)
      (binaryBisectionInput N.bits D.bits k.bits)
    0 < binaryLSBValue (run.tapes 4) ∧
    ((binaryLSBValue (run.tapes 6) : ℚ)/(binaryLSBValue (run.tapes 4) : ℚ),
      (binaryLSBValue (run.tapes 7) : ℚ)/(binaryLSBValue (run.tapes 4) : ℚ)) =
      ((rationalSqrtBracket ((N : ℚ)/(D : ℚ)) k).1,
        (rationalSqrtBracket ((N : ℚ)/(D : ℚ)) k).2.1)

def BinaryBisectionPackage : Prop :=
  BinaryBisectionContract ∧ BisectionAllNatConsumer ∧ BisectionRationalConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
