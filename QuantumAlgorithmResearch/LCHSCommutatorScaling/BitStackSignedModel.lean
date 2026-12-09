import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmeticModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompositionModel
import Mathlib.Tactic
/-! Finite signed arithmetic with physical sign handling and paid continuations.

One actual finite program handles signed ADD and SUB by choosing one of two
initial control states. Both input tapes physically contain sign :: magnitude.
Magnitude bits are LSB-first, arbitrarily padded, with empty and negative-zero
inputs allowed. Output is the canonical sign-and-magnitude representation;
zero always has the one-bit tape [false].

Tapes: X=0, Y=1, scratch=2, Xcopy=3, Ycopy=4, result=5, savedSign=6,
freshTransfer=7. The same-sign path calls G59 ADD. The opposite-sign path
executes G47 COPY twice, compares the copies using G57, consumes the comparison
bit, and calls G59 SUB on the original magnitudes in the proved larger-first
orientation. No comparison destroys an operand needed by the later subtraction.

The 106 real control states are: controller 0--18; COPY-X 19--27;
COPY-Y 28--36; unsigned comparison 37--51; ADD 52--69;
SUB X-Y 70--87; SUB Y-X 88--105. Each embedded halt is replaced by one charged
pop from the always-empty fresh tape 7. Static port names and control embeddings
are compilation data; no runtime whole-stack permutation is performed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition

/-- Static control embedding. No data arithmetic instruction is introduced. -/
def signedArithmeticPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 106) : Fin s ↪ Fin 106 :=
  ⟨fun i => ⟨offset+i.val, by omega⟩, by intro i j hij; apply Fin.ext; have hv := congrArg Fin.val hij; change offset+i.val = offset+j.val at hv; omega⟩

def signedCopyXPorts : Fin 3 ↪ Fin 8 := ⟨![0,3,2], by decide⟩
def signedCopyYPorts : Fin 3 ↪ Fin 8 := ⟨![1,4,2], by decide⟩
def signedComparePorts : Fin 3 ↪ Fin 8 := ⟨![3,4,5], by decide⟩
def signedForwardArithmeticPorts : Fin 4 ↪ Fin 8 := ⟨![0,1,2,5], by decide⟩
def signedReverseArithmeticPorts : Fin 4 ↪ Fin 8 := ⟨![1,0,2,5], by decide⟩

/-- Every terminal instruction of a component makes one paid continuation
transition. The normal push/pop instructions retain their single-bit meaning. -/
def signedArithmeticBlock {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ) (h : offset+s ≤ 106)
    (ports : Fin k ↪ Fin 8) (next : Fin 106) (i : Fin s) : BitStackInstruction 106 8 :=
  match P i with
  | .halt => .pop 7 next next next
  | instr => mapInstruction (signedArithmeticPC offset h) ports instr

/-- States 0 and 1 are the ADD/SUB entries. States 2--5 finish reading physical
signs. States 6--9 physically save the first sign and select the same/opposite
sign path (SUB flips the interpretation of Y's sign in finite control).
State 10 consumes the actual comparison bit. States 11/12 consume the saved
sign, with 12 reversing it for Y-X. States 13--17 emit a canonical result sign;
negative zero is detected by an actual pop of the output, and a nonempty
output's low bit is physically restored before the negative sign is pushed. -/
def signedArithmeticController : Fin 19 → BitStackInstruction 106 8 :=
  ![.pop 0 2 2 3,
    .pop 0 4 4 5,
    .pop 1 6 6 8,
    .pop 1 9 9 7,
    .pop 1 8 8 6,
    .pop 1 7 7 9,
    .push 6 false 52,
    .push 6 true 52,
    .push 6 false 19,
    .push 6 true 19,
    .pop 5 70 70 88,
    .pop 6 13 13 14,
    .pop 6 14 14 13,
    .push 5 false 18,
    .pop 5 13 15 16,
    .push 5 false 17,
    .push 5 true 17,
    .push 5 true 18,
    .halt]

def binarySignedArithmeticProgram : Fin 106 → BitStackInstruction 106 8 := fun pc =>
  if h0 : pc.val < 19 then signedArithmeticController ⟨pc.val,h0⟩
  else if h1 : pc.val < 28 then
    signedArithmeticBlock binaryCopyProgram 19 (by decide) signedCopyXPorts 28
      ⟨pc.val-19, by omega⟩
  else if h2 : pc.val < 37 then
    signedArithmeticBlock binaryCopyProgram 28 (by decide) signedCopyYPorts 37
      ⟨pc.val-28, by omega⟩
  else if h3 : pc.val < 52 then
    signedArithmeticBlock binaryUnsignedLeProgram 37 (by decide) signedComparePorts 10
      ⟨pc.val-37, by omega⟩
  else if h4 : pc.val < 70 then
    signedArithmeticBlock binaryStackAddProgram 52 (by decide) signedForwardArithmeticPorts 11
      ⟨pc.val-52, by omega⟩
  else if h5 : pc.val < 88 then
    signedArithmeticBlock binaryStackSubProgram 70 (by decide) signedForwardArithmeticPorts 11
      ⟨pc.val-70, by omega⟩
  else
    signedArithmeticBlock binaryStackSubProgram 88 (by decide) signedReverseArithmeticPorts 12
      ⟨pc.val-88, by omega⟩

def binarySignedArithmeticInput (sub nx ny : Bool) (xs ys : List Bool) : BitStackConfig 106 8 :=
  ⟨if sub then 1 else 0, ![nx::xs,ny::ys,[],[],[],[],[],[]]⟩

/-- Specification only. Output formation is performed by the actual program. -/
def binarySignedArithmeticOutput (z : ℤ) : BitStackConfig 106 8 :=
  ⟨18, ![[],[],[],[],[],decide (z<0)::z.natAbs.bits,[],[]]⟩

def binarySignedTapeValue (tape : List Bool) : ℤ :=
  binarySignedValue (tape.headD false) tape.tail

/-- Worst-case paid runtime, including two physical sign reads, saving the
sign, both preservation copies, four continuation pops, the comparison read,
actual arithmetic/canonicalization, and at most four final sign operations. -/
def binarySignedArithmeticBudget (xs ys : List Bool) : ℕ :=
  5*(xs.length+ys.length)+7*max xs.length ys.length+22

/-- All signed integer inputs are covered. Unlike G59's unsigned subtraction
consumer, the raw `.sub` bridge has no order premise. Canonical output, complete
cleanup, absorbing halt, and all prefix space are part of the same execution. -/
def BinarySignedArithmeticContract : Prop :=
  ∀ (sub nx ny : Bool) (xs ys : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let z := if sub then x-y else x+y
    let fuel := binarySignedArithmeticBudget xs ys
    let input := binarySignedArithmeticInput sub nx ny xs ys
    let run := bitStackRun binarySignedArithmeticProgram fuel input
    run = binarySignedArithmeticOutput z ∧
    binarySignedTapeValue (run.tapes 5) = z ∧
    (run.tapes 5).length = 1+z.natAbs.size ∧
    (run.tapes 5).headD false = decide (z<0) ∧
    (∀ i : Fin 8, i ≠ 5 → run.tapes i = []) ∧
    binarySignedTapeValue (run.tapes 5) =
      (rawScheduleCall (if sub then .sub else .add) x y).value ∧
    binarySignedArithmeticProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedArithmeticProgram (fuel+extra) input =
        binarySignedArithmeticOutput z) ∧
    (∀ k : ℕ,
      (bitStackRun binarySignedArithmeticProgram k input).tapes 7 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedArithmeticProgram k input) ≤
        13*(xs.length+ys.length)+24)


end QuantumAlgorithmResearch.LCHSCommutatorScaling
