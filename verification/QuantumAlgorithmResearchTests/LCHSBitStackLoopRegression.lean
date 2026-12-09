import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSigned
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMulModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
set_option backward.isDefEq.respectTransparency false
/-! Independent full execution contracts and real program boundary consumers. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Qatlib.Tests.LCHSBitStackLoop
open QuantumAlgorithmResearch.LCHSCommutatorScaling QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
open QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly

/-- G60: actual finite assembly, earliest local exit, charged continuation, branch and storage. -/
def G60 : Prop :=
  (∀ (blocks K : ℕ) (sizes arities : Fin blocks → ℕ)
    (body : (b : Fin blocks) → Fin (sizes b) → BitStackInstruction (sizes b) (arities b))
    (ports : (b : Fin blocks) → Fin (arities b) ↪ Fin K)
    (onHalt : (b : Fin blocks) → Fin (sizes b) →
      BitStackInstruction (∑ a, sizes a) (K+1)) (b : Fin blocks),
    FragmentSpec (body b) (assemble sizes arities body ports onHalt)
      (blockEmbedding sizes b) (ports b) (onHalt b)) ∧
  (∀ (p S k K : ℕ) (P : Fin p → BitStackInstruction p k)
    (R : Fin S → BitStackInstruction S (K+1))
    (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (onHalt : Fin p → BitStackInstruction S (K+1)),
    FragmentSpec P R pc port onHalt →
    ∀ (x : BitStackConfig p k) (frame : Fin K → List Bool) (budget : ℕ),
      P (bitStackRun P budget x).pc = .halt →
      ∃ steps ≤ budget,
        bitStackRun R steps (embedFragment pc port x frame) =
          embedFragment pc port (bitStackRun P budget x) frame ∧
        (∀ j, j < steps → P (bitStackRun P j x).pc ≠ .halt)) ∧
  (∀ (p S k K : ℕ) (P : Fin p → BitStackInstruction p k)
    (R : Fin S → BitStackInstruction S (K+1))
    (pc : Fin p ↪ Fin S) (port : Fin k ↪ Fin K)
    (onHalt : Fin p → BitStackInstruction S (K+1)),
    FragmentSpec P R pc port onHalt →
    ∀ (x : BitStackConfig p k) (frame : Fin K → List Bool) (budget : ℕ) (target : Fin S),
      P (bitStackRun P budget x).pc = .halt →
      onHalt (bitStackRun P budget x).pc = paidJump target →
      ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
        bitStackRun R steps (embedFragment pc port x frame) =
          ⟨target, Fin.snoc (framedTapes port (bitStackRun P budget x).tapes frame) []⟩) ∧
  (∀ (S K : ℕ) (R : Fin S → BitStackInstruction S (K+1))
    (pc empty zero one : Fin S) (i : Fin K) (frame : Fin K → List Bool),
    R pc = .pop i.castSucc empty zero one →
    bitStackRun R 1 ⟨pc,Fin.snoc frame []⟩ =
      match frame i with
      | [] => ⟨empty,Fin.snoc frame []⟩
      | b :: tail => ⟨if b then one else zero,Fin.snoc (Function.update frame i tail) []⟩) ∧
  (∀ (S K : ℕ) (R : Fin S → BitStackInstruction S (K+1)), NoPushFresh R →
    ∀ (x : BitStackConfig S (K+1)), x.tapes (Fin.last K) = [] →
      ∀ steps : ℕ,
        (bitStackRun R steps x).tapes (Fin.last K) = [] ∧
        bitStackStoredBits (bitStackRun R steps x) ≤ bitStackStoredBits x + steps)

/-- G61: actual finite-control multiplication with canonical output and paid continuations. -/
def G61 : Prop :=
∀ xs ys : List Bool,
    let a := binaryLSBValue xs
    let b := binaryLSBValue ys
    let budget := 64 * (xs.length + ys.length + 1)^2
    let run := bitStackRun binaryStackMulProgram budget (binaryStackMulInput xs ys)
    run = binaryStackMulOutput xs ys ∧
    binaryLSBValue (run.tapes 3) = a*b ∧
    (run.tapes 3).length = (a*b).size ∧
    (binaryLSBValue (run.tapes 3) : ℤ) =
      (rawScheduleCall .mul (a : ℤ) (b : ℤ)).value ∧
    binaryStackMulProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryStackMulProgram (budget+extra) (binaryStackMulInput xs ys) =
        binaryStackMulOutput xs ys) ∧
    (∀ k : ℕ,
      (bitStackRun binaryStackMulProgram k (binaryStackMulInput xs ys)).tapes 7 = []) ∧
    (∀ k : ℕ, k ≤ budget →
      bitStackStoredBits (bitStackRun binaryStackMulProgram k
        (binaryStackMulInput xs ys)) ≤ xs.length+ys.length+budget)

/-- G62: actual signed ADD/SUB with complete integer payload semantics. -/
def G62 : Prop :=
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

example :
    let out := bitStackRun binaryStackMulProgram 256 (binaryStackMulInput [true,true] [true,false,true])
    out.pc = 88 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [true,false,true] ∧
      out.tapes 2 = [] ∧ out.tapes 3 = [true,true,true,true] ∧ out.tapes 4 = [] ∧
      out.tapes 5 = [] ∧ out.tapes 6 = [] ∧ out.tapes 7 = [] := by decide

example :
    let out := bitStackRun binaryStackMulProgram 64 (binaryStackMulInput [] [])
    out.pc = 88 ∧ ∀ i : Fin 8, out.tapes i = [] := by decide

example :
    let out := bitStackRun binaryStackMulProgram 128 (binaryStackMulInput [false,false,false] [true])
    out.pc = 88 ∧ out.tapes 1 = [true] ∧ out.tapes 3 = [] ∧ out.tapes 7 = [] := by decide

example :
    let out := bitStackRun binarySignedArithmeticProgram 100 (binarySignedArithmeticInput false false true [true,true] [true,false,true])
    out.pc = 18 ∧ out.tapes 5 = [true,false,true] ∧ (∀ i : Fin 8, i ≠ 5 → out.tapes i = []) := by decide

example :
    let out := bitStackRun binarySignedArithmeticProgram 100 (binarySignedArithmeticInput true true true [true,true] [true,false,true])
    out.pc = 18 ∧ out.tapes 5 = [false,false,true] ∧ (∀ i : Fin 8, i ≠ 5 → out.tapes i = []) := by decide

example :
    let out := bitStackRun binarySignedArithmeticProgram 100 (binarySignedArithmeticInput false true true [false,false] [])
    out.pc = 18 ∧ out.tapes 5 = [false] ∧ (∀ i : Fin 8, i ≠ 5 → out.tapes i = []) := by decide

example :
    let out := bitStackRun binarySignedArithmeticProgram 100 (binarySignedArithmeticInput true false false [true,false,true] [true,true])
    out.pc = 18 ∧ out.tapes 5 = [false,false,true] ∧ (∀ i : Fin 8, i ≠ 5 → out.tapes i = []) := by decide

/-- The finite assembler's control transfer itself executes an actual pop. -/
example :
    let sizes : Fin 2 → ℕ := fun _ => 2
    let arities : Fin 2 → ℕ := fun _ => 1
    let body : (b : Fin 2) → Fin (sizes b) → BitStackInstruction (sizes b) (arities b) :=
      fun _ => ![.push 0 true 1, .halt]
    let ports : (b : Fin 2) → Fin (arities b) ↪ Fin 1 := fun _ => Function.Embedding.refl _
    let onHalt : (b : Fin 2) → Fin (sizes b) → BitStackInstruction (∑ a, sizes a) 2 :=
      fun b _ => if b = 0 then paidJump (blockEmbedding sizes 1 0) else .halt
    let program := assemble sizes arities body ports onHalt
    let out := bitStackRun program 10 ⟨blockEmbedding sizes 0 0, ![[],[]]⟩
    out.pc = blockEmbedding sizes 1 1 ∧ out.tapes 0 = [true,true] ∧ out.tapes 1 = [] := by decide

example : G60 := binary_stack_assembly_execution

example : G61 := binary_stack_multiplication_execution

example : G62 := binary_stack_signed_arithmetic_execution

end Qatlib.Tests.LCHSBitStackLoop
