module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRaw
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalUniformH

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Coherent interpreter for the emitted Bloch search gates
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits

/-- Address wires are numbered from the low bit. The library equivalence
numbers from the high bit, so reverse the wires before conversion. -/
@[expose] public def rawAddress (m : ℕ) : Reg m ≃ Fin (2^m) :=
  (Equiv.piCongrLeft' (fun _ : Fin m => Bool) Fin.revPerm).trans (bitVecEquiv m)

/-- Basis registers. Only the low word bits and the explicitly used scratch
positions can become nonzero along the emitted tape. -/
public abbrev SearchBasis (m : ℕ) := Reg m × ℕ × (ℕ → Bool)

/-- A real or complex superposition can be supported on the clean register
slice. Complex amplitudes are used for compatibility with the gate library. -/
@[expose] public noncomputable def cleanLift {m : ℕ} (state : Reg m → ℂ) :
    SearchBasis m → ℂ := by
  classical
  exact fun x => if x.2 = (0, fun _ => false) then state x.1 else 0

/-- A diagonal Pauli sign. -/
@[expose] public def wireSign (bit : Bool) : ℂ := if bit then -1 else 1

/-- Read a wire in the basis. Out-of-range address wires are unused. -/
@[expose] public def basisBit {m : ℕ} (wire : SearchWire) (x : SearchBasis m) : Bool :=
  match wire with
  | .address i => if h : i < m then x.1 ⟨i, h⟩ else false
  | .word i => x.2.1.testBit i
  | .scratch i => x.2.2 i

/-- Computational basis permutation for a Pauli X. -/
@[expose] public def basisFlip {m : ℕ} (wire : SearchWire) (x : SearchBasis m) : SearchBasis m :=
  match wire with
  | .address i => if h : i < m then
      (Function.update x.1 ⟨i, h⟩ (!x.1 ⟨i, h⟩), x.2) else x
  | .word i => (x.1, x.2.1 ^^^ (2^i), x.2.2)
  | .scratch i => (x.1, x.2.1, Function.update x.2.2 i (!x.2.2 i))

/-- Computational basis permutation for a Toffoli with distinct target. -/
@[expose] public def basisToffoli {m : ℕ} (c d t : SearchWire) (x : SearchBasis m) : SearchBasis m :=
  if basisBit c x && basisBit d x then basisFlip t x else x

/-- The XOR operation uses the word of the actual material at the compiled
representative address, leaving the address and scratch registers intact. -/
@[expose] public noncomputable def basisRead {m : ℕ} (label : Option (Fin (2^m)))
    (x : SearchBasis m) : SearchBasis m :=
  (x.1, x.2.1 ^^^ materialWord label (representativePoint (rawAddress m x.1)), x.2.2)

/-- Coherent instruction semantics. The two classical opcodes are interpreted
by the measurement and readout layer after the coherent prefix. -/
@[expose] public noncomputable def coherentStep {m : ℕ} (label : Option (Fin (2^m)))
    (state : SearchBasis m → ℂ) (gate : SearchInstruction) : SearchBasis m → ℂ :=
  match gate with
  | .hadamard (.address i) =>
    if h : i < m then
      fun x => (wireGate m ⟨i, h⟩ Hadamard).mulVec (fun y => state (y, x.2)) x.1
    else state
  | .hadamard w =>
    fun x =>
      let y := basisFlip w x
      let a := if basisBit w x then y else x
      let b := if basisBit w x then x else y
      (state a + wireSign (basisBit w x) * state b) * (Real.sqrt 2 : ℂ)⁻¹
  | .flip w => fun x => state (basisFlip w x)
  | .phase w => fun x => wireSign (basisBit w x) * state x
  | .toffoli c d t => fun x => state (basisToffoli c d t x)
  | .rawXor => fun x => state (basisRead label x)
  | .measureAddress | .acceptWordBit _ => state

/-- Execute coherent gates in exactly their emitted order. -/
@[expose] public noncomputable def coherentRun {m : ℕ} (label : Option (Fin (2^m)))
    (tape : List SearchInstruction) (state : SearchBasis m → ℂ) : SearchBasis m → ℂ :=
  tape.foldl (coherentStep label) state

/-- Tape concatenation composes the two actual executions. -/
public theorem coherentRun_append {m : ℕ} (label : Option (Fin (2^m)))
    (a b : List SearchInstruction) (state : SearchBasis m → ℂ) :
    coherentRun label (a ++ b) state = coherentRun label b (coherentRun label a state) :=
  List.foldl_append

/-- The interpreter agrees with the finite gate matrix of an address Hadamard list. -/
private theorem codeH_run {m : ℕ} (label : Option (Fin (2^m))) (cs : List (Fin m))
    (f : SearchBasis m → ℂ) (x : SearchBasis m) :
    coherentRun label (cs.map fun i => .hadamard (.address i.val)) f x =
      (finiteCodeWordMatrix m (thermalUniformHWord cs)).mulVec (fun y => f (y, x.2)) x.1 := by
  induction cs generalizing f x with
  | nil =>
    simp [coherentRun, thermalUniformHWord, finiteCodeWordMatrix]
  | cons i cs ih =>
    simp only [List.map_cons, coherentRun, List.foldl_cons]
    change coherentRun label _ (coherentStep label f (.hadamard (.address i.val))) x = _
    rw [ih, show thermalUniformHWord (i :: cs) = [.h i.val] ++ thermalUniformHWord cs by rfl,
      thermalWordMatrix_append, ← Matrix.mulVec_mulVec]
    simp [coherentStep, finiteCodeWordMatrix, finiteCodeMatrix, i.isLt]

/-- The executed layer on each word/scratch slice is the normalized tensor
Hadamard on all address wires. -/
public theorem uniformIR_execute {m : ℕ} (label : Option (Fin (2^m)))
    (state : SearchBasis m → ℂ) (x : SearchBasis m) :
    coherentRun label (uniformIR m) state x =
      (HadamardN m).mulVec (fun y => state (y, x.2)) x.1 := by
  rw [show uniformIR m = (List.finRange m).map (fun i => .hadamard (.address i.val)) by
    apply List.ext_getElem <;> simp [uniformIR]]
  rw [codeH_run, thermalUniformHWord_all]

/-- A layer of Hadamards preserves clean auxiliary bits. -/
public theorem uniformIR_clean {m : ℕ} (label : Option (Fin (2^m))) (f : Reg m → ℂ) :
    coherentRun label (uniformIR m) (cleanLift f) = cleanLift ((HadamardN m).mulVec f) := by
  classical
  funext x
  rw [uniformIR_execute]
  by_cases hx : x.2 = (0, fun _ => false)
  · simp [cleanLift, hx]
  · simp [cleanLift, hx, Matrix.mulVec, dotProduct]

/-- The mark/load phase uses the actual XOR lookup twice and restores the
workspace exactly. -/
public theorem markIR_execute {m : ℕ} (label : Option (Fin (2^m))) (f : Reg m → ℂ) :
    coherentRun label [.rawXor, .phase (.word 13), .rawXor] (cleanLift f) =
      cleanLift (fun x => wireSign (decide (label = some (rawAddress m x))) * f x) := by
  classical
  funext x
  obtain ⟨a, w, s⟩ := x
  simp only [coherentRun, List.foldl_cons, List.foldl_nil, coherentStep, basisRead,
    materialWord_representative, basisBit, cleanLift]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  split_ifs with h
  · have hw : w = 0 := congrArg Prod.fst h
    subst w
    rw [Nat.zero_xor]
    have hbit := (readRepresentative_mark label (rawAddress m a)).2
    rw [readRepresentative, Nat.zero_xor] at hbit
    rw [hbit]
  · simp

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
