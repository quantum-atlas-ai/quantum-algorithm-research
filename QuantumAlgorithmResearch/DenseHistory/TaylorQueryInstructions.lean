import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-!
Finite chronological syntax for known local tags and two paid query directions.

Only interpretation/compilation uses matrices. The supplied oracle is absent
from every known tag and from the compiler's arguments. Both forward and
backward remain paid query instructions; controlled access is not constructed.

Frozen evaluate reads product order. Accordingly compile reverses the physical
chronological word before interpreting its tags. Count identities hold for raw
words. The matrix-adjoint theorem additionally checks known-gate legality:
raw finite syntax permits an aliased CNOT, which cannot be treated as a
self-adjoint unitary without its distinct-wire premise.

This does not compile rational rotations to a fixed alphabet or provide a
Boolean DAG, SELECT/OAA/AE consumer, or classical machine-time bound.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions

open Matrix Qatlib

inductive Instruction (N : ℕ) where
  | known (tag : TaylorFiniteInstructions.Instruction N)
  | forward
  | backward
  deriving DecidableEq, Repr

def instructionAdjoint {N : ℕ} : Instruction N → Instruction N
  | .known tag => .known (TaylorFiniteInstructions.instructionAdjoint tag)
  | .forward => .backward
  | .backward => .forward

/-- Literal physical inverse: reverse the actual finite word and adjoint its tags. -/
def wordAdjoint {N : ℕ} (word : List (Instruction N)) : List (Instruction N) :=
  word.reverse.map instructionAdjoint

def forwardCount {N : ℕ} : List (Instruction N) → ℕ
  | [] => 0
  | .known _ :: word => forwardCount word
  | .forward :: word => forwardCount word + 1
  | .backward :: word => forwardCount word

def backwardCount {N : ℕ} : List (Instruction N) → ℕ
  | [] => 0
  | .known _ :: word => backwardCount word
  | .forward :: word => backwardCount word
  | .backward :: word => backwardCount word + 1

def queryCount {N : ℕ} (word : List (Instruction N)) : ℕ :=
  forwardCount word + backwardCount word

def gateCount {N : ℕ} : List (Instruction N) → ℕ
  | [] => 0
  | .known _ :: word => gateCount word + 1
  | .forward :: word => gateCount word
  | .backward :: word => gateCount word

open scoped Classical

/-- The oracle is represented solely by the two query constructors. -/
noncomputable def interpret {N : ℕ} : Instruction N → AdjointStep (Reg N)
  | .known tag => .gate (reflectionGateMatrix (TaylorFiniteInstructions.interpret tag))
  | .forward => .forward
  | .backward => .backward

/-- Chronological finite input becomes a product-order Frozen word. -/
noncomputable def compile {N : ℕ} (word : List (Instruction N)) :
    List (AdjointStep (Reg N)) :=
  word.reverse.map interpret

def LegalInstruction {N : ℕ} : Instruction N → Prop
  | .known tag => reflectionGateLegal (TaylorFiniteInstructions.interpret tag)
  | .forward => True
  | .backward => True

def Legal {N : ℕ} (word : List (Instruction N)) : Prop :=
  ∀ g ∈ word, LegalInstruction g

/-- Existing local-word legality supplies the new known-tag premise directly. -/
theorem legal_known {N : ℕ} (word : List (TaylorFiniteInstructions.Instruction N))
    (hw : reflectionLegal (word.map TaylorFiniteInstructions.interpret)) :
    Legal (word.map Instruction.known) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  exact hw (TaylorFiniteInstructions.interpret tag) (List.mem_map.mpr ⟨tag, htag, rfl⟩)

theorem wordAdjoint_cons {N : ℕ} (g : Instruction N) (word : List (Instruction N)) :
    wordAdjoint (g :: word) = wordAdjoint word ++ [instructionAdjoint g] := by
  simp [wordAdjoint]

theorem wordAdjoint_length {N : ℕ} (word : List (Instruction N)) :
    (wordAdjoint word).length = word.length := by
  simp [wordAdjoint]

theorem forwardCount_append {N : ℕ} (word tail : List (Instruction N)) :
    forwardCount (word ++ tail) = forwardCount word + forwardCount tail := by
  induction word with
  | nil => simp [forwardCount]
  | cons g word ih =>
    cases g <;> simp [forwardCount, ih, Nat.add_assoc, Nat.add_comm 1]

theorem backwardCount_append {N : ℕ} (word tail : List (Instruction N)) :
    backwardCount (word ++ tail) = backwardCount word + backwardCount tail := by
  induction word with
  | nil => simp [backwardCount]
  | cons g word ih =>
    cases g <;> simp [backwardCount, ih, Nat.add_assoc, Nat.add_comm 1]

theorem gateCount_append {N : ℕ} (word tail : List (Instruction N)) :
    gateCount (word ++ tail) = gateCount word + gateCount tail := by
  induction word with
  | nil => simp [gateCount]
  | cons g word ih =>
    cases g <;> simp [gateCount, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Literal adjoints exchange the two separately paid directions. -/
theorem forwardCount_wordAdjoint {N : ℕ} (word : List (Instruction N)) :
    forwardCount (wordAdjoint word) = backwardCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g <;> simp only [wordAdjoint_cons, forwardCount_append, instructionAdjoint,
      forwardCount, backwardCount, ih, Nat.add_zero, Nat.zero_add]

theorem backwardCount_wordAdjoint {N : ℕ} (word : List (Instruction N)) :
    backwardCount (wordAdjoint word) = forwardCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g <;> simp only [wordAdjoint_cons, backwardCount_append, instructionAdjoint,
      forwardCount, backwardCount, ih, Nat.add_zero, Nat.zero_add]

theorem queryCount_wordAdjoint {N : ℕ} (word : List (Instruction N)) :
    queryCount (wordAdjoint word) = queryCount word := by
  simp only [queryCount, forwardCount_wordAdjoint, backwardCount_wordAdjoint, Nat.add_comm]

theorem gateCount_wordAdjoint {N : ℕ} (word : List (Instruction N)) :
    gateCount (wordAdjoint word) = gateCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g <;> simp only [wordAdjoint_cons, gateCount_append, instructionAdjoint,
      gateCount, ih, Nat.add_zero, Nat.zero_add]

theorem compile_cons {N : ℕ} (g : Instruction N) (word : List (Instruction N)) :
    compile (g :: word) = compile word ++ [interpret g] := by
  simp [compile]

theorem compile_append {N : ℕ} (word tail : List (Instruction N)) :
    compile (word ++ tail) = compile tail ++ compile word := by
  simp [compile]

theorem compile_length {N : ℕ} (word : List (Instruction N)) :
    (compile word).length = word.length := by
  simp [compile]

/-- Both actual query constructors are charged exactly once; order reversal is free of loss. -/
theorem compiled_queryCount {N : ℕ} (word : List (Instruction N)) :
    adjointQueryCount (compile word) = forwardCount word + backwardCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    rw [compile_cons, adjointQueryCount_append, ih]
    cases g <;> simp [interpret, adjointQueryCount, forwardCount, backwardCount,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem compiled_gateCount {N : ℕ} (word : List (Instruction N)) :
    adjointGateCount (compile word) = gateCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    rw [compile_cons, adjointGateCount_append, ih]
    cases g <;> simp [interpret, adjointGateCount, gateCount]

/-- Appending physical words composes their operators in the opposite product order. -/
theorem evaluate_compile_append {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ)
    (word tail : List (Instruction N)) :
    evaluate U (compile (word ++ tail)) =
      evaluate U (compile tail) * evaluate U (compile word) := by
  rw [compile_append, evaluate_append]

theorem interpret_instructionAdjoint {N : ℕ} (g : Instruction N)
    (hg : LegalInstruction g) :
    interpret (instructionAdjoint g) = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointInstruction (interpret g) := by
  cases g with
  | known tag =>
    change Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
        (reflectionGateMatrix
          (TaylorFiniteInstructions.interpret (TaylorFiniteInstructions.instructionAdjoint tag))) =
      Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate ((reflectionGateMatrix (TaylorFiniteInstructions.interpret tag))ᴴ)
    rw [TaylorFiniteInstructions.interpret_adjoint, reflectionGateAdjoint_matrix _ hg]
  | forward => rfl
  | backward => rfl

private theorem adjointCircuit_eq_reverse_map {H : Type*} (word : List (AdjointStep H)) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit word = word.reverse.map Qatlib.Concepts.CoherentSim.CoherentOAA.adjointInstruction := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simp only [Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, ih]

/-- The literal finite inverse compiles to the actual Frozen circuit adjoint. -/
theorem compile_wordAdjoint {N : ℕ} (word : List (Instruction N)) (hw : Legal word) :
    compile (wordAdjoint word) = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (compile word) := by
  have hm : word.map (fun g => interpret (instructionAdjoint g)) =
      word.map (fun g => Qatlib.Concepts.CoherentSim.CoherentOAA.adjointInstruction (interpret g)) :=
    List.map_congr_left (fun g hg => interpret_instructionAdjoint g (hw g hg))
  simpa only [compile, wordAdjoint, adjointCircuit_eq_reverse_map,
    ← List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def] using hm

/-- No oracle unitarity premise is needed for this exact adjoint identity. -/
theorem evaluate_wordAdjoint {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ)
    (word : List (Instruction N)) (hw : Legal word) :
    evaluate U (compile (wordAdjoint word)) = (evaluate U (compile word))ᴴ := by
  rw [compile_wordAdjoint word hw, evaluate_adjointCircuit]

/-- Pure known-tag words retain the previously proved head-first local semantics. -/
theorem evaluate_known {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ)
    (word : List (TaylorFiniteInstructions.Instruction N)) :
    evaluate U (compile (word.map Instruction.known)) =
      reflectionProgramMatrix (word.map TaylorFiniteInstructions.interpret) := by
  induction word with
  | nil => rfl
  | cons tag word ih =>
    simp only [List.map_cons, compile_cons, evaluate_append, evaluate, interpret,
      instructionMatrix, Matrix.mul_one, reflectionProgramMatrix, ih]

/-- Run connection for existing preparation/Boolean words, without adding any queries. -/
theorem run_known {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ)
    (word : List (TaylorFiniteInstructions.Instruction N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    Run 1 (reflectionCompile (word.map TaylorFiniteInstructions.interpret)) ψ =
      ApplyGate (evaluate U (compile (word.map Instruction.known))) ψ := by
  rw [evaluate_known, run_reflectionCompile]

/-- Actual known-tag legality supplies gatewise validity for later OAA consumers. -/
theorem compile_wellFormed {N : ℕ} (word : List (Instruction N)) (hw : Legal word) :
    WellFormedAdjointCircuit (compile word) := by
  intro V hV
  obtain ⟨g, hg, he⟩ := List.mem_map.mp hV
  have hlegal := hw g (List.mem_reverse.mp hg)
  cases g with
  | known tag =>
    simp only [interpret, Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate.injEq] at he
    subst V
    exact reflectionGateMatrix_mem_unitary hlegal
  | forward => cases he
  | backward => cases he

theorem evaluate_unitary {N : ℕ} (word : List (Instruction N)) (hw : Legal word)
    (U : Matrix (Reg N) (Reg N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg N) ℂ) :
    evaluate U (compile word) ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  (compile_wellFormed word hw).evaluate_unitary hU

end QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
