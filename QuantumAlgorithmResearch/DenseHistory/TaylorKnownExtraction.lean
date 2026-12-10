import QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteInputEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite extraction of actual known tags from the chronological query syntax.
Extraction is total finite list processing. It is a semantic replacement only
after the actual query count has been proved zero. The reconstruction theorem
then proves equality of the entire original word with the extracted known
word, rather than interpreting discarded queries as free operations.

The final specialization extracts the actual fully substituted rational-input
Pauli evolution. Its legality, exact known-gate count and complete matrix are
inherited from the same instructions, with arbitrary dummy oracle. No external
control, fixed-alphabet compiler or amplitude-estimation result is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorKnownExtraction

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Finite projection only. A discarded query is not claimed to be identity. -/
def knownTag {N : ℕ} : TaylorQueryInstructions.Instruction N →
    Option (TaylorFiniteInstructions.Instruction N)
  | .known tag => some tag
  | .forward => none
  | .backward => none

def extractKnown {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) :
    List (TaylorFiniteInstructions.Instruction N) := word.filterMap knownTag

/-- Exact fee of the extracted tags, even when the input contains queries.
No semantic claim is made here for such inputs. -/
theorem extractKnown_length {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) :
    (extractKnown word).length = TaylorQueryInstructions.gateCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    dsimp only [extractKnown] at ih
    cases g <;> simpa [extractKnown, knownTag, TaylorQueryInstructions.gateCount] using ih

theorem extractKnown_length_compiled {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N)) :
    (extractKnown word).length = adjointGateCount (TaylorQueryInstructions.compile word) := by
  rw [TaylorQueryInstructions.compiled_gateCount, extractKnown_length]

theorem counts_zero_of_queryCount_zero {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : TaylorQueryInstructions.queryCount word = 0) :
    TaylorQueryInstructions.forwardCount word = 0 ∧
      TaylorQueryInstructions.backwardCount word = 0 := by
  exact Nat.add_eq_zero_iff.mp hzero

theorem queryCount_zero_of_compiled {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : adjointQueryCount (TaylorQueryInstructions.compile word) = 0) :
    TaylorQueryInstructions.queryCount word = 0 := by
  simpa only [TaylorQueryInstructions.compiled_queryCount,
    TaylorQueryInstructions.queryCount] using hzero

/-- The whole original chronological list is recovered, not merely its
matrix or its cost. Both paid query constructors are excluded by raw counts. -/
theorem reconstruct_of_direction_counts_zero {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N))
    (hf : TaylorQueryInstructions.forwardCount word = 0)
    (hb : TaylorQueryInstructions.backwardCount word = 0) :
    word = (extractKnown word).map TaylorQueryInstructions.Instruction.known := by
  revert hf hb
  induction word with
  | nil => intro _ _; rfl
  | cons g word ih =>
    intro hf hb
    cases g with
    | known tag =>
      simp only [TaylorQueryInstructions.forwardCount] at hf
      simp only [TaylorQueryInstructions.backwardCount] at hb
      simpa only [extractKnown, List.filterMap_cons, knownTag, List.map_cons] using
        congrArg (List.cons (TaylorQueryInstructions.Instruction.known tag)) (ih hf hb)
    | forward =>
      simp only [TaylorQueryInstructions.forwardCount] at hf
      omega
    | backward =>
      simp only [TaylorQueryInstructions.backwardCount] at hb
      omega

theorem reconstruct_of_queryCount_zero {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : TaylorQueryInstructions.queryCount word = 0) :
    word = (extractKnown word).map TaylorQueryInstructions.Instruction.known := by
  obtain ⟨hf, hb⟩ := counts_zero_of_queryCount_zero word hzero
  exact reconstruct_of_direction_counts_zero word hf hb

theorem reconstruct_of_compiled_queryCount_zero {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : adjointQueryCount (TaylorQueryInstructions.compile word) = 0) :
    word = (extractKnown word).map TaylorQueryInstructions.Instruction.known :=
  reconstruct_of_queryCount_zero word (queryCount_zero_of_compiled word hzero)

theorem known_mem_of_mem_extractKnown {N : ℕ}
    (word : List (TaylorQueryInstructions.Instruction N))
    (tag : TaylorFiniteInstructions.Instruction N) (htag : tag ∈ extractKnown word) :
    TaylorQueryInstructions.Instruction.known tag ∈ word := by
  obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp htag
  cases g with
  | known d =>
    have hd : d = tag := Option.some.inj he
    subst d
    exact hg
  | forward => cases he
  | backward => cases he

/-- Gatewise legality is preserved without any query-count premise: every
retained tag was literally a legal known tag in the original list. -/
theorem extractKnown_legal {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (hw : TaylorQueryInstructions.Legal word) :
    reflectionLegal ((extractKnown word).map TaylorFiniteInstructions.interpret) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  exact hw (.known tag) (known_mem_of_mem_extractKnown word tag htag)

/-- Complete compiled gate list, with the same reverse for product order.
The zero-count premise is essential. -/
theorem compile_extractKnown {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : TaylorQueryInstructions.queryCount word = 0) :
    TaylorQueryInstructions.compile word =
      (extractKnown word).reverse.map
        (fun tag => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate
          (reflectionGateMatrix (TaylorFiniteInstructions.interpret tag))) := by
  calc
    _ = TaylorQueryInstructions.compile
        ((extractKnown word).map TaylorQueryInstructions.Instruction.known) :=
      congrArg TaylorQueryInstructions.compile (reconstruct_of_queryCount_zero word hzero)
    _ = _ := by
      simp only [TaylorQueryInstructions.compile, List.map_reverse, List.map_map,
        Function.comp_def, TaylorQueryInstructions.interpret]

/-- No property of O is needed: the actual list contains no query at all. -/
theorem evaluate_extractKnown {N : ℕ} (O : Matrix (Reg N) (Reg N) ℂ)
    (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : TaylorQueryInstructions.queryCount word = 0) :
    evaluate O (TaylorQueryInstructions.compile word) =
      reflectionProgramMatrix ((extractKnown word).map TaylorFiniteInstructions.interpret) := by
  calc
    _ = evaluate O (TaylorQueryInstructions.compile
        ((extractKnown word).map TaylorQueryInstructions.Instruction.known)) :=
      congrArg (fun w => evaluate O (TaylorQueryInstructions.compile w))
        (reconstruct_of_queryCount_zero word hzero)
    _ = _ := TaylorQueryInstructions.evaluate_known O _

theorem evaluate_extractKnown_of_compiled {N : ℕ} (O : Matrix (Reg N) (Reg N) ℂ)
    (word : List (TaylorQueryInstructions.Instruction N))
    (hzero : adjointQueryCount (TaylorQueryInstructions.compile word) = 0) :
    evaluate O (TaylorQueryInstructions.compile word) =
      reflectionProgramMatrix ((extractKnown word).map TaylorFiniteInstructions.interpret) :=
  evaluate_extractKnown O word (queryCount_zero_of_compiled word hzero)

/-- The concrete rational-input evolution is now a real finite known-tag
list, on exactly the original evolution's complete physical wire layout. -/
def pauliInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    List (TaylorFiniteInstructions.Instruction
      (PauliFiniteInputEvolution.wireCount n R hRn T s h J)) :=
  extractKnown (PauliFiniteInputEvolution.instructions n R hRn T s h J)

theorem pauli_queryCount_zero (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    TaylorQueryInstructions.queryCount
      (PauliFiniteInputEvolution.instructions n R hRn T s h J) = 0 :=
  queryCount_zero_of_compiled _
    (PauliFiniteInputEvolution.instructions_resources n R hRn T s h J).1

theorem pauli_reconstruct (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    PauliFiniteInputEvolution.instructions n R hRn T s h J =
      (pauliInstructions n R hRn T s h J).map TaylorQueryInstructions.Instruction.known :=
  reconstruct_of_queryCount_zero _ (pauli_queryCount_zero n R hRn T s h J)

theorem pauli_direction_counts_zero (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    TaylorQueryInstructions.forwardCount
      (PauliFiniteInputEvolution.instructions n R hRn T s h J) = 0 ∧
      TaylorQueryInstructions.backwardCount
        (PauliFiniteInputEvolution.instructions n R hRn T s h J) = 0 :=
  counts_zero_of_queryCount_zero _ (pauli_queryCount_zero n R hRn T s h J)

theorem pauli_legal (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((pauliInstructions n R hRn T s h J).map
      TaylorFiniteInstructions.interpret) :=
  extractKnown_legal _ (PauliFiniteInputEvolution.instructions_legal n R hRn T s h J)

theorem pauli_length (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    (pauliInstructions n R hRn T s h J).length =
      adjointGateCount (TaylorQueryInstructions.compile
        (PauliFiniteInputEvolution.instructions n R hRn T s h J)) :=
  extractKnown_length_compiled _

theorem pauli_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    QueryCount (reflectionCompile ((pauliInstructions n R hRn T s h J).map
      TaylorFiniteInstructions.interpret)) = 0 ∧
      GateCount (reflectionCompile ((pauliInstructions n R hRn T s h J).map
        TaylorFiniteInstructions.interpret)) =
        adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  refine ⟨queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, List.length_map, pauli_length]

theorem pauli_evaluate (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (O : Matrix (Reg (PauliFiniteInputEvolution.wireCount n R hRn T s h J))
      (Reg (PauliFiniteInputEvolution.wireCount n R hRn T s h J)) ℂ) :
    evaluate O (TaylorQueryInstructions.compile
      (PauliFiniteInputEvolution.instructions n R hRn T s h J)) =
      reflectionProgramMatrix ((pauliInstructions n R hRn T s h J).map
        TaylorFiniteInstructions.interpret) :=
  evaluate_extractKnown O _ (pauli_queryCount_zero n R hRn T s h J)

/-- The extracted finite ordinary word has the exact actual evolution matrix,
not just an equal compressed corner or an equal query cost. -/
theorem pauli_matrix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    reflectionProgramMatrix ((pauliInstructions n R hRn T s h J).map
      TaylorFiniteInstructions.interpret) =
      PauliFiniteInputEvolution.evolutionMatrix n R hRn T s h J := by
  rw [PauliFiniteInputEvolution.evolutionMatrix_evaluate]
  exact (pauli_evaluate n R hRn T s h J 1).symm

/-- The actual ordinary known-tag word directly inherits the complete
original-cut output theorem, with every old and appended wire retained. -/
theorem pauli_original_hamiltonian_consumer (n R : ℕ) (hRn : R ≤ n)
    (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (reflectionProgramMatrix ((pauliInstructions n R hRn T s h J).map
          TaylorFiniteInstructions.interpret) *ᵥ
        PauliFiniteInputEvolution.embedState n R hRn T s h J ψ -
        PauliFiniteInputEvolution.embedState n R hRn T s h J
          (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ) *ᵥ ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec ψ‖ := by
  rw [pauli_matrix]
  exact PauliFiniteInputEvolution.original_hamiltonian_consumer n R hRn T s h J ψ

end QuantumAlgorithmResearch.DenseHistory.TaylorKnownExtraction
