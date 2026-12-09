import QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
import Qatlib.Concepts.QsvtCore.QueryLowerBound.SubroutineExpansion
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QsvtCore.QueryLowerBound

/-!
Physical source substitution inside the existing finite chronological syntax.
Every forward query expands to the actual supplied finite known word, and
every backward query to that word's literal reversed finite adjoint. The
constructor never calls an oracle matrix. No wire permutation or control
operation is added; source and outer word act on the same N wires.

Compilation is the actual Frozen substituteAdjointCircuit with the compiled
known source body. Its matrix semantics are then consumed directly. Source
gate legality is needed for the literal adjoint compilation; legality of the
outer known gates is separately needed for physical gatewise legality.
Both query directions pay the complete source-word length. No approximation
or successful-source law is supplied by a caller.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorSourceSubstitution

open Matrix Qatlib

def knownWord {N : ℕ} (word : List (TaylorFiniteInstructions.Instruction N)) :
    List (TaylorQueryInstructions.Instruction N) := word.map TaylorQueryInstructions.Instruction.known

/-- Actual finite expansion, in chronological order. -/
def substituteStep {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N)) :
    TaylorQueryInstructions.Instruction N → List (TaylorQueryInstructions.Instruction N)
  | .known tag => [.known tag]
  | .forward => knownWord sourceWord
  | .backward => knownWord (TaylorFiniteInstructions.wordAdjoint sourceWord)

def substitute {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (word : List (TaylorQueryInstructions.Instruction N)) :
    List (TaylorQueryInstructions.Instruction N) := word.flatMap (substituteStep sourceWord)

theorem substitute_nil {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N)) :
    substitute sourceWord []=[] := rfl

theorem substitute_cons {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (g : TaylorQueryInstructions.Instruction N) (word : List (TaylorQueryInstructions.Instruction N)) :
    substitute sourceWord (g::word)=substituteStep sourceWord g ++ substitute sourceWord word := rfl

theorem substitute_append {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (word tail : List (TaylorQueryInstructions.Instruction N)) :
    substitute sourceWord (word++tail)=substitute sourceWord word++substitute sourceWord tail :=
  List.flatMap_append

/-- The finite local inverse and the query-word literal inverse are identical. -/
theorem knownWord_adjoint {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N)) :
    knownWord (TaylorFiniteInstructions.wordAdjoint sourceWord)=
      TaylorQueryInstructions.wordAdjoint (knownWord sourceWord) := by
  simp only [knownWord,TaylorFiniteInstructions.wordAdjoint,TaylorQueryInstructions.wordAdjoint,
    List.map_reverse,List.map_map,Function.comp_def,TaylorQueryInstructions.instructionAdjoint]

theorem source_adjoint_legal {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret)) :
    reflectionLegal ((TaylorFiniteInstructions.wordAdjoint sourceWord).map
      TaylorFiniteInstructions.interpret) := by
  rw [TaylorFiniteInstructions.interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ hs

theorem substituteStep_legal {N : ℕ}
    (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret))
    (g : TaylorQueryInstructions.Instruction N) (hg : TaylorQueryInstructions.LegalInstruction g) :
    TaylorQueryInstructions.Legal (substituteStep sourceWord g) := by
  cases g with
  | known tag =>
    intro d hd
    have he : d=TaylorQueryInstructions.Instruction.known tag := by simpa [substituteStep] using hd
    subst d
    exact hg
  | forward => exact TaylorQueryInstructions.legal_known sourceWord hs
  | backward => exact TaylorQueryInstructions.legal_known _ (source_adjoint_legal sourceWord hs)

theorem substitute_legal {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret))
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word) :
    TaylorQueryInstructions.Legal (substitute sourceWord word) := by
  intro g hg
  obtain ⟨d,hd,hg⟩ := List.mem_flatMap.mp hg
  exact substituteStep_legal sourceWord hs d (hw d hd) g hg

theorem compile_source_adjoint {N : ℕ}
    (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret)) :
    TaylorQueryInstructions.compile (knownWord (TaylorFiniteInstructions.wordAdjoint sourceWord))=
      adjointCircuit (TaylorQueryInstructions.compile (knownWord sourceWord)) := by
  rw [knownWord_adjoint]
  exact TaylorQueryInstructions.compile_wordAdjoint _ (TaylorQueryInstructions.legal_known sourceWord hs)

theorem compile_substituteStep {N : ℕ}
    (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret))
    (g : TaylorQueryInstructions.Instruction N) :
    TaylorQueryInstructions.compile (substituteStep sourceWord g)=
      substituteAdjointCircuit (TaylorQueryInstructions.compile (knownWord sourceWord))
        [TaylorQueryInstructions.interpret g] := by
  cases g with
  | known tag => rfl
  | forward => simp [substituteStep,TaylorQueryInstructions.interpret,substituteAdjointCircuit]
  | backward =>
    rw [show substituteStep sourceWord .backward=
      knownWord (TaylorFiniteInstructions.wordAdjoint sourceWord) from rfl,compile_source_adjoint sourceWord hs]
    simp [TaylorQueryInstructions.interpret,substituteAdjointCircuit]

/-- Exact complete compiled list, with Frozen's product-order substitution.
Chronological flattening is not confused with the compiled product order. -/
theorem compile_substitute {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret))
    (word : List (TaylorQueryInstructions.Instruction N)) :
    TaylorQueryInstructions.compile (substitute sourceWord word)=
      substituteAdjointCircuit (TaylorQueryInstructions.compile (knownWord sourceWord))
        (TaylorQueryInstructions.compile word) := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    rw [substitute_cons,TaylorQueryInstructions.compile_append,ih,TaylorQueryInstructions.compile_cons,
      (substitute_adjoint_syntax_laws (TaylorQueryInstructions.compile (knownWord sourceWord))
        (TaylorQueryInstructions.compile word) [TaylorQueryInstructions.interpret g]).1,
      compile_substituteStep sourceWord hs g]

/-- Proof-side name for the actual interpretation of the given source word. -/
noncomputable def sourceMatrix {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N)) :
    Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (sourceWord.map TaylorFiniteInstructions.interpret)

theorem sourceMatrix_unitary {N : ℕ}
    (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret)) :
    sourceMatrix sourceWord ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  reflectionProgramMatrix_unitary _ hs

/-- The outer program uses precisely the interpreted actual finite source.
O is unused by the completely known expanded word and may be any matrix. -/
theorem evaluate_substitute {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret))
    (word : List (TaylorQueryInstructions.Instruction N))
    (O : Matrix (Reg N) (Reg N) ℂ) :
    evaluate O (TaylorQueryInstructions.compile (substitute sourceWord word))=
      evaluate (sourceMatrix sourceWord) (TaylorQueryInstructions.compile word) := by
  rw [compile_substitute sourceWord hs]
  have he := (substitute_adjoint_evaluate_cost O
    (TaylorQueryInstructions.compile (knownWord sourceWord)) (TaylorQueryInstructions.compile word)).1
  dsimp only [knownWord] at he
  rw [TaylorQueryInstructions.evaluate_known] at he
  exact he

private theorem known_counts {N : ℕ} (word : List (TaylorFiniteInstructions.Instruction N)) :
    TaylorQueryInstructions.forwardCount (knownWord word)=0 ∧
      TaylorQueryInstructions.backwardCount (knownWord word)=0 ∧
      TaylorQueryInstructions.gateCount (knownWord word)=word.length := by
  induction word with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons g word ih =>
    simp only [knownWord,List.map_cons,TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount,TaylorQueryInstructions.gateCount,List.length_cons]
    exact ⟨ih.1,ih.2.1,congrArg (fun j : ℕ => j+1) ih.2.2⟩

/-- Both old directions are removed, and each direction contributes the full
same length of actual source gates. This is a pure raw-syntax identity. -/
theorem substitute_counts {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (word : List (TaylorQueryInstructions.Instruction N)) :
    TaylorQueryInstructions.forwardCount (substitute sourceWord word)=0 ∧
      TaylorQueryInstructions.backwardCount (substitute sourceWord word)=0 ∧
      TaylorQueryInstructions.gateCount (substitute sourceWord word)=
        TaylorQueryInstructions.gateCount word+
          (TaylorQueryInstructions.forwardCount word+TaylorQueryInstructions.backwardCount word)*sourceWord.length := by
  have hs := known_counts sourceWord
  have ha := known_counts (TaylorFiniteInstructions.wordAdjoint sourceWord)
  induction word with
  | nil => simp [substitute,TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount,TaylorQueryInstructions.gateCount]
  | cons g word ih =>
    rw [substitute_cons]
    cases g <;>
      simp [substituteStep,TaylorQueryInstructions.forwardCount_append,
        TaylorQueryInstructions.backwardCount_append,TaylorQueryInstructions.gateCount_append,
        TaylorQueryInstructions.forwardCount,TaylorQueryInstructions.backwardCount,TaylorQueryInstructions.gateCount,
        ih.1,ih.2.1,ih.2.2,hs.1,hs.2.1,hs.2.2,ha.1,ha.2.1,ha.2.2,
        TaylorFiniteInstructions.wordAdjoint_length] <;> ring

/-- No remaining oracle calls; all original known gates and all forward and
backward source bodies are charged in the same expanded word. -/
theorem compiled_resources {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (word : List (TaylorQueryInstructions.Instruction N)) :
    adjointQueryCount (TaylorQueryInstructions.compile (substitute sourceWord word))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (substitute sourceWord word))=
        adjointGateCount (TaylorQueryInstructions.compile word)+
          adjointQueryCount (TaylorQueryInstructions.compile word)*sourceWord.length := by
  have hc := substitute_counts sourceWord word
  simp only [TaylorQueryInstructions.compiled_queryCount,TaylorQueryInstructions.compiled_gateCount,
    hc.1,hc.2.1,hc.2.2,Nat.zero_add,and_self]

/-- Whole expanded finite word is physically unitary, from actual gatewise
legality of the supplied known source and original known outer tags. -/
theorem expanded_unitary {N : ℕ} (sourceWord : List (TaylorFiniteInstructions.Instruction N))
    (hs : reflectionLegal (sourceWord.map TaylorFiniteInstructions.interpret))
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word)
    (O : Matrix (Reg N) (Reg N) ℂ) :
    evaluate O (TaylorQueryInstructions.compile (substitute sourceWord word)) ∈
      Matrix.unitaryGroup (Reg N) ℂ := by
  rw [evaluate_substitute sourceWord hs]
  exact TaylorQueryInstructions.evaluate_unitary word hw (sourceMatrix sourceWord)
    (sourceMatrix_unitary sourceWord hs)

end QuantumAlgorithmResearch.DenseHistory.TaylorSourceSubstitution
