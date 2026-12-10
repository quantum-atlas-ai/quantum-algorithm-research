import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
Computable wire-index placement of the Taylor finite instruction syntax.
Interpretation is exactly the existing Frozen knownWireGateMap list. The
context laws allow arbitrary spectator backgrounds and finite coherent sums
of different backgrounds; no spectator-zero or product-state premise is used.

Placement renames each actual elementary gate and preserves its list length.
The state embedding describes its semantics, not an additional preparation,
reindexing, routing, or free oracle operation.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding

open Qatlib Matrix TaylorFiniteInstructions
open scoped Classical BigOperators

/-- Pure finite data: rename every actual gate wire. -/
def rename {n N : ℕ} (f : Fin n → Fin N) : Instruction n → Instruction N
  | .rotate w z => .rotate (f w) z
  | .cnot c t => .cnot (f c) (f t)
  | .x w => .x (f w)
  | .h w => .h (f w)
  | .t w => .t (f w)
  | .tadj w => .tadj (f w)

def renameWord {n N : ℕ} (f : Fin n → Fin N) (word : List (Instruction n)) :
    List (Instruction N) := word.map (rename f)

theorem interpret_rename {n N : ℕ} (e : Fin n ↪ Fin N) (g : Instruction n) :
    interpret (rename e g) = knownWireGateMap e (interpret g) := by
  cases g <;> rfl

/-- Whole literal list equality, not merely equality of evaluated matrices. -/
theorem interpret_renameWord {n N : ℕ} (e : Fin n ↪ Fin N)
    (word : List (Instruction n)) :
    (renameWord e word).map interpret = (word.map interpret).map (knownWireGateMap e) := by
  simp only [renameWord, List.map_map, Function.comp_def, interpret_rename]

theorem renameWord_length {n N : ℕ} (f : Fin n → Fin N)
    (word : List (Instruction n)) : (renameWord f word).length = word.length := by
  simp only [renameWord, List.length_map]

theorem renameWord_append {n N : ℕ} (f : Fin n → Fin N)
    (left right : List (Instruction n)) :
    renameWord f (left ++ right) = renameWord f left ++ renameWord f right := by
  exact List.map_append

theorem rename_adjoint {n N : ℕ} (f : Fin n → Fin N) (g : Instruction n) :
    rename f (instructionAdjoint g) = instructionAdjoint (rename f g) := by
  cases g <;> rfl

theorem renameWord_wordAdjoint {n N : ℕ} (f : Fin n → Fin N)
    (word : List (Instruction n)) :
    renameWord f (wordAdjoint word) = wordAdjoint (renameWord f word) := by
  simp only [renameWord, wordAdjoint, List.map_reverse, List.map_map,
    Function.comp_def, rename_adjoint]

/-- Injectivity is essential for preserving distinct control/target wires. -/
theorem renameWord_legal {n N : ℕ} (e : Fin n ↪ Fin N)
    (word : List (Instruction n)) (hword : reflectionLegal (word.map interpret)) :
    reflectionLegal ((renameWord e word).map interpret) := by
  rw [interpret_renameWord]
  exact knownWireMapList_legal e _ hword

theorem renameWord_resources {n N : ℕ} (e : Fin n ↪ Fin N)
    (word : List (Instruction n)) (hword : reflectionLegal (word.map interpret)) :
    reflectionLegal ((renameWord e word).map interpret) ∧
      QueryCount (reflectionCompile ((renameWord e word).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((renameWord e word).map interpret)) = word.length := by
  refine ⟨renameWord_legal e word hword, queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, List.length_map, renameWord_length]

theorem context_program {n N : ℕ} (e : Fin n ↪ Fin N) (s : Reg N)
    (word : List (Instruction n)) (hword : reflectionLegal (word.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((renameWord e word).map interpret)) (wireContextEmbed e s ψ) =
      wireContextEmbed e s (Run 1 (reflectionCompile (word.map interpret)) ψ) := by
  rw [interpret_renameWord]
  exact wire_context_program n N e s (word.map interpret) hword ψ

/-- Different spectator backgrounds may occur in the same coherent input. -/
theorem context_program_family {n N : ℕ} (e : Fin n ↪ Fin N)
    (word : List (Instruction n)) (hword : reflectionLegal (word.map interpret))
    (S : Type) [Fintype S] (s : S → Reg N) (ψ : S → Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((renameWord e word).map interpret))
      (∑ t, wireContextEmbed e (s t) (ψ t)) =
      ∑ t, wireContextEmbed e (s t) (Run 1 (reflectionCompile (word.map interpret)) (ψ t)) := by
  rw [interpret_renameWord]
  exact wire_context_program_family n N e (word.map interpret) hword S s ψ

/-- Any proved local clean-work basis transformation transports to the
same renamed elementary word, preserving all outside wire contents. -/
theorem context_basis {n N : ℕ} (e : Fin n ↪ Fin N) (s : Reg N)
    (word : List (Instruction n)) (hword : reflectionLegal (word.map interpret))
    (x y : Reg n)
    (hxy : Run 1 (reflectionCompile (word.map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y) :
    Run 1 (reflectionCompile ((renameWord e word).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s x)) = Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s y) := by
  have h := context_program e s word hword (Qatlib.Foundations.PureStateMath.Ket x)
  rw [hxy] at h
  simpa only [wire_context_ket] using h

/-- Keep raw inputs and all used nodes at their prefix indices, but place
the output flag after a fixed capacity c instead of after the used nodes n. -/
def flagEmbedding (q n c : ℕ) (hn : n ≤ c) : Fin (q+n+1) ↪ Fin (q+c+1) where
  toFun i := if hi : i.val < q+n then ⟨i.val, by omega⟩ else ⟨q+c, by omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp only at hv
    by_cases hi : i.val < q+n <;> by_cases hj : j.val < q+n
    · simp only [dif_pos hi, dif_pos hj] at hv
      exact Fin.ext hv
    · simp only [dif_pos hi, dif_neg hj] at hv
      have := i.isLt
      omega
    · simp only [dif_neg hi, dif_pos hj] at hv
      have := j.isLt
      omega
    · apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega

theorem flagEmbedding_prefix (q n c : ℕ) (hn : n ≤ c) (i : Fin (q+n)) :
    flagEmbedding q n c hn i.castSucc = Fin.castLE (by omega) i.castSucc := by
  apply Fin.ext
  change (if hi : i.val < q+n then
    (⟨i.val, by omega⟩ : Fin (q+c+1)) else ⟨q+c, by omega⟩).val = i.val
  rw [dif_pos i.isLt]

theorem flagEmbedding_flag (q n c : ℕ) (hn : n ≤ c) :
    flagEmbedding q n c hn (Fin.last (q+n)) = Fin.last (q+c) := by
  apply Fin.ext
  change (if hi : q+n < q+n then
    (⟨q+n, by omega⟩ : Fin (q+c+1)) else ⟨q+c, by omega⟩).val = q+c
  rw [dif_neg (Nat.lt_irrefl _)]

end QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
