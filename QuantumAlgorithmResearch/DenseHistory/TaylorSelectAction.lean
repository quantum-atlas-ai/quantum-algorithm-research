import QuantumAlgorithmResearch.DenseHistory.TaylorSelectWord
import QuantumAlgorithmResearch.DenseHistory.TaylorStageAction
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Complete actual SELECT action on one common clean comparison frame. Every
stage consumes the original supplied fixed-port query contract; its action
is derived through TaylorStageAction, not supplied as a stage hypothesis.

The target is arbitrary PREPARE spare work together with the entire bank/data
space. Its coherent state may be dirty and entangled. The chronological stage
list gives the literal left fold W * acc, and the actual equality-padding word
is executed afterwards, also when K=0. No port is manufactured for an empty bank.

No corner, LCU, state-preparation, controlled-access construction, or new cost
ledger is asserted. Counts below are those of TaylorSelectWord.instructions.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorSelectAction

open Matrix
open TaylorFiniteInstructions TaylorInstructionEmbedding TaylorLengthFlags
open TaylorConstantCompare TaylorFlagPhases TaylorComputedControl TaylorStageAction
open TaylorSelectStage TaylorRoutedStage
open scoped Classical BigOperators

/-- One physical comparison input shared by all stage footprints and padding. -/
def commonPrefix (q : ℕ) (x : Reg q) : Reg (compareWidth q) :=
  booleanDAGInput q (20*q+10) 1 x (fun _ => false)

/-- The fixed-capacity injection of any clean graph input has the same clean
capacity-wide prefix. This is proved from the real flagEmbedding addresses. -/
private theorem flagEmbedding_clean (q nodes capacity : ℕ) (hn : nodes ≤ capacity)
    (x : Reg q) :
    wireContextExtend (flagEmbedding q nodes capacity hn) (ZeroStr (q+capacity+1))
      (booleanDAGInput q nodes 1 x (fun _ => false)) =
      booleanDAGInput q capacity 1 x (fun _ => false) := by
  funext w
  by_cases hw : ∃ i, flagEmbedding q nodes capacity hn i = w
  · obtain ⟨i,rfl⟩ := hw
    rw [(wire_context_extend (q+nodes+1) (q+capacity+1)
      (flagEmbedding q nodes capacity hn) (ZeroStr (q+capacity+1))).1]
    by_cases hi : i.val < q
    · have hb : i.val < q+nodes := by omega
      simp [booleanDAGInput, flagEmbedding, hi, hb]
    · by_cases hb : i.val < q+nodes
      · simp [booleanDAGInput, flagEmbedding, hi, hb]
      · have hq : ¬ q+capacity < q := by omega
        simp [booleanDAGInput, flagEmbedding, hi, hb, hq]
  · rw [(wire_context_extend (q+nodes+1) (q+capacity+1)
      (flagEmbedding q nodes capacity hn) (ZeroStr (q+capacity+1))).2.1 _ w hw]
    have hq : ¬ w.val < q := by
      intro hlt
      apply hw
      refine ⟨⟨w.val, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [flagEmbedding, Function.Embedding.coeFn_mk,
        dif_pos (show w.val < q+nodes by omega)]
    simp [ZeroStr, booleanDAGInput, hq]

theorem inputPrefix_common (q K j : ℕ) (x : Reg q) :
    inputPrefix q K j (ZeroStr (compareWidth q)) x = commonPrefix q x := by
  exact flagEmbedding_clean q (activeProgram q K j).nodes (20*q+10)
    (activeProgram_nodes_le q K j) x

private theorem equalityPrefix_common (q c : ℕ) (x : Reg q) :
    wireContextExtend (equalityEmbedding q c) (ZeroStr (compareWidth q))
      (booleanDAGInput q (eqProgram q c).nodes 1 x (fun _ => false)) = commonPrefix q x := by
  exact flagEmbedding_clean q (eqProgram q c).nodes (20*q+10) (eqProgram_nodes_le q c) x

noncomputable def cleanInput (q K a n : ℕ) (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    Qatlib.Foundations.PureStateMath.QState (Physical q K a n) :=
  relabelState (stageReadEquiv q K a n).symm (TensorState (Qatlib.Foundations.PureStateMath.Ket (commonPrefix q x)) ψ)

noncomputable def conditionalBody (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x : Reg q) (j : Fin K) :
    Matrix (Target q K a n) (Target q K a n) ℂ :=
  if activeValue q K (j.val+1) x then zeta (negativeTime τ) • targetBody q K a n j V else 1

/-- Exact chronology of the same stage labels, allowing any finite list. -/
noncomputable def stageFold (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x : Reg q) (js : List (Fin K)) :
    Matrix (Target q K a n) (Target q K a n) ℂ :=
  (js.map (conditionalBody q K a n τ V x)).foldl (fun acc W => W*acc) 1

theorem stageFold_cons (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x : Reg q)
    (j : Fin K) (js : List (Fin K)) :
    stageFold q K a n τ V x (j::js) =
      stageFold q K a n τ V x js * conditionalBody q K a n τ V x j := by
  simp only [stageFold, List.map_cons, List.foldl_cons]
  rw [positiveMacro_fold_acc, Matrix.mul_one]

/-- The actual stage has the common prefix at both ends, regardless of its
own number of used comparison nodes. -/
theorem common_stage_action (q K a n : ℕ) (p j : Fin K) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : Q = portOracle q K a n p V) (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    ApplyGate (evaluate Q (TaylorQueryInstructions.compile
      (TaylorSelectStage.instructions q K a n p j τ))) (cleanInput q K a n x ψ) =
      cleanInput q K a n x (ApplyGate (conditionalBody q K a n τ V x j) ψ) := by
  simpa only [inputPrefix_common, cleanInput, conditionalBody] using
    TaylorStageAction.stage_action q K a n p j τ V Q hQ (ZeroStr (compareWidth q)) x ψ

/-- A true induction over the emitted chronological stage lists. No action
law is supplied for an individual constructed stage. -/
theorem stageList_action (q K a n : ℕ) (p : Fin K) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : Q = portOracle q K a n p V) (x : Reg q) (js : List (Fin K))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    ApplyGate (evaluate Q (TaylorQueryInstructions.compile
      (js.flatMap (fun j => TaylorSelectStage.instructions q K a n p j τ))))
      (cleanInput q K a n x ψ) =
      cleanInput q K a n x (ApplyGate (stageFold q K a n τ V x js) ψ) := by
  induction js generalizing ψ with
  | nil =>
    simp only [List.flatMap_nil, TaylorQueryInstructions.compile, List.reverse_nil,
      List.map_nil, evaluate, stageFold, List.foldl_nil, applyGate_one]
  | cons j js ih =>
    rw [List.flatMap_cons, TaylorQueryInstructions.evaluate_compile_append, applyGate_mul,
      common_stage_action q K a n p j τ V Q hQ, ih, stageFold_cons, applyGate_mul]

/-- The K=0 branch requires no source oracle equality. When K>0 every stage
uses the same actual port zero and the same supplied Q. -/
theorem stages_action (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    ApplyGate (evaluate Q (TaylorQueryInstructions.compile (TaylorSelectWord.stages q K a n τ)))
      (cleanInput q K a n x ψ) =
      cleanInput q K a n x (ApplyGate (stageFold q K a n τ V x (List.finRange K)) ψ) := by
  by_cases hK : 0 < K
  · rw [TaylorSelectWord.stages, dif_pos hK]
    exact stageList_action q K a n ⟨0,hK⟩ τ V Q (hQ hK) x (List.finRange K) ψ
  · have hz : K=0 := by omega
    subst K
    simp [TaylorSelectWord.stages, stageFold, TaylorQueryInstructions.compile, evaluate,
      applyGate_one]

noncomputable def paddingScalar (q K : ℕ) (x : Reg q) : ℂ :=
  if decide (booleanWordLSBValue q x = K+2) then -1 else 1

/-- Literal first placement already occurring inside SelectWord.paddingInstructions. -/
def capacityPadding (q K : ℕ) : List (TaylorFiniteInstructions.Instruction (compareWidth q)) :=
  renameWord (equalityEmbedding q (K+2)) (equalityPaddingInstructions q (K+2))

private theorem capacityPadding_legal (q K : ℕ) :
    reflectionLegal ((capacityPadding q K).map interpret) :=
  renameWord_legal (equalityEmbedding q (K+2)) _ (equality_padding_resources q (K+2)).1

private theorem context_smul {m N : ℕ} (e : Fin m ↪ Fin N) (s : Reg N)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m)) :
    wireContextEmbed e s (z • ψ) = z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed, Finset.smul_sum, smul_smul]

/-- First real embedding of the equality/phase/inverse word, on the same
common prefix. The phase law is the proved equality_padding_basis. -/
theorem capacityPadding_basis (q K : ℕ) (x : Reg q) :
    Run 1 (reflectionCompile ((capacityPadding q K).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (commonPrefix q x)) =
      paddingScalar q K x • Qatlib.Foundations.PureStateMath.Ket (commonPrefix q x) := by
  have h := context_program (equalityEmbedding q (K+2)) (ZeroStr (compareWidth q))
    (equalityPaddingInstructions q (K+2)) (equality_padding_resources q (K+2)).1
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q (K+2)).nodes 1 x (fun _ => false)))
  rw [equality_padding_basis] at h
  simpa only [capacityPadding, context_smul, wire_context_ket, equalityPrefix_common,
    paddingScalar] using h

/-- Second actual embedding into the physical stage register. -/
theorem padding_coordinates (q K a n : ℕ) :
    relabelGate (stageReadEquiv q K a n)
      (reflectionProgramMatrix ((TaylorSelectWord.paddingInstructions q K a n).map interpret)) =
      TensorGate (reflectionProgramMatrix ((capacityPadding q K).map interpret))
        (1 : Matrix (Target q K a n) (Target q K a n) ℂ) :=
  region_word_coordinates q K a n (capacityPadding q K) (capacityPadding_legal q K)

private theorem tensor_smul_switch {P Y : Type*} [Fintype P] [DecidableEq P]
    [Fintype Y] [DecidableEq Y] (z : ℂ) (φ : Qatlib.Foundations.PureStateMath.QState P) (ψ : Qatlib.Foundations.PureStateMath.QState Y) :
    TensorState (z • φ) ψ = TensorState φ (z • ψ) := by
  funext r
  change (z * φ r.1) * ψ r.2 = φ r.1 * (z * ψ r.2)
  ring

/-- Actual padding action for every coherent target state, not a free padding
law and not an assumption about its support on ideal length labels. -/
theorem padding_action (q K a n : ℕ) (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    ApplyGate (reflectionProgramMatrix ((TaylorSelectWord.paddingInstructions q K a n).map interpret))
      (cleanInput q K a n x ψ) = cleanInput q K a n x (paddingScalar q K x • ψ) := by
  have hp := congrArg (fun M => relabelGate (stageReadEquiv q K a n).symm M)
    (padding_coordinates q K a n)
  rw [relabelGate_relabelGate] at hp
  have hb : ApplyGate (reflectionProgramMatrix ((capacityPadding q K).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (commonPrefix q x)) = paddingScalar q K x • Qatlib.Foundations.PureStateMath.Ket (commonPrefix q x) := by
    simpa only [run_reflectionCompile] using capacityPadding_basis q K x
  rw [hp]
  simp only [cleanInput]
  rw [applyGate_relabelGate, applyGate_tensorGate, applyGate_one, hb, tensor_smul_switch]

/-- The complete actual SELECT, including the negative padding phase at K=0.
The only oracle condition concerns the original supplied fixed-port source.
All constructed stage, prefix-restoration and padding semantics are derived. -/
theorem select_action (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (Target q K a n)) :
    ApplyGate (evaluate Q (TaylorQueryInstructions.compile (TaylorSelectWord.instructions q K a n τ)))
      (cleanInput q K a n x ψ) =
      cleanInput q K a n x
        (paddingScalar q K x • ApplyGate (stageFold q K a n τ V x (List.finRange K)) ψ) := by
  rw [TaylorSelectWord.instructions, TaylorQueryInstructions.evaluate_compile_append,
    applyGate_mul, stages_action q K a n τ V Q hQ]
  rw [TaylorSelectStage.knownWord, TaylorQueryInstructions.evaluate_known]
  exact padding_action q K a n x (ApplyGate (stageFold q K a n τ V x (List.finRange K)) ψ)

/-- Resources of exactly the same compiled SELECT used by select_action. -/
theorem select_resources (q K a n : ℕ) (τ : ℚ) :
    adjointQueryCount (TaylorQueryInstructions.compile (TaylorSelectWord.instructions q K a n τ)) = K ∧
      adjointGateCount (TaylorQueryInstructions.compile (TaylorSelectWord.instructions q K a n τ)) ≤
        K*(1200*q+604+6*a)+1200*q+606 :=
  TaylorSelectWord.compiled_resources q K a n τ

end QuantumAlgorithmResearch.DenseHistory.TaylorSelectAction
