import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorFreshRouting
import QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases
import QuantumAlgorithmResearch.DenseHistory.TaylorPhysicalBankSwap
import QuantumAlgorithmResearch.DenseHistory.TaylorBankCoordinates
import QuantumAlgorithmResearch.DenseHistory.TaylorControlledFresh
import QuantumAlgorithmResearch.DenseHistory.TaylorSelectStage
import QuantumAlgorithmResearch.DenseHistory.TaylorRoutedStage
import QuantumAlgorithmResearch.DenseHistory.TaylorStageAction
import QuantumAlgorithmResearch.DenseHistory.TaylorSelectWord
import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationPlacement
import QuantumAlgorithmResearch.DenseHistory.TaylorSelectAction
import QuantumAlgorithmResearch.DenseHistory.TaylorSelectCorner
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.HspRecovery.Reduction.ReversibleBandClassifier
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Consumers of actual finite predicates, routed SELECT and its physical corner.
The source controlled-access contract is explicit; no complete simulation is asserted. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryTaylorSelectRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open TaylorConstantCompare TaylorFiniteInstructions TaylorLengthFlags

-- Total threshold semantics, including constants at and above the carrier size.
example (q c : ℕ) (x : Reg q) :
    booleanDAGValue (geProgram q c).graph x ((geProgram q c).output 0) =
      decide (c ≤ booleanWordLSBValue q x) := geProgram_value q c x

example (q c : ℕ) (hc : 2^q ≤ c) : (geProgram q c).nodes = 1 :=
  geProgram_out_of_range_nodes q c hc

example : booleanDAGValue (eqProgram 3 7).graph (booleanWordEncode 3 7)
    ((eqProgram 3 7).output 0) = true := by
  rw [eqProgram_value, boolean_word_encode_value]
  decide

example : booleanDAGValue (eqProgram 3 8).graph (booleanWordEncode 3 0)
    ((eqProgram 3 8).output 0) = false := by
  rw [eqProgram_value, boolean_word_encode_value]
  decide

-- Both padding labels and the remaining binary label are inactive.
example : [5,6,7].map (fun l => booleanDAGValue (activeProgram 3 4 2).graph
    (booleanWordEncode 3 l) ((activeProgram 3 4 2).output 0)) =
      [false,false,false] := by
  simp only [List.map_cons, List.map_nil, activeProgram_value, boolean_word_encode_value]
  decide

example (c : ℕ) (x : Reg 0) :
    booleanDAGValue (geProgram 0 c).graph x ((geProgram 0 c).output 0) =
      decide (c = 0) := geProgram_zeroWidth c x

-- This consumes the same actual finite word and charges its expanded Toffolis.
example (q K j : ℕ) (x : Reg q) (y : Reg 1) :
    (activeInstructions q K j).length ≤ 600*q+301 ∧
      Run 1 (reflectionCompile ((activeInstructions q K j).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x y)) =
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x
          (fun i => y i ^^ decide (j ≤ booleanWordLSBValue q x ∧
            booleanWordLSBValue q x ≤ K))) :=
  ⟨(active_resources q K j).2.1, active_basis q K j x y⟩

example (q K j : ℕ) (x : Reg q) (y : Reg 1)
    (hx : K < booleanWordLSBValue q x) :
    Run 1 (reflectionCompile ((activeInstructions q K j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x y) :=
  padding_basis q K j x y hx

example (q c : ℕ) (x : Reg q) (y : Reg 1) :
    Run 1 (reflectionCompile ((equalityInstructions q c).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q c).nodes 1 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q c).nodes 1 x
        (fun i => y i ^^ decide (booleanWordLSBValue q x = c))) :=
  equality_basis q c x y

-- No cancellation silently changes the literal XOR implementation/cost.
example : TaylorBooleanInstructions.nodeInstructions
    (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanNode.xor (0 : Fin 1) 0) (show 1 < 2 by decide) =
      [.cnot 0 1, .cnot 0 1] := rfl

example : TaylorBooleanInstructions.nodeInstructions
    (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanNode.conj (0 : Fin 1) 0) (show 1 < 2 by decide) =
      [.cnot 0 1] := by decide

-- Arbitrary coherent input/output states, rather than only a normalized zero ket.
example {m n o : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m × Reg o)) :
    Run 1 (reflectionCompile ((TaylorBooleanInstructions.produce g out).map interpret))
      (booleanDAGEmbed m n o ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput m n o xy.1
        (booleanDAGOutput g out xy.1 xy.2)) :=
  TaylorBooleanInstructions.coherent g out ψ

-- A common ambient width and output location are used for every j.
example (q K j : ℕ) :
    (fixedActiveInstructions q K j).length ≤ 600*q+301 :=
  (fixed_active_resources q K j).2.1

example (q K j : ℕ) :
    activeEmbedding q K j (Fin.last (q+(activeProgram q K j).nodes)) =
      Fin.last (q+(20*q+10)) :=
  TaylorInstructionEmbedding.flagEmbedding_flag _ _ _ _

-- The actual compiled counted-query representation consumes the physical flag word.
example (q K j : ℕ) (U : Matrix (Reg (q+(20*q+10)+1)) (Reg (q+(20*q+10)+1)) ℂ)
    (s : Reg (q+(20*q+10)+1)) (x : Reg q) (y : Reg 1) :
    ApplyGate (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate U
      (TaylorQueryInstructions.compile
        ((fixedActiveInstructions q K j).map TaylorQueryInstructions.Instruction.known)))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
        (booleanDAGInput q (activeProgram q K j).nodes 1 x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
        (booleanDAGInput q (activeProgram q K j).nodes 1 x
          (fun i => y i ^^ decide (j ≤ booleanWordLSBValue q x ∧
            booleanWordLSBValue q x ≤ K)))) := by
  rw [TaylorQueryInstructions.evaluate_known, ← run_reflectionCompile]
  exact fixed_active_basis q K j s x y

example {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (TaylorQueryInstructions.compile word) =
      TaylorQueryInstructions.forwardCount word + TaylorQueryInstructions.backwardCount word ∧
    TaylorQueryInstructions.forwardCount (TaylorQueryInstructions.wordAdjoint word) =
      TaylorQueryInstructions.backwardCount word :=
  ⟨TaylorQueryInstructions.compiled_queryCount word,
    TaylorQueryInstructions.forwardCount_wordAdjoint word⟩

-- Adjoint equality retains actual known-tag legality, even with a nonunitary supplied oracle.
example {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ)
    (word : List (TaylorQueryInstructions.Instruction N)) (hw : TaylorQueryInstructions.Legal word) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate U (TaylorQueryInstructions.compile
      (TaylorQueryInstructions.wordAdjoint word)) =
        (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate U (TaylorQueryInstructions.compile word))ᴴ :=
  TaylorQueryInstructions.evaluate_wordAdjoint U word hw

-- The logical routing bridge consumes arbitrary whole-bank states and bodies.
-- It is explicitly separate from an elementary physical SWAP realization.
example {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {K : ℕ} (p j : Fin K) (V : Matrix (B × I) (B × I) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState ((Fin K → B) × I)) :
    ApplyGate (TaylorFreshRouting.bankSwapMatrix p j)
      (ApplyGate (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift p V)
        (ApplyGate (TaylorFreshRouting.bankSwapMatrix p j) ψ)) =
      ApplyGate (Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j V) ψ :=
  TaylorFreshRouting.bankSwapMatrix_route_state p j V ψ

-- Phase accuracy includes the false flag's exact scalar 1, not a projective quotient.
example {N : ℕ} (flag : Fin N) (negativeTau : Bool) (x : Reg N) :
    Run 1 (reflectionCompile ((TaylorFlagPhases.tauInstructions flag negativeTau).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket x) = (if x flag then TaylorFlagPhases.zeta negativeTau else 1) • Qatlib.Foundations.PureStateMath.Ket x :=
  TaylorFlagPhases.tau_basis flag negativeTau x

example (q K j : ℕ) (negativeTau : Bool) (s : Reg (q+(20*q+10)+1)) (x : Reg q) :
    (TaylorFlagPhases.fixedActiveTauInstructions q K j negativeTau).length ≤ 1200*q+604 ∧
      Run 1 (reflectionCompile
        ((TaylorFlagPhases.fixedActiveTauInstructions q K j negativeTau).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
          (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false)))) =
        (if decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K)
          then TaylorFlagPhases.zeta negativeTau else 1) •
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
          (booleanDAGInput q (activeProgram q K j).nodes 1 x (fun _ => false))) :=
  ⟨TaylorFlagPhases.fixed_active_tau_length q K j negativeTau,
    TaylorFlagPhases.fixed_active_tau_basis q K j negativeTau s x⟩

example (q K : ℕ) (x : Reg q) :
    Run 1 (reflectionCompile ((TaylorFlagPhases.equalityPaddingInstructions q (K+2)).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q (K+2)).nodes 1 x (fun _ => false))) =
      (if decide (booleanWordLSBValue q x = K+2) then (-1 : ℂ) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q (K+2)).nodes 1 x (fun _ => false)) :=
  TaylorFlagPhases.equality_padding_basis q (K+2) x

example : TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime 0) = -Complex.I :=
  TaylorFlagPhases.zero_time.2

-- Actual three-CNOT routing acts on every physical basis label, including dirty banks.
example (o K a n : ℕ) (p j : Fin K)
    (x : Reg (TaylorPhysicalBankSwap.wireCount o K a n)) :
    (TaylorPhysicalBankSwap.bankSwapInstructions o K a n p j).length ≤ 3*a ∧
    Run 1 (reflectionCompile
      ((TaylorPhysicalBankSwap.bankSwapInstructions o K a n p j).map interpret)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (TaylorPhysicalBankSwap.physicalBankSwap o K a n p j x) :=
  ⟨TaylorPhysicalBankSwap.bankSwapInstructions_length o K a n p j,
    TaylorPhysicalBankSwap.bankSwapInstructions_basis o K a n p j x⟩

-- A zero-bit bank slot has no physical bit swaps; no positive-width premise is hidden.
example (o K n : ℕ) (p j : Fin K) :
    TaylorPhysicalBankSwap.bankSwapInstructions o K 0 n p j = [] := rfl

-- The complete prefix is retained by the true reader, even at zero bank/data widths.
example (o K a n : ℕ) (x : Reg (TaylorPhysicalBankSwap.wireCount o K a n)) :
    (TaylorBankCoordinates.fullReadEquiv o K a n).symm
      (TaylorPhysicalBankSwap.readPrefix o K a n x,
        TaylorPhysicalBankSwap.readBankData o K a n x) = x :=
  (TaylorBankCoordinates.fullReadEquiv o K a n).symm_apply_apply x

example (o K a n : ℕ) (p j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (TaylorPhysicalBankSwap.wireCount o K a n))) :
    ApplyGate (TaylorBankCoordinates.wordMatrix o K a n p j)
      (ApplyGate (TaylorBankCoordinates.physicalFreshLift o K a n p V)
        (ApplyGate (TaylorBankCoordinates.wordMatrix o K a n p j) ψ)) =
      ApplyGate (TaylorBankCoordinates.physicalFreshLift o K a n j V) ψ :=
  TaylorBankCoordinates.wordMatrix_route_state o K a n p j V ψ

-- Unconditional bank routing preserves both branches of the controlled query.
example {B I P : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P] {K : ℕ} (flag : P → Bool) (p j : Fin K)
    (V : Matrix (B × I) (B × I) ℂ) :
    TaylorControlledFresh.prefixSwap (P := P) (B := B) (I := I) p j *
      TaylorControlledFresh.prefixOracle flag p V *
      TaylorControlledFresh.prefixSwap (P := P) (B := B) (I := I) p j =
        TaylorControlledFresh.prefixOracle flag j V :=
  TaylorControlledFresh.prefixSwap_oracle flag p j V

-- Every actual stage pays its query even when its predicate is false.
example (q K a n : ℕ) (p j : Fin K) (τ : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (TaylorQueryInstructions.compile
      (TaylorSelectStage.instructions q K a n p j τ)) = 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (TaylorQueryInstructions.compile
      (TaylorSelectStage.instructions q K a n p j τ)) ≤ 1200*q+604+6*a ∧
    TaylorQueryInstructions.Legal (TaylorSelectStage.instructions q K a n p j τ) :=
  ⟨TaylorSelectStage.compiled_queryCount q K a n p j τ,
    TaylorSelectStage.compiled_gateCount q K a n p j τ,
    TaylorSelectStage.instructions_legal q K a n p j τ⟩

-- The exact finite stage, rather than an oracle-dependent known matrix, has the claimed action.
example (q K a n : ℕ) (p j : Fin K) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (TaylorStageAction.Physical q K a n) (TaylorStageAction.Physical q K a n) ℂ)
    (hQ : Q = TaylorRoutedStage.portOracle q K a n p V)
    (s : Reg (TaylorSelectStage.compareWidth q)) (x : Reg q)
    (ψ : Qatlib.Foundations.PureStateMath.QState (TaylorStageAction.Target q K a n)) :
    ApplyGate (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate Q (TaylorQueryInstructions.compile
      (TaylorSelectStage.instructions q K a n p j τ)))
      (relabelState (TaylorStageAction.stageReadEquiv q K a n).symm
        (TensorState (Qatlib.Foundations.PureStateMath.Ket (TaylorComputedControl.inputPrefix q K (j.val+1) s x)) ψ)) =
      relabelState (TaylorStageAction.stageReadEquiv q K a n).symm
        (TensorState (Qatlib.Foundations.PureStateMath.Ket (TaylorComputedControl.inputPrefix q K (j.val+1) s x))
          (ApplyGate (if TaylorComputedControl.activeValue q K (j.val+1) x then
            TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime τ) •
              TaylorStageAction.targetBody q K a n j V else 1) ψ)) :=
  TaylorStageAction.stage_action q K a n p j τ V Q hQ s x ψ

-- The complete finite syntax includes padding even without a bank, and charges all stages.
example (q K a n : ℕ) (τ : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (TaylorQueryInstructions.compile
      (TaylorSelectWord.instructions q K a n τ)) = K ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (TaylorQueryInstructions.compile
      (TaylorSelectWord.instructions q K a n τ)) ≤
      K*(1200*q+604+6*a)+1200*q+606 :=
  TaylorSelectWord.compiled_resources q K a n τ

example (q a n : ℕ) (τ : ℚ) :
    TaylorSelectWord.instructions q 0 a n τ =
      TaylorSelectStage.knownWord (TaylorSelectWord.paddingInstructions q 0 a n) :=
  TaylorSelectWord.zero_degree q a n τ

-- Placement and stage really have the same physical width.
example (q K a n : ℕ) :
    TaylorPreparationPlacement.wireCount q K a n = TaylorSelectStage.wireCount q K a n := rfl

-- The relocated actual PREPARE keeps its proved Euclidean accuracy, for every fixed background.
example (w : List ℕ) (k K a n : ℕ)
    (s : Reg (TaylorPreparationPlacement.wireCount (TaylorPrefixMasses.width w) K a n))
    (hM : 0 < w.sum) :
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((TaylorPreparationPlacement.instructions w k K a n).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (TaylorPreparationPlacement.cleanBackground (TaylorPrefixMasses.width w) K a n s)) -
        wireContextEmbed (TaylorPreparationPlacement.placement (TaylorPrefixMasses.width w) K a n)
          (TaylorPreparationPlacement.cleanBackground (TaylorPrefixMasses.width w) K a n s)
          (TaylorPreparationError.targetState w))‖ ≤ 1/(2:ℝ)^k :=
  TaylorPreparationPlacement.automatic_error w k K a n s hM

example (q K a n l : ℕ)
    (s : Reg (TaylorPreparationPlacement.wireCount q K a n)) (hl : l < 2^q) :
    booleanWordLSBValue q (TaylorPreparationPlacement.readLength q K a n
      (TaylorPreparationPlacement.leaf q K a n s l)) = l :=
  TaylorPreparationPlacement.leaf_length_value q K a n s l hl

-- One actual complete SELECT word: source access is the only supplied oracle law.
example (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (TaylorStageAction.Physical q K a n)
      (TaylorStageAction.Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = TaylorRoutedStage.portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (ψ : Qatlib.Foundations.PureStateMath.QState (TaylorStageAction.Target q K a n)) :
    ApplyGate (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate Q (TaylorQueryInstructions.compile
      (TaylorSelectWord.instructions q K a n τ)))
      (TaylorSelectAction.cleanInput q K a n x ψ) =
      TaylorSelectAction.cleanInput q K a n x
        (TaylorSelectAction.paddingScalar q K x • ApplyGate
          (TaylorSelectAction.stageFold q K a n τ V x (List.finRange K)) ψ) :=
  TaylorSelectAction.select_action q K a n τ V Q hQ x ψ

-- The polynomial is a compression of the same actual compiled SELECT, with original source access.
example (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (TaylorStageAction.Physical q K a n)
      (TaylorStageAction.Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = TaylorRoutedStage.portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (hx : booleanWordLSBValue q x ≤ K)
    (w : Reg (q-2)) (seed : Reg a) :
    TaylorSelectCorner.physicalCorner q K a n τ Q x w seed =
      TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime τ) ^ booleanWordLSBValue q x •
        (Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber seed) V (encodingFiber seed)) ^
          booleanWordLSBValue q x :=
  TaylorSelectCorner.physicalCorner_of_le q K a n τ V Q hQ x hx w seed

example (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (TaylorStageAction.Physical q K a n)
      (TaylorStageAction.Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = TaylorRoutedStage.portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (hx : booleanWordLSBValue q x = K+2)
    (w : Reg (q-2)) (seed : Reg a) :
    TaylorSelectCorner.physicalCorner q K a n τ Q x w seed =
      -(1 : Matrix (Reg n) (Reg n) ℂ) :=
  TaylorSelectCorner.physicalCorner_negative_padding q K a n τ V Q hQ x hx w seed

end QuantumAlgorithmResearchTests.DenseHistoryTaylorSelectRegression
