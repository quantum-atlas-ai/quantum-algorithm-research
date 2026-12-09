import QuantumAlgorithmResearch.DenseHistory.PauliClockObservableSandwich
import QuantumAlgorithmResearch.DenseHistory.ClockCoefficientSharedFrame
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The actual known word consists of the real E/Y/E-adjoint sandwich placed
on a prefix, followed by the actual clock-coefficient word. All coefficient
arithmetic/comparison/dummy wires have their own appended clean register.
The first clock raw bits are shared by genuine gate-address injections.

The theorem is a complete compressed-operator norm estimate, not a W F = F D
statement. The coefficient can leave its initial auxiliary sector. Its
actual clean corner is used only between the real frame and its adjoint;
unitarity controls its action on the whole sandwich residual. No dimension
factor or basis-column approximation argument is used.

The target retains the actual clipped threshold weights, including bw=0.
Odd d, polynomial-weight approximation, initial-state preparation, purifier,
Hadamard readout and AE are outside this module. No executed routing gate
or oracle is introduced.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockWeightedSignal

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord DyadicClockPulses FilteredEvolution.Clock
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical Matrix.Norms.L2Operator

def coefficientProgram (q m d bw : ℕ) (primitive : Bool) : BooleanDAGWord q bw :=
  clockWeightProgram q m d bw primitive

def auxiliaryWidth (q m d bw : ℕ) (primitive : Bool) : ℕ :=
  ClockCoefficientSharedFrame.auxWidth (coefficientProgram q m d bw primitive)

def prefixInstructions (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : List (Instruction
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
        auxiliaryWidth q m d bw primitive)) :=
  TaylorPrefixLift.prefixWord (auxiliaryWidth q m d bw primitive)
    (PauliClockObservableSandwich.instructions n R hRn q s h J ps)

def coefficientInstructions (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : List (Instruction
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
        auxiliaryWidth q m d bw primitive)) :=
  ClockCoefficientSharedFrame.clockInstructions
    (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps) n q m d bw primitive

def instructions (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : List (Instruction
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
        auxiliaryWidth q m d bw primitive)) :=
  prefixInstructions n R hRn q s m d bw h J ps primitive ++
    coefficientInstructions n R hRn q s m d bw h J ps primitive

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : List (Instruction
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
        auxiliaryWidth q m d bw primitive)) :=
  wordAdjoint (instructions n R hRn q s m d bw h J ps primitive)

noncomputable def frame (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    Matrix (Reg (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
      auxiliaryWidth q m d bw primitive)) (Reg n × Reg (2*q)) ℂ :=
  ClockCoefficientSharedFrame.frame
    (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps) n q
    (auxiliaryWidth q m d bw primitive)

theorem frame_isometry (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame n R hRn q s m d bw h J ps primitive) :=
  ClockCoefficientSharedFrame.frame_isometry _ _ _ _

noncomputable def weight (n q m d bw : ℕ) (primitive : Bool) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  TensorGate (1 : Matrix (Reg n) (Reg n) ℂ)
    (Matrix.diagonal (fun z : Reg (2*q) =>
      (thresholdActualWeight q m d bw primitive (ClockCoefficientSharedFrame.firstClock q z) : ℂ)))

noncomputable def target (n R q m d bw : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (primitive : Bool) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  weight n q m d bw primitive * PauliClockObservableSandwich.target n R q h J ps

noncomputable def error (q s : ℕ) (ps : List (Pulse q)) : ℝ := 2*((ps.length:ℝ)/(2:ℝ)^s)

theorem error_nonneg (q s : ℕ) (ps : List (Pulse q)) : 0≤error q s ps := by
  unfold error
  positivity

/-- Full physical prefix law, obtained from the actual word and clean tensor
embedding; no lifted-word action law is supplied by a caller. -/
theorem prefix_clean_intertwining {N : ℕ} (A : ℕ) (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    matrix (TaylorPrefixLift.prefixWord A word)*TaylorQueryPrefixLift.cleanFrame N A=
      TaylorQueryPrefixLift.cleanFrame N A*matrix word := by
  ext z x
  have hh := TaylorPrefixLift.prefixWord_run_tensor A word hw (Qatlib.Foundations.PureStateMath.Ket x) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr A))
  simp only [run_reflectionCompile,ApplyGate] at hh
  change matrix (TaylorPrefixLift.prefixWord A word)*ᵥ
      TaylorQueryPrefixLift.cleanEmbed N A (Qatlib.Foundations.PureStateMath.Ket x)=
    TaylorQueryPrefixLift.cleanEmbed N A (matrix word*ᵥ Qatlib.Foundations.PureStateMath.Ket x) at hh
  rw [← TaylorQueryPrefixLift.cleanFrame_mulVec,← TaylorQueryPrefixLift.cleanFrame_mulVec] at hh
  simpa [Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hh z

private theorem prefix_residual {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℕ) (word : List (Instruction N)) (hw : reflectionLegal (word.map interpret))
    (F : Matrix (Reg N) I ℂ) (V : Matrix I I ℂ) :
    matrix (TaylorPrefixLift.prefixWord A word)*(TaylorQueryPrefixLift.cleanFrame N A*F)-
        (TaylorQueryPrefixLift.cleanFrame N A*F)*V=
      TaylorQueryPrefixLift.cleanFrame N A*(matrix word*F-F*V) := by
  rw [← Matrix.mul_assoc (matrix (TaylorPrefixLift.prefixWord A word))
    (TaylorQueryPrefixLift.cleanFrame N A) F,prefix_clean_intertwining A word hw]
  simp only [Matrix.mul_sub,Matrix.mul_assoc]

theorem prefix_operator_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    ‖matrix (prefixInstructions n R hRn q s m d bw h J ps primitive)*
        frame n R hRn q s m d bw h J ps primitive-
      frame n R hRn q s m d bw h J ps primitive*
        PauliClockObservableSandwich.target n R q h J ps‖ ≤ error q s ps := by
  have hs := PauliFiniteEnvironmentEvolution.operator_error_of_full_output
    (matrix (PauliClockObservableSandwich.instructions n R hRn q s h J ps))
    (DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps)
    (PauliClockObservableSandwich.target n R q h J ps) (error q s ps)
    (error_nonneg q s ps) (PauliClockObservableSandwich.output_error n R hRn q s h J ps)
  change ‖matrix (TaylorPrefixLift.prefixWord (auxiliaryWidth q m d bw primitive)
      (PauliClockObservableSandwich.instructions n R hRn q s h J ps))*
        (TaylorQueryPrefixLift.cleanFrame _ (auxiliaryWidth q m d bw primitive)*
          DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps)-
      (TaylorQueryPrefixLift.cleanFrame _ (auxiliaryWidth q m d bw primitive)*
          DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps)*
        PauliClockObservableSandwich.target n R q h J ps‖ ≤ _
  rw [prefix_residual _ _ (PauliClockObservableSandwich.instructions_legal n R hRn q s h J ps)]
  calc
    _ ≤ ‖TaylorQueryPrefixLift.cleanFrame _ (auxiliaryWidth q m d bw primitive)‖*
        ‖matrix (PauliClockObservableSandwich.instructions n R hRn q s h J ps)*
            DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps-
          DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps*
            PauliClockObservableSandwich.target n R q h J ps‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*error q s ps := mul_le_mul
      (isometry_norm_le (TaylorQueryPrefixLift.cleanFrame_isometry _ _)) hs (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The prefix's complete rectangular error also acts on arbitrary joint data/clock vectors. -/
theorem prefix_output_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (matrix (prefixInstructions n R hRn q s m d bw h J ps primitive)*ᵥ
          (frame n R hRn q s m d bw h J ps primitive*ᵥΨ)-
        frame n R hRn q s m d bw h J ps primitive*ᵥ
          (PauliClockObservableSandwich.target n R q h J ps*ᵥΨ))‖ ≤
      error q s ps*‖toEuclidean_fromVec Ψ‖ := by
  have hh := l2_norm_mulVec_fromVec_le
    (matrix (prefixInstructions n R hRn q s m d bw h J ps primitive)*
        frame n R hRn q s m d bw h J ps primitive-
      frame n R hRn q s m d bw h J ps primitive*
        PauliClockObservableSandwich.target n R q h J ps) Ψ
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (prefix_operator_error n R hRn q s m d bw h J ps primitive) (norm_nonneg _))

theorem coefficient_unitary (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    matrix (coefficientInstructions n R hRn q s m d bw h J ps primitive) ∈
      Matrix.unitaryGroup (Reg (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
        auxiliaryWidth q m d bw primitive)) ℂ :=
  ClockCoefficientSharedFrame.unitary _ n (coefficientProgram q m d bw primitive)

/-- Only the actual coefficient corner is used. This is not a full action law. -/
theorem coefficient_corner (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    (frame n R hRn q s m d bw h J ps primitive)ᴴ*
        matrix (coefficientInstructions n R hRn q s m d bw h J ps primitive)*
      frame n R hRn q s m d bw h J ps primitive=weight n q m d bw primitive :=
  ClockCoefficientSharedFrame.clock_corner _ n q m d bw primitive

theorem instructions_matrix (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    matrix (instructions n R hRn q s m d bw h J ps primitive)=
      matrix (coefficientInstructions n R hRn q s m d bw h J ps primitive)*
        matrix (prefixInstructions n R hRn q s m d bw h J ps primitive) :=
  matrix_append _ _

private theorem compression_residual {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (F : Matrix O I ℂ) (W S : Matrix O O ℂ)
    (D V : Matrix I I ℂ) (hc : Fᴴ*W*F=D) :
    Fᴴ*(W*S)*F-D*V=(Fᴴ*W)*(S*F-F*V) := by
  calc
    _ = Fᴴ*W*(S*F)-(Fᴴ*W*F)*V := by simp only [hc,Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_sub,Matrix.mul_assoc]

private theorem compression_error {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (F : Matrix O I ℂ) (W S : Matrix O O ℂ)
    (D V : Matrix I I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (hW : W ∈ Matrix.unitaryGroup O ℂ)
    (hc : Fᴴ*W*F=D) (δ : ℝ) (hs : ‖S*F-F*V‖≤δ) :
    ‖Fᴴ*(W*S)*F-D*V‖≤δ := by
  have hFa : ‖Fᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le hF
  have hL : ‖Fᴴ*W‖≤1 := by
    calc
      _ ≤ ‖Fᴴ‖*‖W‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1*1 := mul_le_mul hFa (l2_norm_unitary_le_one hW) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [compression_residual F W S D V hc]
  calc
    _ ≤ ‖Fᴴ*W‖*‖S*F-F*V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*δ := mul_le_mul hL hs (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The main actual compressed operator consumer. It uses the true coefficient
corner and complete sandwich residual, without a coefficient reset assumption. -/
theorem operator_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    ‖(frame n R hRn q s m d bw h J ps primitive)ᴴ*
        matrix (instructions n R hRn q s m d bw h J ps primitive)*
        frame n R hRn q s m d bw h J ps primitive-
      target n R q m d bw h J ps primitive‖ ≤ error q s ps := by
  rw [instructions_matrix]
  exact compression_error _ _ _ _ _ (frame_isometry n R hRn q s m d bw h J ps primitive)
    (coefficient_unitary n R hRn q s m d bw h J ps primitive)
    (coefficient_corner n R hRn q s m d bw h J ps primitive) _
    (prefix_operator_error n R hRn q s m d bw h J ps primitive)

noncomputable def paidLength (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : ℕ :=
  (2*(DyadicPauliClockEvolution.instructions n R hRn q s h J ps).length+(if 0<n then 5 else 0))+
    (2*(booleanDAGSteps (coefficientProgram q m d bw primitive).graph
      (coefficientProgram q m d bw primitive).output).length+16*bw^2+34*bw+10)

theorem instructions_length (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    (instructions n R hRn q s m d bw h J ps primitive).length=
      paidLength n R hRn q s m d bw h J ps primitive := by
  simp only [instructions,List.length_append,prefixInstructions,TaylorPrefixLift.prefixWord_length,
    PauliClockObservableSandwich.instructions_length,coefficientInstructions,
    ClockCoefficientSharedFrame.clockInstructions,
    paidLength,coefficientProgram]
  erw [ClockCoefficientSharedFrame.length_eq]

theorem instructions_legal (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    reflectionLegal ((instructions n R hRn q s m d bw h J ps primitive).map interpret) := by
  rw [instructions,List.map_append,reflectionLegal_append]
  exact ⟨(TaylorPrefixLift.prefixWord_resources _ _
    (PauliClockObservableSandwich.instructions_legal n R hRn q s h J ps)).1,
    (ClockCoefficientSharedFrame.resources
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps) n
      (coefficientProgram q m d bw primitive)).1⟩

theorem instructions_unitary (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    matrix (instructions n R hRn q s m d bw h J ps primitive) ∈
      Matrix.unitaryGroup (Reg (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2+
        auxiliaryWidth q m d bw primitive)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal n R hRn q s m d bw h J ps primitive)

theorem resources (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    reflectionLegal ((instructions n R hRn q s m d bw h J ps primitive).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn q s m d bw h J ps primitive).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn q s m d bw h J ps primitive).map interpret))=
        paidLength n R hRn q s m d bw h J ps primitive := by
  refine ⟨instructions_legal n R hRn q s m d bw h J ps primitive,queryCount_reflectionCompile _,?_⟩
  simpa only [gateCount_reflectionCompile,List.length_map] using
    instructions_length n R hRn q s m d bw h J ps primitive

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    matrix (inverseInstructions n R hRn q s m d bw h J ps primitive)=
      (matrix (instructions n R hRn q s m d bw h J ps primitive))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal n R hRn q s m d bw h J ps primitive)

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    reflectionLegal ((inverseInstructions n R hRn q s m d bw h J ps primitive).map interpret) ∧
      (inverseInstructions n R hRn q s m d bw h J ps primitive).length=
        (instructions n R hRn q s m d bw h J ps primitive).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn q s m d bw h J ps primitive).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn q s m d bw h J ps primitive).map interpret))=
        paidLength n R hRn q s m d bw h J ps primitive := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal n R hRn q s m d bw h J ps primitive)
  · simpa only [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length] using
      instructions_length n R hRn q s m d bw h J ps primitive

end QuantumAlgorithmResearch.DenseHistory.PauliClockWeightedSignal
