import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayStep
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayRoots
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeFrameOrientation

/-! Independent consumers of ideal Gray roots and both physical target
orientations. Actual Gaussian words retain an explicit root-error premise;
no finite word below is claimed to be an exact irrational half-root. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem nativeGrayStepCheck_halfRoot :
    rotationY (Real.pi/2) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    axisScheduleX*rotationY (Real.pi/2)*axisScheduleX=(rotationY (Real.pi/2))ᴴ ∧
    (rotationY (Real.pi/2))^2=signedFrameJ :=
  ⟨nativeGrayHalfRoot_unitary,nativeGrayHalfRoot_axis,nativeGrayHalfRoot_square⟩

theorem nativeGrayStepCheck_quarterRoot :
    rotationY (Real.pi/4) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    axisScheduleX*rotationY (Real.pi/4)*axisScheduleX=(rotationY (Real.pi/4))ᴴ ∧
    (rotationY (Real.pi/4))^4=signedFrameJ :=
  ⟨nativeGrayQuarterRoot_unitary,nativeGrayQuarterRoot_axis,nativeGrayQuarterRoot_fourth⟩

theorem nativeGrayStepCheck_halfTurnSigns :
    rotationY Real.pi=signedFrameJ ∧ rotationY (-Real.pi)=signedFrameJᴴ :=
  ⟨nativeGrayRotationY_pi,nativeGrayJ_adjoint.symm⟩

theorem nativeGrayStepCheck_positive (target s : Fin 2) :
    relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))
        (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))) :=
  nativeGrayStep2_selected_positive target s

theorem nativeGrayStepCheck_negative (target s : Fin 2) :
    (relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ)))ᴴ=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))
        (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))) :=
  nativeGrayStep2_selected_negative target s

theorem nativeGrayStepCheck_signedMatrix (negative : Bool) (target s : Fin 2) :
    let K := relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))
    (if negative then Kᴴ else K)=
      if negative then
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0)))
      else
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))) := by
  try dsimp only
  cases negative
  · exact nativeGrayStep2_selected_positive target s
  · exact nativeGrayStep2_selected_negative target s

theorem nativeGrayStepCheck_actual (negative : Bool) (target s : Fin 2)
    (word : List (Fin 4)) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (hhalf : B^2=signedFrameJ) (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram negative target word s)-
      (if negative then
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0)))
      else
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))))‖≤2*e :=
  nativeGrayStep2_selected_actual negative target s word B e hB haxis hhalf he

/-- The actual half-root is fixed here rather than supplied as a free matrix.
Only the same word's full operator error remains a numerical premise. -/
theorem nativeGrayStepCheck_actualHalfRoot (negative : Bool) (target s : Fin 2)
    (word : List (Fin 4)) (e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationY (Real.pi/2)‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram negative target word s)-
      (if negative then
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0)))
      else
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))))‖≤2*e :=
  nativeGrayStep2_selected_actual negative target s word nativeGrayHalfRoot e
    nativeGrayHalfRoot_unitary nativeGrayHalfRoot_axis nativeGrayHalfRoot_square he

/-- The original bit configuration supplies both the sign and the control
value; the output endpoint is its actual Function.update bit flip. -/
theorem nativeGrayStepCheck_originalInput (x : Fin 2 → Fin 2) (target : Fin 2)
    (word : List (Fin 4)) (e : ℝ)
    (he : ‖gaussianWordMatrix word-rotationY (Real.pi/2)‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram (decide (x target=1)) target word
        (x (nativeAxisWires2 target 0)))-
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 x)
        (nativeBigEndianEquiv 2 (Function.update x target (nativeFlipBit (x target)))))‖≤2*e :=
  nativeGrayStep2_input_actual x target word e he

theorem nativeGrayStepCheck_inputDirections :
    decide ((![0,0] : Fin 2 → Fin 2) 0=1)=false ∧
    (nativeBigEndianEquiv 2
      (Function.update (![0,0] : Fin 2 → Fin 2) 0 (nativeFlipBit 0))).val=2 ∧
    decide ((![1,0] : Fin 2 → Fin 2) 0=1)=true ∧
    (nativeBigEndianEquiv 2
      (Function.update (![1,0] : Fin 2 → Fin 2) 0 (nativeFlipBit 1))).val=0 := by decide

theorem nativeGrayStepCheck_positivePhase (target s : Fin 2) :
    relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))*ᵥ
      Qatlib.Foundations.PureStateMath.Ket (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))=
      Qatlib.Foundations.PureStateMath.Ket (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1)) := by
  rw [nativeGrayStep2_selected_positive]
  apply signedFrameStep_moves
  fin_cases target <;> fin_cases s <;> decide

/-- Negative physical sine also transports current→after with phase +1;
it swaps the ordered addresses, rather than introducing a free global sign. -/
theorem nativeGrayStepCheck_negativePhase (target s : Fin 2) :
    (relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ)))ᴴ*ᵥ
      Qatlib.Foundations.PureStateMath.Ket (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))=
      Qatlib.Foundations.PureStateMath.Ket (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0)) := by
  have hr : (relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ)))ᴴ =
      relabelGate (nativeBigEndianEquiv 2)
        (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))ᴴ := rfl
  rw [hr]
  rw [nativeGrayStep2_selected_negative]
  apply signedFrameStep_moves
  fin_cases target <;> fin_cases s <;> decide

/-- Both physical target choices execute the chronological noncommuting
root [0,1]. The second root is adjointed for control pattern one. -/
theorem nativeGrayStepCheck_targetZeroLiteral :
    nativeAxisOneSignedProgram false 0 [0,1] 0=
      [.inl (0,0),.inl (1,0),.inr (1,0),.inl (0,0),.inl (1,0),.inr (1,0)] := by decide

theorem nativeGrayStepCheck_targetOneLiteral :
    nativeAxisOneSignedProgram false 1 [0,1] 1=
      [.inl (0,1),.inl (1,1),.inr (0,1),.inl (3,1),.inl (2,1),.inr (0,1)] := by decide

theorem nativeGrayStepCheck_targetZeroInverse :
    nativeAxisOneSignedProgram true 0 [0,1] 0=
      [.inr (1,0),.inl (3,0),.inl (2,0),.inr (1,0),.inl (3,0),.inl (2,0)] := by decide

theorem nativeGrayStepCheck_targetOneInverse :
    nativeAxisOneSignedProgram true 1 [0,1] 1=
      [.inr (0,1),.inl (0,1),.inl (1,1),.inr (0,1),.inl (3,1),.inl (2,1)] := by decide

theorem nativeGrayStepCheck_rootNoncommuting :
    gaussianWordMatrix [0,1]≠gaussianWordMatrix [1,0] := by
  intro he
  have hh := congrArg frameBasisFlip he
  rw [← frameGaussianPointwiseWord_matrix,← frameGaussianPointwiseWord_matrix] at hh
  exact frameGaussianPointwise_not_inverse hh

/-- In one physical wire every Gray prefix is empty, even for distinct
addresses. No unproved zero-control RY(pi) synthesis is needed for transport. -/
theorem nativeGrayStepCheck_oneWirePrefix (x y : Fin 1 → Fin 2) :
    nativeGrayPrefix x y=[] ∧ nativeGrayTargets x y (nativeGrayPrefix x y)=[] :=
  (by decide : ∀ a b : Fin 1 → Fin 2,
    nativeGrayPrefix a b=[] ∧ nativeGrayTargets a b (nativeGrayPrefix a b)=[]) x y

#print axioms nativeGrayStepCheck_halfRoot
#print axioms nativeGrayStepCheck_quarterRoot
#print axioms nativeGrayStepCheck_halfTurnSigns
#print axioms nativeGrayStepCheck_positive
#print axioms nativeGrayStepCheck_negative
#print axioms nativeGrayStepCheck_signedMatrix
#print axioms nativeGrayStepCheck_actual
#print axioms nativeGrayStepCheck_actualHalfRoot
#print axioms nativeGrayStepCheck_originalInput
#print axioms nativeGrayStepCheck_inputDirections
#print axioms nativeGrayStepCheck_positivePhase
#print axioms nativeGrayStepCheck_negativePhase
#print axioms nativeGrayStepCheck_targetZeroLiteral
#print axioms nativeGrayStepCheck_targetOneLiteral
#print axioms nativeGrayStepCheck_targetZeroInverse
#print axioms nativeGrayStepCheck_targetOneInverse
#print axioms nativeGrayStepCheck_rootNoncommuting
#print axioms nativeGrayStepCheck_oneWirePrefix
end TrotterLongRangeResearch
