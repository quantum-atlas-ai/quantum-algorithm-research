import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledAxisError
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeFrameOrientation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayFrame

/-! Independent consumers of the native-frame bridges. The statements retain
the complete input types and distinguish an ideal axis from its actual
Gaussian approximation. These are local matrix checks, not a certificate for
the full Python compiler or its classical costs. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem nativeFrameCheck_oneProduct (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisOneProduct A s-controlledAxisOneProduct B s‖ ≤ 2*‖A-B‖ :=
  controlledAxisOneProduct_perturbation A B s hA hB

theorem nativeFrameCheck_twoProduct (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisTwoProduct A s-controlledAxisTwoProduct B s‖ ≤ 4*‖A-B‖ :=
  controlledAxisTwoProduct_perturbation A B s hA hB

theorem nativeFrameCheck_oneSchedule (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisOneSchedule A s-controlledAxisOneSchedule B s‖ ≤ 2*‖A-B‖ :=
  controlledAxisOneSchedule_perturbation A B s hA hB

theorem nativeFrameCheck_twoSchedule (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisTwoSchedule A s-controlledAxisTwoSchedule B s‖ ≤ 4*‖A-B‖ :=
  controlledAxisTwoSchedule_perturbation A B s hA hB

/-- Only B has the axis property; the actual A may leak on unselected inputs. -/
theorem nativeFrameCheck_oneError (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (e : ℝ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) (he : ‖A-B‖ ≤ e) :
    ‖controlledAxisOneSchedule A s-controlledAxisOneTarget s (B^2)‖ ≤ 2*e :=
  controlledAxisOneSchedule_error A B s e hA hB haxis he

theorem nativeFrameCheck_twoError (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (e : ℝ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) (he : ‖A-B‖ ≤ e) :
    ‖controlledAxisTwoSchedule A s-controlledAxisTwoTarget s (B^4)‖ ≤ 4*e :=
  controlledAxisTwoSchedule_error A B s e hA hB haxis he

/-- This consumer obtains actual-root unitarity from the same word it executes. -/
theorem nativeFrameCheck_gaussianRoot (word : List (Fin 4))
    (B : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 × Fin 2) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖ ≤ e) :
    ‖controlledAxisTwoSchedule (gaussianWordMatrix word) s-
      controlledAxisTwoTarget s (B^4)‖ ≤ 4*e :=
  controlledAxisTwoSchedule_error (gaussianWordMatrix word) B s e
    (gaussianWordMatrix_unitary word) hB haxis he

theorem nativeFrameCheck_oneExact (B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) :
    controlledAxisOneSchedule B s=controlledAxisOneTarget s (B^2) :=
  controlledAxisOneSchedule_exact B s hB haxis

theorem nativeFrameCheck_twoExact (B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) :
    controlledAxisTwoSchedule B s=controlledAxisTwoTarget s (B^4) :=
  controlledAxisTwoSchedule_exact B s hB haxis

/-- A genuine two-letter Gaussian root, not an arbitrary foreign gate.
For the zero-selected pattern the control-one sector is not the identity. -/
theorem nativeFrameCheck_unselected_entry :
    controlledAxisOneSchedule (gaussianWordMatrix [0,1]) 0
      (![1,0] : Fin 2 → Fin 2) ![1,1]=(384+288*Complex.I)/625 := by
  rw [controlledAxisOneSchedule_product]
  change controlledAxisOneProduct (gaussianWordMatrix [0,1]) 0 (1,0) (1,1)=_
  have hA : gaussianWordMatrix [0,1]=gaussianUY*gaussianUZ := by
    simp [gaussianWordMatrix,gaussianGateMatrix]
  rw [hA]
  norm_num [controlledAxisOneProduct,targetRotationLift,TensorGate,pairCnot,
    relabelGate,CNOT,permMatrix,cnotFlip,boolEquivFin2,gaussianUY,gaussianUZ,
    Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring_nf
  norm_num
  ring

theorem nativeFrameCheck_unselected_nonzero :
    controlledAxisOneSchedule (gaussianWordMatrix [0,1]) 0
      (![1,0] : Fin 2 → Fin 2) ![1,1]≠0 := by
  rw [nativeFrameCheck_unselected_entry]
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

/-- Removing the ideal-axis hypothesis would make even this native word fail. -/
theorem nativeFrameCheck_not_exact_control :
    controlledAxisOneSchedule (gaussianWordMatrix [0,1]) 0≠
      controlledAxisOneTarget 0 ((gaussianWordMatrix [0,1])^2) := by
  intro he
  have h := congrArg (fun M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ =>
    M ![1,0] ![1,1]) he
  have hzero : controlledAxisOneTarget 0 ((gaussianWordMatrix [0,1])^2)
      (![1,0] : Fin 2 → Fin 2) ![1,1]=0 := by
    simp [controlledAxisOneTarget]
  exact nativeFrameCheck_unselected_nonzero (h.trans hzero)

theorem nativeFrameCheck_bigEndian {n : ℕ} (i : Fin (2^n)) (w : Fin n) :
    (((nativeBigEndianEquiv n).symm i) w).val=
      (i.val >>> (n-1-w.val)) &&& 1 :=
  nativeBigEndianEquiv_symm_basisBit i w

theorem nativeFrameCheck_helperLeading {n : ℕ} (x : Fin n → Fin 2) :
    (nativeBigEndianEquiv (n+1) (helperFirstEquiv n (Sum.inl x))).val=
      (nativeBigEndianEquiv n x).val ∧
    (nativeBigEndianEquiv (n+1) (helperFirstEquiv n (Sum.inr x))).val=
      2^n+(nativeBigEndianEquiv n x).val :=
  ⟨nativeBigEndianEquiv_helper_zero x,nativeBigEndianEquiv_helper_one x⟩

theorem nativeFrameCheck_zeroWires :
    (nativeBigEndianEquiv 0 (fun i => Fin.elim0 i)).val=0 :=
  nativeBigEndianEquiv_zero

theorem nativeFrameCheck_allThreeBitRows :
    (List.finRange 8).map (fun i => List.ofFn ((nativeBigEndianEquiv 3).symm i))=
      [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]] :=
  nativeBigEndianEquiv_three_table

theorem nativeFrameCheck_adjacentPrefix :
    nativeGrayPrefix (![0] : Fin 1 → Fin 2) ![1]=[] := by decide

theorem nativeFrameCheck_adjacentEndpoint :
    nativeGrayEndpoint (![0] : Fin 1 → Fin 2) ![1]
      (nativeGrayPrefix ![0] ![1])=![0] := by
  rw [nativeFrameCheck_adjacentPrefix]
  rfl

/-- High-to-low transport: p=4, q=1, first wire is flipped negatively,
and the last differing wire remains for the middle operation. -/
theorem nativeFrameCheck_highLowAddress :
    nativeDifferentWires (![1,0,0] : Fin 3 → Fin 2) ![0,0,1]=[0,2] ∧
    nativeGrayPrefix (![1,0,0] : Fin 3 → Fin 2) ![0,0,1]=[0] ∧
    nativeGrayTargets (![1,0,0] : Fin 3 → Fin 2) ![0,0,1] [0]=[0] := by decide

theorem nativeFrameCheck_grayConjugation {n : ℕ} (x y : Fin n → Fin 2)
    (hxy : x≠y) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (nativeGrayFrameProduct x y)ᴴ*
      matrixFrameMatrix
        ⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
          nativeBigEndianEquiv n y,A⟩*nativeGrayFrameProduct x y=
      matrixFrameMatrix ⟨nativeBigEndianEquiv n x,nativeBigEndianEquiv n y,A⟩ :=
  nativeGrayFrameProduct_conjugation x y hxy A

theorem nativeFrameCheck_signedTransport {D : ℕ} (p q : Fin D) (rs : List (Fin D))
    (h : signedTransportLegal p rs) (hq : q ∉ p::rs)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (matrixFrameProduct (signedTransportFrames p rs))ᴴ*
      matrixFrameMatrix ⟨signedTransportEnd p rs,q,A⟩*
      matrixFrameProduct (signedTransportFrames p rs)=matrixFrameMatrix ⟨p,q,A⟩ :=
  signedTransport_frame_conjugation p q rs h hq A

theorem nativeFrameCheck_orientedWord (word : List (Fin 4)) :
    gaussianWordMatrix (word.map gaussianAdjointLabel)=
      frameBasisFlip (gaussianWordMatrix word) :=
  frameGaussianPointwiseWord_matrix word

theorem nativeFrameCheck_reversedEndpoints {D : ℕ} (p q : Fin D) (hpq : p≠q)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixFrameMatrix (⟨p,q,A⟩ : MatrixFrame D)=
      matrixFrameMatrix (⟨q,p,frameBasisFlip A⟩ : MatrixFrame D) :=
  matrixFrameMatrix_swapped p q hpq A

theorem nativeFrameCheck_orientationIsNotInverse :
    frameGaussianPointwiseWord [0,1]=[2,3] ∧
    gaussianInverseWord [0,1]=[3,2] ∧
    gaussianWordMatrix (frameGaussianPointwiseWord [0,1])≠
      gaussianWordMatrix (gaussianInverseWord [0,1]) :=
  ⟨frameGaussianPointwise_literal.1,frameGaussianPointwise_literal.2,
    frameGaussianPointwise_not_inverse⟩

#print axioms nativeFrameCheck_oneProduct
#print axioms nativeFrameCheck_twoProduct
#print axioms nativeFrameCheck_oneSchedule
#print axioms nativeFrameCheck_twoSchedule
#print axioms nativeFrameCheck_oneError
#print axioms nativeFrameCheck_twoError
#print axioms nativeFrameCheck_gaussianRoot
#print axioms nativeFrameCheck_oneExact
#print axioms nativeFrameCheck_twoExact
#print axioms nativeFrameCheck_unselected_entry
#print axioms nativeFrameCheck_unselected_nonzero
#print axioms nativeFrameCheck_not_exact_control
#print axioms nativeFrameCheck_bigEndian
#print axioms nativeFrameCheck_helperLeading
#print axioms nativeFrameCheck_zeroWires
#print axioms nativeFrameCheck_allThreeBitRows
#print axioms nativeFrameCheck_adjacentPrefix
#print axioms nativeFrameCheck_adjacentEndpoint
#print axioms nativeFrameCheck_highLowAddress
#print axioms nativeFrameCheck_grayConjugation
#print axioms nativeFrameCheck_signedTransport
#print axioms nativeFrameCheck_orientedWord
#print axioms nativeFrameCheck_reversedEndpoints
#print axioms nativeFrameCheck_orientationIsNotInverse
end TrotterLongRangeResearch
