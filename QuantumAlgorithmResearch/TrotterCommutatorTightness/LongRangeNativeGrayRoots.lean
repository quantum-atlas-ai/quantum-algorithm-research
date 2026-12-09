import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledAxisSchedule
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSignedFrameTransport

/-! Ideal RY roots used by the signed Gray transport. The half- and
quarter-root powers are derived by rotation composition, without numerical
radical approximations. Actual root production and its errors remain separate. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open scoped Classical Matrix.Norms.L2Operator

theorem nativeGrayRotationY_adjoint (t : ℝ) :
    (rotationY t)ᴴ=rotationY (-t) := by
  have h (A : Matrix Bool Bool ℂ) :
      (relabelGate boolEquivFin2 A)ᴴ=relabelGate boolEquivFin2 Aᴴ := rfl
  simp only [rotationY,h,qubitEulerRotation_conjTranspose]

theorem nativeGrayRotationY_mul (s t : ℝ) :
    rotationY s*rotationY t=rotationY (s+t) := by
  simp only [rotationY,← CircuitRelabel.relabelGate_mul,qubitEulerRotation_mul,neg_add]

private theorem nativeGrayAxisX_relabel :
    axisScheduleX=relabelGate boolEquivFin2 PauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axisScheduleX,relabelGate,PauliX,permMatrix,boolEquivFin2]

theorem nativeGrayRotationY_axis (t : ℝ) :
    axisScheduleX*rotationY t*axisScheduleX=(rotationY t)ᴴ := by
  rw [nativeGrayRotationY_adjoint]
  simp only [nativeGrayAxisX_relabel,rotationY,← CircuitRelabel.relabelGate_mul,
    pauliX_mul_qubitEulerRotation]

theorem nativeGrayRotationY_pi : rotationY Real.pi=signedFrameJ := by
  rw [rotationY_eq_trig]
  simp [signedFrameJ,Real.cos_pi_div_two,Real.sin_pi_div_two]

theorem nativeGrayJ_adjoint : signedFrameJᴴ=rotationY (-Real.pi) := by
  rw [← nativeGrayRotationY_pi,nativeGrayRotationY_adjoint]

/-- Positive root for one control on two physical wires. -/
def nativeGrayHalfRoot : Matrix (Fin 2) (Fin 2) ℂ := rotationY (Real.pi/2)

/-- Positive root for two controls on three physical wires. -/
def nativeGrayQuarterRoot : Matrix (Fin 2) (Fin 2) ℂ := rotationY (Real.pi/4)

theorem nativeGrayHalfRoot_unitary :
    nativeGrayHalfRoot ∈ Matrix.unitaryGroup (Fin 2) ℂ := rotationY_unitary _

theorem nativeGrayQuarterRoot_unitary :
    nativeGrayQuarterRoot ∈ Matrix.unitaryGroup (Fin 2) ℂ := rotationY_unitary _

theorem nativeGrayHalfRoot_axis :
    axisScheduleX*nativeGrayHalfRoot*axisScheduleX=nativeGrayHalfRootᴴ :=
  nativeGrayRotationY_axis _

theorem nativeGrayQuarterRoot_axis :
    axisScheduleX*nativeGrayQuarterRoot*axisScheduleX=nativeGrayQuarterRootᴴ :=
  nativeGrayRotationY_axis _

theorem nativeGrayHalfRoot_square : nativeGrayHalfRoot^2=signedFrameJ := by
  rw [nativeGrayHalfRoot,pow_two,nativeGrayRotationY_mul,
    show Real.pi/2+Real.pi/2=Real.pi by ring,nativeGrayRotationY_pi]

theorem nativeGrayQuarterRoot_square : nativeGrayQuarterRoot^2=nativeGrayHalfRoot := by
  rw [nativeGrayQuarterRoot,nativeGrayHalfRoot,pow_two,nativeGrayRotationY_mul]
  congr 1
  ring

theorem nativeGrayQuarterRoot_fourth : nativeGrayQuarterRoot^4=signedFrameJ := by
  calc
    nativeGrayQuarterRoot^4=(nativeGrayQuarterRoot^2)^2 := pow_mul _ 2 2
    _=nativeGrayHalfRoot^2 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A^2)
      nativeGrayQuarterRoot_square
    _=signedFrameJ := nativeGrayHalfRoot_square

#print axioms nativeGrayRotationY_adjoint
#print axioms nativeGrayRotationY_mul
#print axioms nativeGrayRotationY_axis
#print axioms nativeGrayRotationY_pi
#print axioms nativeGrayJ_adjoint
#print axioms nativeGrayHalfRoot
#print axioms nativeGrayQuarterRoot
#print axioms nativeGrayHalfRoot_unitary
#print axioms nativeGrayQuarterRoot_unitary
#print axioms nativeGrayHalfRoot_axis
#print axioms nativeGrayQuarterRoot_axis
#print axioms nativeGrayHalfRoot_square
#print axioms nativeGrayQuarterRoot_square
#print axioms nativeGrayQuarterRoot_fourth
end TrotterLongRangeResearch
