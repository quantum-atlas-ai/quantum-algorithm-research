import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeBitBasis
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeMatrixFrameCertificate

/-! Reversing the ordered endpoints of a two-level frame flips its block
basis. The actual Gaussian compiler maps labels pointwise; it does not reverse
the middle word and does not replace its whole matrix by an adjoint. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def frameBasisFlip (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  relabelGate (Equiv.swap (0 : Fin 2) 1) A

theorem frameBasisFlip_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    frameBasisFlip A i j=A (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := rfl

theorem frameBasisFlip_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frameBasisFlip (frameBasisFlip A)=A := by
  ext i j
  simp only [frameBasisFlip_apply,Equiv.swap_apply_self]

theorem frameBasisFlip_one : frameBasisFlip (1 : Matrix (Fin 2) (Fin 2) ℂ)=1 :=
  CircuitRelabel.relabelGate_one _

theorem frameBasisFlip_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    frameBasisFlip (A*B)=frameBasisFlip A*frameBasisFlip B :=
  CircuitRelabel.relabelGate_mul (Equiv.swap (0 : Fin 2) 1) A B

theorem frameBasisFlip_adjoint (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frameBasisFlip Aᴴ=(frameBasisFlip A)ᴴ := rfl

theorem frameBasisFlip_unitary (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frameBasisFlip A ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔ A ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  relabelGate_mem_unitaryGroup _ A

theorem frameBasisFlip_error (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖frameBasisFlip A-frameBasisFlip B‖=‖A-B‖ :=
  l2_norm_relabelGate_sub _ A B

theorem frameBasisFlip_conjugation (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frameBasisFlip A=!![(0 : ℂ),1;1,0]*A*!![(0 : ℂ),1;1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameBasisFlip_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]

theorem frameBasisFlip_gaussian (l : Fin 4) :
    frameBasisFlip (gaussianGateMatrix l)=gaussianGateMatrix (gaussianAdjointLabel l) := by
  fin_cases l
  · change frameBasisFlip gaussianUZ=gaussianUZᴴ
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frameBasisFlip_apply,gaussianUZ,Matrix.conjTranspose_apply]
    all_goals ring
  · change frameBasisFlip gaussianUY=gaussianUYᴴ
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frameBasisFlip_apply,gaussianUY,Matrix.conjTranspose_apply]
  · change frameBasisFlip gaussianUZᴴ=gaussianUZ
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frameBasisFlip_apply,gaussianUZ,Matrix.conjTranspose_apply]
    all_goals ring
  · change frameBasisFlip gaussianUYᴴ=gaussianUY
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frameBasisFlip_apply,gaussianUY,Matrix.conjTranspose_apply]

theorem frameGaussianLabel_xor_two (l : Fin 4) :
    (gaussianAdjointLabel l).val=l.val ^^^ 2 := by
  fin_cases l <;> rfl

def frameGaussianPointwiseWord (word : List (Fin 4)) : List (Fin 4) :=
  word.map gaussianAdjointLabel

/-- Labels are mapped in their original chronological order. -/
theorem frameGaussianPointwiseWord_matrix (word : List (Fin 4)) :
    gaussianWordMatrix (frameGaussianPointwiseWord word)=frameBasisFlip (gaussianWordMatrix word) := by
  induction word with
  | nil => exact frameBasisFlip_one.symm
  | cons l word ih =>
    change gaussianWordMatrix (gaussianAdjointLabel l::frameGaussianPointwiseWord word)=_
    rw [gaussianWordMatrix_cons,gaussianWordMatrix_cons,ih,
      ← frameBasisFlip_gaussian,frameBasisFlip_mul]

theorem frameGaussianPointwiseWord_chronological (word : List (Fin 4)) :
    operation gaussianGateMatrix (frameGaussianPointwiseWord word)=
      frameBasisFlip (operation gaussianGateMatrix word) := by
  simpa only [operation_eq_prod,gaussianWordMatrix] using! frameGaussianPointwiseWord_matrix word

theorem frameGaussianPointwise_literal :
    frameGaussianPointwiseWord [0,1]=[2,3] ∧ gaussianInverseWord [0,1]=[3,2] := by decide

theorem frameGaussianPointwise_noncommuting_entry :
    gaussianWordMatrix (frameGaussianPointwiseWord [0,1]) 0 1=(12+16*Complex.I)/25 := by
  change gaussianWordMatrix [2,3] 0 1=_
  rw [gaussianWordMatrix_cons,gaussianWordMatrix_cons,gaussianWordMatrix_nil,Matrix.one_mul]
  change (gaussianUYᴴ*gaussianUZᴴ) 0 1=_
  norm_num [gaussianUZ,gaussianUY,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,map_ofNat]
  ring

theorem frameGaussianInverse_noncommuting_entry :
    gaussianWordMatrix (gaussianInverseWord [0,1]) 0 1=(12-16*Complex.I)/25 := by
  change gaussianWordMatrix [3,2] 0 1=_
  rw [gaussianWordMatrix_cons,gaussianWordMatrix_cons,gaussianWordMatrix_nil,Matrix.one_mul]
  change (gaussianUZᴴ*gaussianUYᴴ) 0 1=_
  norm_num [gaussianUZ,gaussianUY,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,map_ofNat]
  ring

theorem frameGaussianPointwise_not_inverse :
    gaussianWordMatrix (frameGaussianPointwiseWord [0,1])≠gaussianWordMatrix (gaussianInverseWord [0,1]) := by
  intro he
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).im) he
  change (gaussianWordMatrix (frameGaussianPointwiseWord [0,1]) 0 1).im=
    (gaussianWordMatrix (gaussianInverseWord [0,1]) 0 1).im at hh
  rw [frameGaussianPointwise_noncommuting_entry,frameGaussianInverse_noncommuting_entry] at hh
  norm_num at hh

/-- Swapping the ordered endpoints requires exactly XAX on the local block;
all other ambient matrix entries remain the identity. -/
theorem matrixFrameMatrix_swapped {D : ℕ} (p q : Fin D) (hpq : p≠q)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixFrameMatrix (⟨p,q,A⟩ : MatrixFrame D)=
      matrixFrameMatrix (⟨q,p,frameBasisFlip A⟩ : MatrixFrame D) := by
  ext u v
  rw [matrixFrameMatrix_entry,matrixFrameMatrix_entry]
  simp only [frameBasisFlip_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  by_cases hup : u=p <;> by_cases huq : u=q <;>
    by_cases hvp : v=p <;> by_cases hvq : v=q <;> simp_all

#print axioms frameBasisFlip
#print axioms frameBasisFlip_apply
#print axioms frameBasisFlip_involutive
#print axioms frameBasisFlip_one
#print axioms frameBasisFlip_mul
#print axioms frameBasisFlip_adjoint
#print axioms frameBasisFlip_unitary
#print axioms frameBasisFlip_error
#print axioms frameBasisFlip_conjugation
#print axioms frameBasisFlip_gaussian
#print axioms frameGaussianLabel_xor_two
#print axioms frameGaussianPointwiseWord
#print axioms frameGaussianPointwiseWord_matrix
#print axioms frameGaussianPointwiseWord_chronological
#print axioms frameGaussianPointwise_literal
#print axioms frameGaussianPointwise_noncommuting_entry
#print axioms frameGaussianInverse_noncommuting_entry
#print axioms frameGaussianPointwise_not_inverse
#print axioms matrixFrameMatrix_swapped
end TrotterLongRangeResearch
