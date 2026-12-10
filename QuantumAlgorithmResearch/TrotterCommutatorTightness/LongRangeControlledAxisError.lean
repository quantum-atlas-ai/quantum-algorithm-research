import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledAxisSchedule

/-! Full-matrix stability of the actual Gray schedules for every selected
control pattern. Only the ideal root satisfies the axis identity; the
synthesized root may act nontrivially on unselected control sectors. -/
set_option autoImplicit false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open scoped Classical Matrix.Norms.L2Operator

private def rootChoice (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :=
  if b then A else Aᴴ

private theorem rootChoice_unitary (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    rootChoice b A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  cases b
  · change Aᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using hA.1
  · exact hA

private theorem rootChoice_error (b : Bool) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖rootChoice b A-rootChoice b B‖=‖A-B‖ := by
  cases b
  · change ‖Aᴴ-Bᴴ‖=‖A-B‖
    rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  · rfl

private theorem unitary_pair_error {I : Type} [Fintype I] [DecidableEq I]
    (U V P Q : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (e f : ℝ) (he : ‖U-V‖ ≤ e) (hf : ‖P-Q‖ ≤ f) :
    ‖U*P-V*Q‖ ≤ e+f := by
  have hh := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error U P V Q
    (l2_norm_unitary_le_one hU) (l2_norm_unitary_le_one hQ)
  linarith

private theorem targetChoice_pair_error (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (b : Bool)
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖C*targetRotationLift (rootChoice b A)-C*targetRotationLift (rootChoice b B)‖ ≤ ‖A-B‖ := by
  have hh := unitary_pair_error C C (targetRotationLift (rootChoice b A))
    (targetRotationLift (rootChoice b B)) hC
    (targetRotationLift_unitary _ (rootChoice_unitary b B hB)) 0 ‖A-B‖ (by simp)
    (by rw [targetRotationLift_error,rootChoice_error])
  simpa using hh

private theorem targetChoice_triple_error (C : Matrix TripleWire TripleWire ℂ)
    (hC : C ∈ Matrix.unitaryGroup TripleWire ℂ) (b : Bool)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖C*tripleTargetLift (rootChoice b A)-C*tripleTargetLift (rootChoice b B)‖ ≤ ‖A-B‖ := by
  have hh := unitary_pair_error C C (tripleTargetLift (rootChoice b A))
    (tripleTargetLift (rootChoice b B)) hC
    (tripleTargetLift_unitary _ (rootChoice_unitary b B hB)) 0 ‖A-B‖ (by simp)
    (by rw [tripleTargetLift_error,rootChoice_error])
  simpa using hh

theorem controlledAxisOneProduct_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisOneProduct A s-controlledAxisOneProduct B s‖ ≤ 2*‖A-B‖ := by
  let b := decide (s=0)
  have hh := unitary_pair_error
    (pairCnot*targetRotationLift (rootChoice b A))
    (pairCnot*targetRotationLift (rootChoice b B))
    (pairCnot*targetRotationLift A) (pairCnot*targetRotationLift B)
    (mul_mem pairCnot_unitary (targetRotationLift_unitary _ (rootChoice_unitary b A hA)))
    (mul_mem pairCnot_unitary (targetRotationLift_unitary B hB)) ‖A-B‖ ‖A-B‖
    (targetChoice_pair_error _ pairCnot_unitary b A B hB)
    (targetChoice_pair_error _ pairCnot_unitary true A B hB)
  simpa [controlledAxisOneProduct,rootChoice,b,Matrix.mul_assoc,two_mul] using hh

theorem controlledAxisTwoProduct_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisTwoProduct A s-controlledAxisTwoProduct B s‖ ≤ 4*‖A-B‖ := by
  let F (b c : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) :=
    (tripleCnot0*tripleTargetLift (rootChoice b M))*
      (tripleCnot1*tripleTargetLift (rootChoice c M))
  have hF (b c : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
      (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) : F b c M ∈ Matrix.unitaryGroup TripleWire ℂ :=
    mul_mem (mul_mem tripleCnot0_unitary (tripleTargetLift_unitary _ (rootChoice_unitary b M hM)))
      (mul_mem tripleCnot1_unitary (tripleTargetLift_unitary _ (rootChoice_unitary c M hM)))
  have hE (b c : Bool) : ‖F b c A-F b c B‖ ≤ 2*‖A-B‖ := by
    have hh := unitary_pair_error
      (tripleCnot0*tripleTargetLift (rootChoice b A))
      (tripleCnot0*tripleTargetLift (rootChoice b B))
      (tripleCnot1*tripleTargetLift (rootChoice c A))
      (tripleCnot1*tripleTargetLift (rootChoice c B))
      (mul_mem tripleCnot0_unitary (tripleTargetLift_unitary _ (rootChoice_unitary b A hA)))
      (mul_mem tripleCnot1_unitary (tripleTargetLift_unitary _ (rootChoice_unitary c B hB)))
      ‖A-B‖ ‖A-B‖
      (targetChoice_triple_error _ tripleCnot0_unitary b A B hB)
      (targetChoice_triple_error _ tripleCnot1_unitary c A B hB)
    simpa only [F,two_mul] using hh
  let b := decide (s.1=0)
  let c := decide (s.1=s.2)
  let d := decide (s.2=0)
  have hh := unitary_pair_error (F b c A) (F b c B) (F d true A) (F d true B)
    (hF b c A hA) (hF d true B hB) (2*‖A-B‖) (2*‖A-B‖) (hE b c) (hE d true)
  have he : 2*‖A-B‖+2*‖A-B‖=4*‖A-B‖ := by ring
  rw [he] at hh
  simpa [F,controlledAxisTwoProduct,rootChoice,b,c,d,Matrix.mul_assoc] using hh

theorem controlledAxisOneSchedule_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisOneSchedule A s-controlledAxisOneSchedule B s‖ ≤ 2*‖A-B‖ := by
  rw [controlledAxisOneSchedule_product,controlledAxisOneSchedule_product,l2_norm_relabelGate_sub]
  exact controlledAxisOneProduct_perturbation A B s hA hB

theorem controlledAxisTwoSchedule_perturbation (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖controlledAxisTwoSchedule A s-controlledAxisTwoSchedule B s‖ ≤ 4*‖A-B‖ := by
  rw [controlledAxisTwoSchedule_product,controlledAxisTwoSchedule_product,l2_norm_relabelGate_sub]
  exact controlledAxisTwoProduct_perturbation A B s hA hB

theorem controlledAxisOneSchedule_error (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2) (e : ℝ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) (he : ‖A-B‖ ≤ e) :
    ‖controlledAxisOneSchedule A s-controlledAxisOneTarget s (B^2)‖ ≤ 2*e := by
  rw [← controlledAxisOneSchedule_exact B s hB haxis]
  exact (controlledAxisOneSchedule_perturbation A B s hA hB).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

theorem controlledAxisTwoSchedule_error (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin 2 × Fin 2) (e : ℝ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) (he : ‖A-B‖ ≤ e) :
    ‖controlledAxisTwoSchedule A s-controlledAxisTwoTarget s (B^4)‖ ≤ 4*e := by
  rw [← controlledAxisTwoSchedule_exact B s hB haxis]
  exact (controlledAxisTwoSchedule_perturbation A B s hA hB).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

#print axioms controlledAxisOneProduct_perturbation
#print axioms controlledAxisTwoProduct_perturbation
#print axioms controlledAxisOneSchedule_perturbation
#print axioms controlledAxisTwoSchedule_perturbation
#print axioms controlledAxisOneSchedule_error
#print axioms controlledAxisTwoSchedule_error
end TrotterLongRangeResearch
