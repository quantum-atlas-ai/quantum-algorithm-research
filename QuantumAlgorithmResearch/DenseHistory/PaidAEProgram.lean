import QuantumAlgorithmResearch.DenseHistory.PaidAEWordPlan
import QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
import QuantumAlgorithmResearch.DenseHistory.PaidAEFourierContext
import QuantumAlgorithmResearch.DenseHistory.PaidAEThresholdContext
import QuantumAlgorithmResearch.DenseHistory.PaidAESeedMarkContext
import QuantumAlgorithmResearch.DenseHistory.PaidAEInitializationContext
import QuantumAlgorithmResearch.DenseHistory.PauliFinitePulseSequence
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Actual finite descriptor lowering in the one Common AE initialization frame.
The producer reads h,D, the finite A word, its real readout address, and three
finite precision parameters.  It never reads a matrix, aeAccessWord.fixed,
or a successful action/oracle law.  Constant component words are let-bound
before descriptor flatMap, including the same literal backward words.

The comparison product below is ordered after*before.  Every step acts on
the same Common.frame, and later actual unitaries propagate all previous
residuals.  No intermediate phase/flag/old-work reset is assumed.  Exact
initialization contributes no error; the only errors are the two controlled
A accesses per block and the two actual numerical Fourier words.

This module does not identify targetProgram with a Frozen counted circuit,
prove a BHMT probability law, or construct fresh median repetitions.  That
external reference identification remains a subsequent consumer.  The gate
ledger counts the complete emitted word and its literal inverse; it is not
a machine-time or fixed-alphabet synthesis theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEProgram

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev Descriptor := PaidAEWordPlan.Step

/-- A direct specification of each finite lowering branch, with no matrices. -/
def lowerStep (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) : Descriptor → List (Instruction (PaidAECommonFrame.physicalWidth h D))
  | .init => PaidAEInitializationContext.instructions h D Aword
  | .fourier => PaidAEFourierContext.instructions h D kF bPhi
  | .threshold t => PaidAEThresholdContext.instructions h D t
  | .mark => PaidAESeedMarkContext.markInstructions h r
  | .backward => wordAdjoint (PaidAECommonFrame.controlledA h D Aword bA)
  | .seedReflection => PaidAESeedMarkContext.seedInstructions h D
  | .forward => PaidAECommonFrame.controlledA h D Aword bA
  | .inverseFourier => PaidAEFourierContext.inverseInstructions h D kF bPhi

/-- Cache common words outside flatMap. Thresholds retain their finite index.
Output list copying and serialization remain part of the complete word cost. -/
def lowerSteps (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (ss : List Descriptor) :
    List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  let init := PaidAEInitializationContext.instructions h D Aword
  let fwd := PaidAECommonFrame.controlledA h D Aword bA
  let back := wordAdjoint fwd
  let seed := PaidAESeedMarkContext.seedInstructions h D
  let mark := PaidAESeedMarkContext.markInstructions h r
  let fourier := PaidAEFourierContext.instructions h D kF bPhi
  let inverseFourier := wordAdjoint fourier
  ss.flatMap (fun s => match s with
    | .init => init
    | .fourier => fourier
    | .threshold t => PaidAEThresholdContext.instructions h D t
    | .mark => mark
    | .backward => back
    | .seedReflection => seed
    | .forward => fwd
    | .inverseFourier => inverseFourier)

theorem lowerSteps_eq_flatMap (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (ss : List Descriptor) :
    lowerSteps h D Aword r kF bPhi bA ss=ss.flatMap (lowerStep h D Aword r kF bPhi bA) := rfl

theorem lowerSteps_nil (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) : lowerSteps h D Aword r kF bPhi bA []=[] := rfl

theorem lowerSteps_cons (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (s : Descriptor) (ss : List Descriptor) :
    lowerSteps h D Aword r kF bPhi bA (s::ss)=
      lowerStep h D Aword r kF bPhi bA s++lowerSteps h D Aword r kF bPhi bA ss := rfl

def instructions (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) (kF bPhi bA : ℕ) :
    List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  lowerSteps h D Aword r kF bPhi bA (PaidAEWordPlan.steps h)

def inverseInstructions (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) (kF bPhi bA : ℕ) :
    List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  wordAdjoint (instructions h D Aword r kF bPhi bA)

/-- Proof-side reference targets only; no ideal matrix enters the producer. -/
noncomputable def idealStep (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    Descriptor → Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ
  | .init => PaidAEInitializationContext.target h D Aword
  | .fourier => PaidAEFourierContext.target h D
  | .threshold t => PaidAEThresholdContext.target h D t
  | .mark => PaidAESeedMarkContext.markTarget h r
  | .backward => (PaidAECommonFrame.controlledTarget h D Aword)ᴴ
  | .seedReflection => PaidAESeedMarkContext.seedTarget h D
  | .forward => PaidAECommonFrame.controlledTarget h D Aword
  | .inverseFourier => (PaidAEFourierContext.target h D)ᴴ

noncomputable def targetProgram (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    List Descriptor → Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ
  | [] => 1
  | s::ss => targetProgram h D Aword r ss*idealStep h D Aword r s

noncomputable def target (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ :=
  targetProgram h D Aword r (PaidAEWordPlan.steps h)

noncomputable def controlError {D : ℕ} (Aword : List (Instruction D)) (bA : ℕ) : ℝ :=
  4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^bA

noncomputable def fourierError (h kF bPhi : ℕ) : ℝ :=
  PaidNumericalQFT.totalError kF bPhi (localQFT h)

noncomputable def stepError {D : ℕ} (h : ℕ) (Aword : List (Instruction D))
    (kF bPhi bA : ℕ) : Descriptor → ℝ
  | .forward | .backward => controlError Aword bA
  | .fourier | .inverseFourier => fourierError h kF bPhi
  | _ => 0

noncomputable def errorSum {D : ℕ} (h : ℕ) (Aword : List (Instruction D))
    (kF bPhi bA : ℕ) (ss : List Descriptor) : ℝ :=
  (ss.map (stepError h Aword kF bPhi bA)).sum

noncomputable def errorBudget {D : ℕ} (h : ℕ) (Aword : List (Instruction D))
    (kF bPhi bA : ℕ) : ℝ :=
  2*((2^h-1:ℕ):ℝ)*controlError Aword bA+2*fourierError h kF bPhi

def stepCost (h D : ℕ) (Aword : List (Instruction D)) : Descriptor → ℕ
  | .init => Aword.length
  | .forward | .backward => 31*Aword.length
  | .seedReflection => 31*TaylorZeroReflection.cost D
  | .mark => 5
  | .threshold _ => 600*h+301
  | .fourier | .inverseFourier => PaidNumericalQFT.gateBudget (localQFT h)

def feeSum (h D : ℕ) (Aword : List (Instruction D)) (ss : List Descriptor) : ℕ :=
  (ss.map (stepCost h D Aword)).sum

def blockCost (h D : ℕ) (Aword : List (Instruction D)) : ℕ :=
  62*Aword.length+31*TaylorZeroReflection.cost D+5+2*(600*h+301)

def gateBudget (h D : ℕ) (Aword : List (Instruction D)) : ℕ :=
  Aword.length+(2^h-1)*blockCost h D Aword+2*PaidNumericalQFT.gateBudget (localQFT h)

private theorem fourierTarget_unitary (h D : ℕ) :
    PaidAEFourierContext.target h D ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ := by
  apply tensorGate_unitary
  · exact (relabelGate_mem_unitaryGroup (bitVecEquiv h).symm _).mpr
      (qftMatrix_unitary (by positivity : 0<2^h))
  · exact (Matrix.unitaryGroup _ ℂ).one_mem

private theorem markTarget_unitary (h D : ℕ) (r : Fin D) :
    PaidAESeedMarkContext.markTarget h r ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ :=
  reference_unitary_of_intertwining _ _ _ (PaidAESeedMarkContext.mark_unitary h r)
    (PaidAECommonFrame.frame_isometry h D) (PaidAESeedMarkContext.mark_intertwining h r)

theorem idealStep_unitary (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) (s : Descriptor) :
    idealStep h D Aword r s ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ := by
  cases s with
  | init => exact PaidAEInitializationContext.target_unitary h D Aword hA
  | fourier => exact fourierTarget_unitary h D
  | threshold t => exact PaidAEThresholdContext.target_unitary h D t
  | mark => exact markTarget_unitary h D r
  | backward => exact adjoint_unitary (PaidAECommonFrame.controlledTarget_unitary h D Aword hA)
  | seedReflection => exact PaidAESeedMarkContext.seedTarget_unitary h D
  | forward => exact PaidAECommonFrame.controlledTarget_unitary h D Aword hA
  | inverseFourier => exact adjoint_unitary (fourierTarget_unitary h D)

theorem lowerStep_legal (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) (s : Descriptor) :
    reflectionLegal ((lowerStep h D Aword r kF bPhi bA s).map interpret) := by
  cases s with
  | init => exact (PaidAEInitializationContext.resources h D Aword hA).1
  | fourier => exact (PaidAEFourierContext.resources h D kF bPhi).1
  | threshold t => exact (PaidAEThresholdContext.resources h D t).1
  | mark => exact (PaidAESeedMarkContext.mark_resources h r).1
  | backward =>
    rw [lowerStep,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (PaidAECommonFrame.controlledA_resources h D Aword bA).1
  | seedReflection => exact (PaidAESeedMarkContext.seed_resources h D).1
  | forward => exact (PaidAECommonFrame.controlledA_resources h D Aword bA).1
  | inverseFourier => exact (PaidAEFourierContext.inverse_resources h D kF bPhi).1

private theorem exact_output {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (A : Matrix O O ℂ) (F : Matrix O I ℂ) (U : Matrix I I ℂ)
    (he : A*F=F*U) (ψ : QState I) :
    ‖toEuclidean_fromVec (A*ᵥ(F*ᵥψ)-F*ᵥ(U*ᵥψ))‖≤0*‖toEuclidean_fromVec ψ‖ := by
  have hh := congrArg (fun M => M*ᵥψ) he
  simp only [← Matrix.mulVec_mulVec] at hh
  rw [hh]
  simp [toEuclidean_fromVec]

theorem lowerStep_output_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret))
    (s : Descriptor) (ψ : QState (PaidAECommonFrame.Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (lowerStep h D Aword r kF bPhi bA s)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)-
        PaidAECommonFrame.frame h D*ᵥ(idealStep h D Aword r s*ᵥψ))‖≤
      stepError h Aword kF bPhi bA s*‖toEuclidean_fromVec ψ‖ := by
  cases s with
  | init => exact exact_output _ _ _ (PaidAEInitializationContext.intertwining h D Aword hA) ψ
  | fourier => exact PaidAEFourierContext.output_error h D kF bPhi ψ
  | threshold t => exact exact_output _ _ _ (PaidAEThresholdContext.intertwining h D t) ψ
  | mark => exact exact_output _ _ _ (PaidAESeedMarkContext.mark_intertwining h r) ψ
  | backward => exact PaidAECommonFrame.controlledA_inverse_output_error h D Aword bA hA ψ
  | seedReflection => exact exact_output _ _ _ (PaidAESeedMarkContext.seed_intertwining h D) ψ
  | forward => exact PaidAECommonFrame.controlledA_output_error h D Aword bA hA ψ
  | inverseFourier => exact PaidAEFourierContext.inverse_output_error h D kF bPhi ψ

theorem lowerSteps_legal (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) (ss : List Descriptor) :
    reflectionLegal ((lowerSteps h D Aword r kF bPhi bA ss).map interpret) := by
  induction ss with
  | nil => intro g hg; cases hg
  | cons s ss ih =>
    rw [lowerSteps_cons,List.map_append,reflectionLegal_append]
    exact ⟨lowerStep_legal h D Aword r kF bPhi bA hA s,ih⟩

theorem lowerSteps_unitary (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) (ss : List Descriptor) :
    matrix (lowerSteps h D Aword r kF bPhi bA ss) ∈
      Matrix.unitaryGroup (Reg (PaidAECommonFrame.physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (lowerSteps_legal h D Aword r kF bPhi bA hA ss)

theorem targetProgram_unitary (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) (ss : List Descriptor) :
    targetProgram h D Aword r ss ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ := by
  induction ss with
  | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
  | cons s ss ih => exact (Matrix.unitaryGroup _ ℂ).mul_mem ih (idealStep_unitary h D Aword r hA s)

/-- Generic ordered-list hybrid: all residuals propagate by later actual unitaries. -/
theorem lowerSteps_output_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret))
    (ss : List Descriptor) (ψ : QState (PaidAECommonFrame.Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (lowerSteps h D Aword r kF bPhi bA ss)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)-
        PaidAECommonFrame.frame h D*ᵥ(targetProgram h D Aword r ss*ᵥψ))‖≤
      errorSum h Aword kF bPhi bA ss*‖toEuclidean_fromVec ψ‖ := by
  induction ss generalizing ψ with
  | nil => simp [lowerSteps,matrix,reflectionProgramMatrix,targetProgram,errorSum,toEuclidean_fromVec]
  | cons s ss ih =>
    rw [lowerSteps_cons,matrix_append,targetProgram]
    change ‖toEuclidean_fromVec _‖≤
      (stepError h Aword kF bPhi bA s+errorSum h Aword kF bPhi bA ss)*‖toEuclidean_fromVec ψ‖
    exact PauliFinitePulseSequence.compose_output_error _ _ _ _ _
      (lowerSteps_unitary h D Aword r kF bPhi bA hA ss) (idealStep_unitary h D Aword r hA s)
      _ _ (lowerStep_output_error h D Aword r kF bPhi bA hA s) ih ψ

private theorem errorSum_append {D : ℕ} (h : ℕ) (Aword : List (Instruction D))
    (kF bPhi bA : ℕ) (u v : List Descriptor) :
    errorSum h Aword kF bPhi bA (u++v)=
      errorSum h Aword kF bPhi bA u+errorSum h Aword kF bPhi bA v := by
  simp only [errorSum,List.map_append,List.sum_append]

private theorem block_error {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) (kF bPhi bA t : ℕ) :
    errorSum h Aword kF bPhi bA (PaidAEWordPlan.block t)=2*controlError Aword bA := by
  simp only [errorSum,PaidAEWordPlan.block,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,stepError,zero_add,add_zero]
  ring

private theorem loop_error {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) (kF bPhi bA n : ℕ) :
    errorSum h Aword kF bPhi bA (PaidAEWordPlan.loop n)=(n:ℝ)*(2*controlError Aword bA) := by
  induction n with
  | zero => simp [PaidAEWordPlan.loop,errorSum]
  | succ n ih =>
    rw [PaidAEWordPlan.loop_succ,errorSum_append,ih,block_error]
    push_cast
    ring

theorem schedule_error {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) (kF bPhi bA : ℕ) :
    errorSum h Aword kF bPhi bA (PaidAEWordPlan.steps h)=errorBudget h Aword kF bPhi bA := by
  rw [PaidAEWordPlan.steps,errorSum_append,errorSum_append,loop_error]
  simp only [errorSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,stepError,zero_add,add_zero]
  unfold errorBudget
  ring

theorem output_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret))
    (ψ : QState (PaidAECommonFrame.Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (instructions h D Aword r kF bPhi bA)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)-
        PaidAECommonFrame.frame h D*ᵥ(target h D Aword r*ᵥψ))‖≤
      errorBudget h Aword kF bPhi bA*‖toEuclidean_fromVec ψ‖ := by
  simpa only [instructions,target,schedule_error] using
    lowerSteps_output_error h D Aword r kF bPhi bA hA (PaidAEWordPlan.steps h) ψ

theorem lowerStep_length_le (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (s : Descriptor) :
    (lowerStep h D Aword r kF bPhi bA s).length ≤ stepCost h D Aword s := by
  cases s with
  | init => exact le_of_eq (PaidAEInitializationContext.instructions_length h D Aword)
  | fourier =>
    simpa only [lowerStep,stepCost,gateCount_reflectionCompile,List.length_map] using
      (PaidAEFourierContext.resources h D kF bPhi).2.2.2
  | threshold t => exact PaidAEThresholdContext.instructions_length_le h D t
  | mark => exact le_of_eq (PaidAESeedMarkContext.mark_resources h r).2.1
  | backward =>
    rw [lowerStep,wordAdjoint_length]
    exact PaidAECommonFrame.controlledA_length_le h D Aword bA
  | seedReflection =>
    simpa only [lowerStep,stepCost,gateCount_reflectionCompile,List.length_map] using
      (PaidAESeedMarkContext.seed_resources h D).2.2
  | forward => exact PaidAECommonFrame.controlledA_length_le h D Aword bA
  | inverseFourier =>
    simpa only [lowerStep,stepCost,gateCount_reflectionCompile,List.length_map] using
      (PaidAEFourierContext.inverse_resources h D kF bPhi).2.2.2

theorem lowerSteps_length_le (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (ss : List Descriptor) :
    (lowerSteps h D Aword r kF bPhi bA ss).length≤feeSum h D Aword ss := by
  induction ss with
  | nil => simp [lowerSteps,feeSum]
  | cons s ss ih =>
    simpa only [lowerSteps_cons,List.length_append,feeSum,List.map_cons,List.sum_cons] using
      Nat.add_le_add (lowerStep_length_le h D Aword r kF bPhi bA s) ih

private theorem feeSum_append (h D : ℕ) (Aword : List (Instruction D)) (u v : List Descriptor) :
    feeSum h D Aword (u++v)=feeSum h D Aword u+feeSum h D Aword v := by
  simp only [feeSum,List.map_append,List.sum_append]

private theorem block_fee (h D : ℕ) (Aword : List (Instruction D)) (t : ℕ) :
    feeSum h D Aword (PaidAEWordPlan.block t)=blockCost h D Aword := by
  simp only [feeSum,PaidAEWordPlan.block,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,stepCost]
  unfold blockCost
  omega

private theorem loop_fee (h D : ℕ) (Aword : List (Instruction D)) (n : ℕ) :
    feeSum h D Aword (PaidAEWordPlan.loop n)=n*blockCost h D Aword := by
  induction n with
  | zero => simp [PaidAEWordPlan.loop,feeSum]
  | succ n ih =>
    rw [PaidAEWordPlan.loop_succ,feeSum_append,ih,block_fee,Nat.succ_mul]

theorem schedule_fee (h D : ℕ) (Aword : List (Instruction D)) :
    feeSum h D Aword (PaidAEWordPlan.steps h)=gateBudget h D Aword := by
  rw [PaidAEWordPlan.steps,feeSum_append,feeSum_append,loop_fee]
  simp only [feeSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,stepCost]
  unfold gateBudget
  omega

theorem instructions_length_le (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) : (instructions h D Aword r kF bPhi bA).length≤gateBudget h D Aword := by
  simpa only [instructions,schedule_fee] using
    lowerSteps_length_le h D Aword r kF bPhi bA (PaidAEWordPlan.steps h)

theorem resources (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((instructions h D Aword r kF bPhi bA).map interpret) ∧
      QueryCount (reflectionCompile ((instructions h D Aword r kF bPhi bA).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h D Aword r kF bPhi bA).map interpret))≤gateBudget h D Aword := by
  refine ⟨lowerSteps_legal h D Aword r kF bPhi bA hA _,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact instructions_length_le h D Aword r kF bPhi bA

theorem instructions_unitary (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) :
    matrix (instructions h D Aword r kF bPhi bA) ∈
      Matrix.unitaryGroup (Reg (PaidAECommonFrame.physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources h D Aword r kF bPhi bA hA).1

theorem errorBudget_nonneg {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) (kF bPhi bA : ℕ) :
    0≤errorBudget h Aword kF bPhi bA := by
  unfold errorBudget controlError fourierError PaidNumericalQFT.totalError
  positivity

theorem operator_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) :
    ‖matrix (instructions h D Aword r kF bPhi bA)*PaidAECommonFrame.frame h D-
      PaidAECommonFrame.frame h D*target h D Aword r‖≤errorBudget h Aword kF bPhi bA :=
  PauliFiniteEnvironmentEvolution.operator_error_of_full_output _ _ _ _
    (errorBudget_nonneg h Aword kF bPhi bA) (output_error h D Aword r kF bPhi bA hA)

theorem inverse_matrix (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) :
    matrix (inverseInstructions h D Aword r kF bPhi bA)=
      (matrix (instructions h D Aword r kF bPhi bA))ᴴ :=
  matrix_wordAdjoint _ (resources h D Aword r kF bPhi bA hA).1

theorem inverse_output_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret))
    (ψ : QState (PaidAECommonFrame.Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (inverseInstructions h D Aword r kF bPhi bA)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)-
        PaidAECommonFrame.frame h D*ᵥ((target h D Aword r)ᴴ*ᵥψ))‖≤
      errorBudget h Aword kF bPhi bA*‖toEuclidean_fromVec ψ‖ := by
  rw [inverse_matrix h D Aword r kF bPhi bA hA]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (instructions_unitary h D Aword r kF bPhi bA hA)
    (targetProgram_unitary h D Aword r hA (PaidAEWordPlan.steps h)) _
    (output_error h D Aword r kF bPhi bA hA) ψ

theorem inverse_operator_error (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) :
    ‖matrix (inverseInstructions h D Aword r kF bPhi bA)*PaidAECommonFrame.frame h D-
      PaidAECommonFrame.frame h D*(target h D Aword r)ᴴ‖≤errorBudget h Aword kF bPhi bA :=
  PauliFiniteEnvironmentEvolution.operator_error_of_full_output _ _ _ _
    (errorBudget_nonneg h Aword kF bPhi bA) (inverse_output_error h D Aword r kF bPhi bA hA)

theorem inverse_resources (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((inverseInstructions h D Aword r kF bPhi bA).map interpret) ∧
      (inverseInstructions h D Aword r kF bPhi bA).length=(instructions h D Aword r kF bPhi bA).length ∧
      QueryCount (reflectionCompile ((inverseInstructions h D Aword r kF bPhi bA).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions h D Aword r kF bPhi bA).map interpret))≤gateBudget h D Aword := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources h D Aword r kF bPhi bA hA).1
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length]
    exact instructions_length_le h D Aword r kF bPhi bA

/-- The degenerate counter still executes the one actual unconditional A. -/
theorem instructions_zero_counter (D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) : instructions 0 D Aword r kF bPhi bA=
      PaidAEInitializationContext.instructions 0 D Aword := by
  have hf : PaidAEFourierContext.instructions 0 D kF bPhi=[] := rfl
  have hb : PaidAEFourierContext.inverseInstructions 0 D kF bPhi=[] := rfl
  rw [instructions,lowerSteps_eq_flatMap,PaidAEWordPlan.steps_zero]
  simp only [List.flatMap_cons,List.flatMap_nil,lowerStep,hf,hb,List.append_nil]

end QuantumAlgorithmResearch.DenseHistory.PaidAEProgram
