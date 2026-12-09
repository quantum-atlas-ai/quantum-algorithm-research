import QuantumAlgorithmResearch.DenseHistory.PaidPredicatePhase
import QuantumAlgorithmResearch.DenseHistory.TaylorPhysicalBankSwap
import QuantumAlgorithmResearch.DenseHistory.PauliFinitePulseSequence
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import Qatlib.Concepts.NativeNumerics.NumericalQFT
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Finite numerical local-QFT tables lowered to actual Taylor finite tags.
Every gate uses the same physical [guard, eigenwire, N old bits, AND] layout
and the same three-zero initialization frame from PaidPredicatePhase.
H and the three-CNOT SWAP act only on the original bits.  Each cp computes
the actual numericalDyadicPhase pair and pays the Y-minus kickback word.

The full-output bounds telescope through later actual unitaries; no phase
or guard leakage is reset between calls.  The literal inverse has the same
paid length and the same original initialization frame.  The numerical
phase error k and controller precision b are independent inputs.  There is
no use of numericalPhaseBudget or its conservative dimension-dependent
choice: the bounds below allow constant-success choices logarithmic in the
actual Fourier-table length.  No AE circuit, machine-cost theorem or fixed
alphabet synthesis of arbitrary rational rotations is asserted.

Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidNumericalQFT

open Matrix Qatlib TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord FinitePredicateControl
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev physicalWidth (N : ℕ) := 1+N+2

def dataWire {N : ℕ} (i : Fin N) : Fin (physicalWidth N) :=
  oldWire (Fin.natAdd 1 i)

theorem dataWire_val {N : ℕ} (i : Fin N) : (dataWire i).val=2+i.val := by
  change (1+i.val)+1=2+i.val
  omega

def dataEmbedding (N : ℕ) : Fin N ↪ Fin (physicalWidth N) where
  toFun := dataWire
  inj' := by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    rw [dataWire_val,dataWire_val] at hv
    omega

def liftWord {N : ℕ} (word : List (Instruction N)) :
    List (Instruction (physicalWidth N)) := renameWord (dataEmbedding N) word

noncomputable def frame (N : ℕ) : Matrix (Reg (physicalWidth N)) (Reg N) ℂ :=
  PaidPredicatePhase.initialFrame N

theorem frame_isometry (N : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame N) :=
  PaidPredicatePhase.initialFrame_isometry N

private theorem frame_column (N : ℕ) (x : Reg (physicalWidth N)) (d : Reg N) :
    frame N x d=Qatlib.Foundations.PureStateMath.Ket (PaidPredicatePhase.initialPoint N d) x := by
  have hh := congrFun (PaidPredicatePhase.initialFrame_ket N d) x
  simpa [frame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

/-- Every omitted physical coordinate is one of the three initialized zeros. -/
private theorem context_point (N : ℕ) (d : Reg N) :
    PaidPredicatePhase.initialPoint N d=
      wireContextExtend (dataEmbedding N) (ZeroStr (physicalWidth N)) d := by
  have outside (w : Fin (physicalWidth N)) (hw : w.val<2 ∨ w.val=N+2) :
      wireContextExtend (dataEmbedding N) (ZeroStr (physicalWidth N)) d w=false := by
    have hn : ¬∃ i, dataEmbedding N i=w := by
      rintro ⟨i,hi⟩
      have hv := congrArg Fin.val hi
      change (dataWire i).val=w.val at hv
      rw [dataWire_val] at hv
      have hb := i.isLt
      rcases hw with hw | hw <;> omega
    exact (wire_context_extend N (physicalWidth N) (dataEmbedding N)
      (ZeroStr (physicalWidth N))).2.1 d w hn
  funext w
  by_cases h0 : w.val=0
  · have he : w=outer (1+N) := Fin.ext h0
    subst w
    rw [PaidPredicatePhase.initialPoint_outer]
    exact (outside _ (Or.inl (by change 0<2; omega))).symm
  by_cases h1 : w.val=1
  · have he : w=PaidPredicatePhase.phaseWire N := Fin.ext h1
    subst w
    rw [PaidPredicatePhase.initialPoint_phase]
    exact (outside _ (Or.inl (by change 1<2; omega))).symm
  by_cases hl : w.val=N+2
  · have he : w=work (1+N) := by
      apply Fin.ext
      change w.val=(1+N)+1
      omega
    subst w
    rw [PaidPredicatePhase.initialPoint_and]
    exact (outside _ (Or.inr (by change (1+N)+1=N+2; omega))).symm
  · let i : Fin N := ⟨w.val-2,by have hb := w.isLt; omega⟩
    have he : w=dataWire i := by
      apply Fin.ext
      rw [dataWire_val]
      dsimp [i]
      omega
    rw [he]
    change PaidPredicatePhase.initialPoint N d (oldWire (Fin.natAdd 1 i))=_
    rw [PaidPredicatePhase.initialPoint_original]
    exact ((wire_context_extend N (physicalWidth N) (dataEmbedding N)
      (ZeroStr (physicalWidth N))).1 d i).symm

private theorem frame_context (N : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    frame N*ᵥψ=wireContextEmbed (dataEmbedding N) (ZeroStr (physicalWidth N)) ψ := by
  funext x
  simp only [Matrix.mulVec,dotProduct,wireContextEmbed,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [frame_column,context_point]
  exact mul_comm _ _

/-- An arbitrary actual old finite word preserves the three new zero bits. -/
theorem liftWord_intertwining {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    matrix (liftWord word)*frame N=frame N*matrix word := by
  have hv (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
      matrix (liftWord word)*ᵥ(frame N*ᵥψ)=frame N*ᵥ(matrix word*ᵥψ) := by
    have hh := context_program (dataEmbedding N) (ZeroStr (physicalWidth N)) word hw ψ
    simpa only [run_reflectionCompile,liftWord,matrix,frame_context,ApplyGate] using hh
  ext x d
  have hh := congrFun (hv (Qatlib.Foundations.PureStateMath.Ket d)) x
  simpa [Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

private theorem h_legal {N : ℕ} (a : Fin N) :
    reflectionLegal (([.h a] : List (Instruction N)).map interpret) := by
  intro g hg
  have he : g=Sum.inl (a,Hadamard) := by simpa [interpret] using hg
  subst g
  exact hadamard_unitary

private theorem h_matrix {N : ℕ} (k : ℕ) (a : Fin N) :
    matrix ([.h a] : List (Instruction N))=numericalGateMatrix k (.h a) := by
  simp only [matrix,List.map_cons,List.map_nil,reflectionProgramMatrix,
    interpret,reflectionGateMatrix,Matrix.one_mul]
  ext x y
  rw [wireGate_apply]
  rfl

private theorem swap_matrix {N : ℕ} (k : ℕ) (a c : Fin N) :
    matrix (TaylorPhysicalBankSwap.swapInstructions a c)=numericalGateMatrix k (.swap a c) := by
  ext x y
  have hh := congrFun (TaylorPhysicalBankSwap.swapInstructions_basis a c y) x
  simpa [run_reflectionCompile,matrix,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,
    numericalGateMatrix,localGateMatrix,permMatrix,Function.comp_def] using hh

/-- Legality of the actual finite numerical phase, derived rather than supplied. -/
theorem numericalPhase_unitCircle (e k : ℕ) (neg : Bool) :
    (numericalDyadicPhase e neg k).1^2+(numericalDyadicPhase e neg k).2^2=1 := by
  have hh := congrArg (fun x : ℝ => x^2)
    (numerical_dyadic_phase_exact_unitarity_and_error e k neg).1
  change ‖gaussianRatComplex (numericalDyadicPhase e neg k)‖^2=(1:ℝ)^2 at hh
  rw [← Complex.normSq_eq_norm_sq] at hh
  have hr : ((numericalDyadicPhase e neg k).1:ℝ)^2+
      ((numericalDyadicPhase e neg k).2:ℝ)^2=1 := by
    simpa [gaussianRatComplex,Complex.normSq_apply,pow_two] using hh
  exact_mod_cast hr

/-- Pure finite lowering.  k controls numerical phase data, b the paid control. -/
def stepWord {N : ℕ} (k b : ℕ) : LocalQFTGate N → List (Instruction (physicalWidth N))
  | .h a => liftWord [.h a]
  | .swap a c => liftWord (TaylorPhysicalBankSwap.swapInstructions a c)
  | .cp a c e neg =>
    PaidPredicatePhase.instructions (.both a c) (numericalDyadicPhase e neg k) b

def stepCost {N : ℕ} : LocalQFTGate N → ℕ
  | .h _ => 1
  | .swap _ _ => 3
  | .cp _ _ _ _ => 67

def cpFlag {N : ℕ} : LocalQFTGate N → ℕ
  | .cp _ _ _ _ => 1
  | _ => 0

def cpCount {N : ℕ} (gs : List (LocalQFTGate N)) : ℕ := (gs.map cpFlag).sum

noncomputable def stepError {N : ℕ} (b : ℕ) : LocalQFTGate N → ℝ
  | .cp _ _ _ _ => 4/(2:ℝ)^b
  | _ => 0

noncomputable def errorBudget {N : ℕ} (b : ℕ) : List (LocalQFTGate N) → ℝ
  | [] => 0
  | g::gs => stepError b g+errorBudget b gs

def gateBudget {N : ℕ} (gs : List (LocalQFTGate N)) : ℕ := (gs.map stepCost).sum

def instructions {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    List (Instruction (physicalWidth N)) := gs.flatMap (stepWord k b)

def inverseInstructions {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    List (Instruction (physicalWidth N)) := wordAdjoint (instructions k b gs)

theorem stepWord_h_literal {N : ℕ} (k b : ℕ) (a : Fin N) :
    stepWord k b (.h a)=[.h (dataWire a)] := rfl

theorem stepWord_h_length {N : ℕ} (k b : ℕ) (a : Fin N) :
    (stepWord k b (.h a)).length=1 := rfl

theorem stepWord_swap_length {N : ℕ} (k b : ℕ) (a c : Fin N) (hac : a≠c) :
    (stepWord k b (.swap a c)).length=3 := by
  simp [stepWord,liftWord,renameWord_length,TaylorPhysicalBankSwap.swapInstructions,hac]

theorem stepWord_legal {N : ℕ} (k b : ℕ) (g : LocalQFTGate N) :
    reflectionLegal ((stepWord k b g).map interpret) := by
  cases g with
  | h a => exact renameWord_legal _ _ (h_legal a)
  | swap a c => exact renameWord_legal _ _ (TaylorPhysicalBankSwap.swapInstructions_legal a c)
  | cp a c e neg => exact PaidPredicatePhase.instructions_legal _ _ _

theorem stepWord_length_le {N : ℕ} (k b : ℕ) (g : LocalQFTGate N) :
    (stepWord k b g).length ≤ stepCost g := by
  cases g with
  | h a => exact le_of_eq (stepWord_h_length k b a)
  | swap a c =>
    simpa only [stepWord,liftWord,renameWord_length,stepCost] using
      TaylorPhysicalBankSwap.swapInstructions_length a c
  | cp a c e neg =>
    have hh := PaidPredicatePhase.length_le (Guard.both a c) (numericalDyadicPhase e neg k) b
    by_cases hac : a=c
    · simp only [Guard.computeCost,if_pos hac] at hh
      exact hh.trans (by norm_num [stepCost])
    · simpa only [stepWord,stepCost,Guard.computeCost,if_neg hac] using hh

/-- The total aliased-cp case is a genuine one-bit conditional phase. -/
theorem stepWord_cp_same_length_le {N : ℕ} (k b e : ℕ) (a : Fin N) (neg : Bool) :
    (stepWord k b (.cp a a e neg)).length≤39 := by
  simpa [stepWord,Guard.computeCost] using
    PaidPredicatePhase.length_le (Guard.both a a) (numericalDyadicPhase e neg k) b

theorem stepWord_swap_same {N : ℕ} (k b : ℕ) (a : Fin N) :
    stepWord k b (.swap a a)=[] := by
  simp [stepWord,liftWord,TaylorPhysicalBankSwap.swapInstructions,renameWord]

/-- Complete coherent output of a single gate, on the same actual frame. -/
theorem step_output_error {N : ℕ} (k b : ℕ) (g : LocalQFTGate N) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (stepWord k b g)*ᵥ(frame N*ᵥψ)-frame N*ᵥ(numericalGateMatrix k g*ᵥψ))‖≤
      stepError b g*‖toEuclidean_fromVec ψ‖ := by
  cases g with
  | h a =>
    have hh := congrArg (fun U => U*ᵥψ) (liftWord_intertwining [.h a] (h_legal a))
    simp only [← Matrix.mulVec_mulVec] at hh
    rw [stepWord,hh,h_matrix k a]
    simp [stepError,toEuclidean_fromVec]
  | swap a c =>
    have hh := congrArg (fun U => U*ᵥψ)
      (liftWord_intertwining (TaylorPhysicalBankSwap.swapInstructions a c)
        (TaylorPhysicalBankSwap.swapInstructions_legal a c))
    simp only [← Matrix.mulVec_mulVec] at hh
    rw [stepWord,hh,swap_matrix k a c]
    simp [stepError,toEuclidean_fromVec]
  | cp a c e neg =>
    simpa only [stepWord,frame,stepError,PaidPredicatePhase.target,
      PaidPredicatePhase.phaseData,Guard.enabled,numericalGateMatrix] using
      PaidPredicatePhase.output_error (Guard.both a c) (numericalDyadicPhase e neg k) b
        (numericalPhase_unitCircle e k neg) ψ

theorem instructions_legal {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    reflectionLegal ((instructions k b gs).map interpret) := by
  induction gs with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    simp only [instructions,List.flatMap_cons,List.map_append,reflectionLegal_append] at *
    exact ⟨stepWord_legal k b g,ih⟩

theorem instructions_unitary {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    matrix (instructions k b gs) ∈ Matrix.unitaryGroup (Reg (physicalWidth N)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal k b gs)

theorem errorBudget_nonneg {N : ℕ} (b : ℕ) (gs : List (LocalQFTGate N)) :
    0≤errorBudget b gs := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [errorBudget]
    have hh : 0 ≤ stepError b g := by
      cases g with
      | h a => exact le_rfl
      | swap a c => exact le_rfl
      | cp a c e neg => change 0 ≤ 4/(2:ℝ)^b; positivity
    exact add_nonneg hh ih

theorem errorBudget_eq {N : ℕ} (b : ℕ) (gs : List (LocalQFTGate N)) :
    errorBudget b gs=4*(cpCount gs:ℝ)/(2:ℝ)^b := by
  induction gs with
  | nil => simp [errorBudget,cpCount]
  | cons g gs ih =>
    (cases g <;> simp [errorBudget,stepError,cpCount,cpFlag,ih]); ring

/-- Later actual unitaries propagate earlier residuals, without any reset law. -/
theorem output_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (instructions k b gs)*ᵥ(frame N*ᵥψ)-
        frame N*ᵥ(numericalProgramMatrix k gs*ᵥψ))‖≤
      errorBudget b gs*‖toEuclidean_fromVec ψ‖ := by
  induction gs generalizing ψ with
  | nil => simp [instructions,matrix,reflectionProgramMatrix,numericalProgramMatrix,
      errorBudget,toEuclidean_fromVec]
  | cons g gs ih =>
    rw [instructions,List.flatMap_cons,matrix_append,numericalProgramMatrix,errorBudget]
    exact PauliFinitePulseSequence.compose_output_error _ _ _ _ _
      (instructions_unitary k b gs) (numericalGateMatrix_unitary k g)
      (stepError b g) (errorBudget b gs) (step_output_error k b g) ih ψ

theorem operator_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    ‖matrix (instructions k b gs)*frame N-frame N*numericalProgramMatrix k gs‖≤
      4*(cpCount gs:ℝ)/(2:ℝ)^b := by
  rw [← errorBudget_eq]
  exact PauliFiniteEnvironmentEvolution.operator_error_of_full_output _ _ _ _
    (errorBudget_nonneg b gs) (output_error k b gs)

noncomputable def totalError {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) : ℝ :=
  4*(cpCount gs:ℝ)/(2:ℝ)^b+(gs.length:ℝ)*((2:ℝ)⁻¹)^k

/-- Native complete-output operator error against the original local table. -/
theorem ideal_operator_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    ‖matrix (instructions k b gs)*frame N-frame N*localProgramMatrix gs‖≤totalError k b gs := by
  have he : matrix (instructions k b gs)*frame N-frame N*localProgramMatrix gs=
      (matrix (instructions k b gs)*frame N-frame N*numericalProgramMatrix k gs)+
        frame N*(numericalProgramMatrix k gs-localProgramMatrix gs) := by
    rw [Matrix.mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖matrix (instructions k b gs)*frame N-frame N*numericalProgramMatrix k gs‖+
        ‖frame N*(numericalProgramMatrix k gs-localProgramMatrix gs)‖ := norm_add_le _ _
    _ ≤ 4*(cpCount gs:ℝ)/(2:ℝ)^b+
        ‖numericalProgramMatrix k gs-localProgramMatrix gs‖ := by
      apply add_le_add (operator_error k b gs)
      have hf : ‖frame N‖≤(1:ℝ) := isometry_norm_le (frame_isometry N)
      calc
        _ ≤ ‖frame N‖*‖numericalProgramMatrix k gs-localProgramMatrix gs‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ 1*‖numericalProgramMatrix k gs-localProgramMatrix gs‖ :=
          mul_le_mul_of_nonneg_right hf (norm_nonneg _)
        _ = _ := one_mul _
    _ ≤ totalError k b gs := by
      unfold totalError
      exact add_le_add le_rfl (numericalProgramMatrix_error k gs)

theorem ideal_output_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (instructions k b gs)*ᵥ(frame N*ᵥψ)-frame N*ᵥ(localProgramMatrix gs*ᵥψ))‖≤
      totalError k b gs*‖toEuclidean_fromVec ψ‖ := by
  have hh := l2_norm_mulVec_fromVec_le
    (matrix (instructions k b gs)*frame N-frame N*localProgramMatrix gs) ψ
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (ideal_operator_error k b gs) (norm_nonneg _))

theorem instructions_length_le {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    (instructions k b gs).length≤gateBudget gs := by
  induction gs with
  | nil => simp [instructions,gateBudget]
  | cons g gs ih =>
    simpa only [instructions,List.flatMap_cons,List.length_append,gateBudget,
      List.map_cons,List.sum_cons] using Nat.add_le_add
        (QuantumAlgorithmResearch.DenseHistory.PaidNumericalQFT.stepWord_length_le k b g) ih

theorem resources {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    reflectionLegal ((instructions k b gs).map interpret) ∧
      QueryCount (reflectionCompile ((instructions k b gs).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions k b gs).map interpret))≤gateBudget gs := by
  refine ⟨instructions_legal k b gs,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact instructions_length_le k b gs

theorem inverse_matrix {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    matrix (inverseInstructions k b gs)=(matrix (instructions k b gs))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal k b gs)

theorem inverse_resources {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    reflectionLegal ((inverseInstructions k b gs).map interpret) ∧
      (inverseInstructions k b gs).length=(instructions k b gs).length ∧
      QueryCount (reflectionCompile ((inverseInstructions k b gs).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions k b gs).map interpret))≤gateBudget gs := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal k b gs)
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length]
    exact instructions_length_le k b gs

theorem inverse_output_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (inverseInstructions k b gs)*ᵥ(frame N*ᵥψ)-
        frame N*ᵥ((numericalProgramMatrix k gs)ᴴ*ᵥψ))‖≤
      errorBudget b gs*‖toEuclidean_fromVec ψ‖ := by
  rw [inverse_matrix]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (instructions_unitary k b gs)
    (numericalDyadicProgram_run N k gs (Qatlib.Foundations.PureStateMath.Ket (ZeroStr N))).2.2.1
    _ (output_error k b gs) ψ

theorem inverse_ideal_output_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (inverseInstructions k b gs)*ᵥ(frame N*ᵥψ)-
        frame N*ᵥ((localProgramMatrix gs)ᴴ*ᵥψ))‖≤
      totalError k b gs*‖toEuclidean_fromVec ψ‖ := by
  rw [inverse_matrix]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (instructions_unitary k b gs)
    (localDyadicProgram_run_adjoint_cost N gs (Qatlib.Foundations.PureStateMath.Ket (ZeroStr N))).2.2.2.2.1
    _ (ideal_output_error k b gs) ψ

theorem inverse_operator_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    ‖matrix (inverseInstructions k b gs)*frame N-frame N*(numericalProgramMatrix k gs)ᴴ‖≤
      4*(cpCount gs:ℝ)/(2:ℝ)^b := by
  rw [← errorBudget_eq]
  exact PauliFiniteEnvironmentEvolution.operator_error_of_full_output _ _ _ _
    (errorBudget_nonneg b gs) (inverse_output_error k b gs)

theorem inverse_ideal_operator_error {N : ℕ} (k b : ℕ) (gs : List (LocalQFTGate N)) :
    ‖matrix (inverseInstructions k b gs)*frame N-frame N*(localProgramMatrix gs)ᴴ‖≤
      totalError k b gs := by
  have he : 0≤totalError k b gs := by unfold totalError; positivity
  exact PauliFiniteEnvironmentEvolution.operator_error_of_full_output _ _ _ _
    he (inverse_ideal_output_error k b gs)

/-- The actual computable Frozen QFT table, without reading an ideal matrix. -/
def qftInstructions (N k b : ℕ) : List (Instruction (physicalWidth N)) :=
  instructions k b (localQFT N)

def qftInverseInstructions (N k b : ℕ) : List (Instruction (physicalWidth N)) :=
  inverseInstructions k b (localQFT N)

theorem qft_output_error (N k b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (qftInstructions N k b)*ᵥ(frame N*ᵥψ)-
        frame N*ᵥ(relabelGate (bitVecEquiv N).symm (QFTMatrix (2^N))*ᵥψ))‖≤
      totalError k b (localQFT N)*‖toEuclidean_fromVec ψ‖ := by
  simpa only [qftInstructions,localProgramMatrix_localQFT] using
    ideal_output_error k b (localQFT N) ψ

theorem qft_inverse_output_error (N k b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (qftInverseInstructions N k b)*ᵥ(frame N*ᵥψ)-
        frame N*ᵥ((relabelGate (bitVecEquiv N).symm (QFTMatrix (2^N)))ᴴ*ᵥψ))‖≤
      totalError k b (localQFT N)*‖toEuclidean_fromVec ψ‖ := by
  simpa only [qftInverseInstructions,localProgramMatrix_localQFT] using
    inverse_ideal_output_error k b (localQFT N) ψ

end QuantumAlgorithmResearch.DenseHistory.PaidNumericalQFT
