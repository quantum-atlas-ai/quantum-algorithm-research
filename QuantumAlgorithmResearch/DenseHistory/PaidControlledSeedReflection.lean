import QuantumAlgorithmResearch.DenseHistory.TaylorZeroReflection
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Paid external control of the actual D-wire all-zero reflection. D denotes
the entire register to be reflected, including any prior readout and old
implementation AND wire. The source is the actual TaylorZeroReflection
word on D+(D-1) wires, with its real clean ladder. No reflection oracle is
supplied or counted for free.

The whole-word controller adds one outer control and one appended AND.
The logical input is any vector on Bool x Reg D. Only the source ladder
and the new AND start zero. The exact rectangular action follows from the
actual source clean action and the controller's zero rotation count; no
ideal action on a dirty ladder is asserted. The source's global sign is
retained as a relative phase under external control. At D=0 the source and
controlled words are empty and the comparison reflection is identity.

All constructors are finite known words and use control precision zero.
No general AE, QFT, phase-data producer or arbitrary seed reflection is
constructed. Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidControlledSeedReflection

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord FiniteKnownControlReference
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

abbrev sourceWidth (D : ℕ) := TaylorZeroReflection.totalWidth D

def instructions (D : ℕ) : List (Instruction (sourceWidth D+2)) :=
  controlWord (TaylorZeroReflection.instructions D) 0

def inverseInstructions (D : ℕ) : List (Instruction (sourceWidth D+2)) :=
  wordAdjoint (instructions D)

noncomputable def reflection (D : ℕ) : Matrix (Reg D) (Reg D) ℂ :=
  ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr D)))

noncomputable def target (D : ℕ) : Matrix (Bool × Reg D) (Bool × Reg D) ℂ :=
  controlOracle (reflection D)

/-- Every ladder bit is a fresh physical zero, with all D original bits free. -/
noncomputable def sourceFrame (D : ℕ) : Matrix (Reg (sourceWidth D)) (Reg D) ℂ :=
  TaylorQueryPrefixLift.cleanFrame D (D-1)

/-- Exact outer/source read coordinates, before appending the controller AND. -/
noncomputable def controlFrame (D : ℕ) :
    Matrix (Reg (sourceWidth D+1)) (Bool × Reg D) ℂ :=
  PauliFiniteEnvironmentEvolution.rowRelabel
    (FinitePauliControlPrefix.readEquiv (sourceWidth D)).symm
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ sourceFrame D)

noncomputable def initialFrame (D : ℕ) :
    Matrix (Reg (sourceWidth D+2)) (Bool × Reg D) ℂ :=
  cleanFrame (sourceWidth D)*controlFrame D

private def NoRotations {N : ℕ} (word : List (Instruction N)) : Prop :=
  ∀ g∈word,FiniteKnownControlWhole.rotationFlag g=0

private theorem noRotations_append {N : ℕ} {u v : List (Instruction N)}
    (hu : NoRotations u) (hv : NoRotations v) : NoRotations (u++v) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hu g h
  · exact hv g h

private theorem noRotations_adjoint {N : ℕ} {word : List (Instruction N)}
    (hw : NoRotations word) : NoRotations (wordAdjoint word) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have hh := hw a (List.mem_reverse.mp ha)
  have he : FiniteKnownControlWhole.rotationFlag (instructionAdjoint a)=
      FiniteKnownControlWhole.rotationFlag a := by cases a <;> rfl
  rw [he]
  exact hh

private theorem toffoli_noRotations {N : ℕ} (a b t : Fin N) :
    NoRotations (toffoliInstructions a b t) := by
  simp [NoRotations,toffoliInstructions,FiniteKnownControlWhole.rotationFlag]

private theorem padding_noRotations {N : ℕ} (t : Fin N) :
    NoRotations (TaylorFlagPhases.paddingInstructions t) := by
  simp [NoRotations,TaylorFlagPhases.paddingInstructions,FiniteKnownControlWhole.rotationFlag]

private theorem correction_noRotations {N : ℕ} (t : Fin N) :
    NoRotations (TaylorZeroReflection.correctionWord t) := by
  simp [NoRotations,TaylorZeroReflection.correctionWord,TaylorFlagPhases.paddingInstructions,
    FiniteKnownControlWhole.rotationFlag]

private theorem andStage_noRotations (D : ℕ) (i : Fin (D-1)) :
    NoRotations (TaylorZeroReflection.andStage D i) := by
  unfold TaylorZeroReflection.andStage
  split <;> exact toffoli_noRotations _ _ _

private theorem andPrefix_noRotations (D r : ℕ) :
    NoRotations (TaylorZeroReflection.andPrefix D r) := by
  induction r with
  | zero => simp [TaylorZeroReflection.andPrefix,NoRotations]
  | succ r ih =>
    unfold TaylorZeroReflection.andPrefix
    apply noRotations_append ih
    split
    · exact andStage_noRotations D _
    · simp [NoRotations]

private theorem flipPrefix_noRotations (D r : ℕ) :
    NoRotations (TaylorZeroReflection.flipPrefix D r) := by
  induction r with
  | zero => simp [TaylorZeroReflection.flipPrefix,NoRotations]
  | succ r ih =>
    unfold TaylorZeroReflection.flipPrefix
    apply noRotations_append ih
    split <;> simp [NoRotations,FiniteKnownControlWhole.rotationFlag]

private theorem source_noRotations (D : ℕ) : NoRotations (TaylorZeroReflection.instructions D) := by
  by_cases h0 : D=0
  · simp [TaylorZeroReflection.instructions,h0,NoRotations]
  · by_cases h1 : D=1
    · simp only [TaylorZeroReflection.instructions,dif_neg h0,dif_pos h1]
      exact padding_noRotations _
    · simp only [TaylorZeroReflection.instructions,dif_neg h0,dif_neg h1]
      exact noRotations_append
        (noRotations_append
          (noRotations_append
            (noRotations_append
              (noRotations_append (flipPrefix_noRotations D D) (andPrefix_noRotations D (D-1)))
              (padding_noRotations _))
            (noRotations_adjoint (andPrefix_noRotations D (D-1))))
          (flipPrefix_noRotations D D))
        (correction_noRotations _)

private theorem noRotations_count {N : ℕ} (word : List (Instruction N))
    (hw : NoRotations word) : FiniteKnownControlWhole.rotationCount word=0 := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    rw [FiniteKnownControlWhole.rotationCount_cons,hw g (by simp)]
    simpa only [zero_add] using ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))

theorem source_rotationCount (D : ℕ) :
    FiniteKnownControlWhole.rotationCount (TaylorZeroReflection.instructions D)=0 :=
  noRotations_count _ (source_noRotations D)

theorem sourceFrame_mulVec (D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg D)) :
    sourceFrame D*ᵥψ=reflectionEmbed D ψ := by
  rw [sourceFrame,TaylorQueryPrefixLift.cleanFrame_mulVec]
  exact (reflectionEmbed_tensor D ψ).symm

/-- The actual source word, rather than a semantic reflection-action premise. -/
theorem source_intertwining (D : ℕ) :
    matrix (TaylorZeroReflection.instructions D)*sourceFrame D=sourceFrame D*reflection D := by
  change matrix (TaylorZeroReflection.instructions D)*sourceFrame D =
    sourceFrame D*ReflectionAbout (outerProduct
      (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin D => false)))
  ext z d
  have hh := TaylorZeroReflection.clean_action D (Qatlib.Foundations.PureStateMath.Ket d)
  rw [run_reflectionCompile,← sourceFrame_mulVec,← sourceFrame_mulVec] at hh
  simpa [matrix,ApplyGate,Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,
    Qatlib.Foundations.PureStateMath.Ket,reflection,ZeroStr] using congrFun hh z

theorem reflection_unitary (D : ℕ) : reflection D ∈ Matrix.unitaryGroup (Reg D) ℂ :=
  outerProduct_reflection_unitary (normalized_ket (ZeroStr D))

theorem reflection_adjoint (D : ℕ) : (reflection D)ᴴ=reflection D :=
  reflectionAbout_conjTranspose (isOrthogonalProjector_outerProduct (normalized_ket (ZeroStr D)))

theorem target_unitary (D : ℕ) : target D ∈ Matrix.unitaryGroup (Bool × Reg D) ℂ :=
  controlOracle_unitary (reflection_unitary D)

theorem target_adjoint (D : ℕ) : (target D)ᴴ=target D := by
  rw [target,controlOracle_adjoint,reflection_adjoint]

private theorem controlled_rectangular {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (M : Matrix O O ℂ) (F : Matrix O I ℂ) (R : Matrix I I ℂ)
    (hm : M*F=F*R) :
    controlOracle M*((1 : Matrix Bool Bool ℂ) ⊗ₖ F)=
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ F)*controlOracle R := by
  ext ⟨b,o⟩ ⟨c,i⟩
  cases b <;> cases c
  · simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,mul_ite,ite_mul]
  · simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,mul_ite,ite_mul]
  · simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,mul_ite,ite_mul]
  · simpa [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.kronecker_apply,Matrix.one_apply,mul_ite,ite_mul] using congrFun (congrFun hm o) i

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (hk : ∀ i,A*ᵥQatlib.Foundations.PureStateMath.Ket i=B*ᵥQatlib.Foundations.PureStateMath.Ket i) : A=B := by
  ext o i
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun (hk i) o

theorem source_control_intertwining (D : ℕ) :
    controlLift (sourceWidth D) (matrix (TaylorZeroReflection.instructions D))*controlFrame D=
      controlFrame D*target D := by
  have hc := controlled_rectangular _ _ _ (source_intertwining D)
  apply matrix_eq_of_kets
  intro p
  simp only [← Matrix.mulVec_mulVec,controlFrame,PauliFiniteEnvironmentEvolution.rowRelabel_mulVec]
  change ApplyGate (controlLift (sourceWidth D) (matrix (TaylorZeroReflection.instructions D)))
      (relabelState (FinitePauliControlPrefix.readEquiv (sourceWidth D)).symm
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ sourceFrame D)*ᵥQatlib.Foundations.PureStateMath.Ket p))=
    relabelState (FinitePauliControlPrefix.readEquiv (sourceWidth D)).symm
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ sourceFrame D)*ᵥ(target D*ᵥQatlib.Foundations.PureStateMath.Ket p))
  rw [controlLift_run_joint]
  apply congrArg (relabelState (FinitePauliControlPrefix.readEquiv (sourceWidth D)).symm)
  simpa only [ApplyGate,target,← Matrix.mulVec_mulVec] using
    congrArg (fun A => A*ᵥQatlib.Foundations.PureStateMath.Ket p) hc

/-- Zero syntactic rotations make the actual Whole controller exact on J. -/
theorem controller_intertwining (D : ℕ) :
    matrix (instructions D)*cleanFrame (sourceWidth D)=
      cleanFrame (sourceWidth D)*controlLift (sourceWidth D) (matrix (TaylorZeroReflection.instructions D)) := by
  have hh := FiniteKnownControlWhole.controlWord_operator_error
    (TaylorZeroReflection.instructions D) 0 (TaylorZeroReflection.instructions_legal D)
  have hzero : ‖matrix (instructions D)*cleanFrame (sourceWidth D)-
      cleanFrame (sourceWidth D)*controlLift (sourceWidth D) (matrix (TaylorZeroReflection.instructions D))‖≤0 := by
    simpa only [instructions,source_rotationCount,Nat.cast_zero,mul_zero,zero_div] using hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

theorem initialFrame_isometry (D : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame D) := by
  have hs : (sourceFrame D)ᴴ*sourceFrame D=1 := TaylorQueryPrefixLift.cleanFrame_isometry D (D-1)
  have ht : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry ((1 : Matrix Bool Bool ℂ) ⊗ₖ sourceFrame D) := by
    change ((1 : Matrix Bool Bool ℂ) ⊗ₖ sourceFrame D)ᴴ*
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ sourceFrame D)=1
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hs,
      Matrix.one_mul,Matrix.one_kronecker_one]
  exact Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (cleanFrame_isometry (sourceWidth D))
    (PauliFiniteEnvironmentEvolution.rowRelabel_isometry _ _ ht)

/-- Full logical Bool/data action, with the real ladder and new AND retained. -/
theorem intertwining (D : ℕ) :
    matrix (instructions D)*initialFrame D=initialFrame D*target D := by
  unfold initialFrame
  rw [← Matrix.mul_assoc,controller_intertwining,Matrix.mul_assoc,source_control_intertwining,
    ← Matrix.mul_assoc]

theorem coherent (D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg D)) :
    matrix (instructions D)*ᵥ(initialFrame D*ᵥψ)=initialFrame D*ᵥ(target D*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun A => A*ᵥψ) (intertwining D)

theorem instructions_unitary (D : ℕ) :
    matrix (instructions D) ∈ Matrix.unitaryGroup (Reg (sourceWidth D+2)) ℂ :=
  controlWord_unitary _ 0

theorem instructions_length_le (D : ℕ) :
    (instructions D).length≤31*TaylorZeroReflection.cost D := by
  simpa only [instructions,TaylorZeroReflection.instructions_length] using
    controlWord_length_le (TaylorZeroReflection.instructions D) 0

theorem resources (D : ℕ) :
    reflectionLegal ((instructions D).map interpret) ∧
      QueryCount (reflectionCompile ((instructions D).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions D).map interpret))≤31*TaylorZeroReflection.cost D := by
  simpa only [instructions,TaylorZeroReflection.instructions_length] using
    FiniteKnownControlWhole.physical_resources (TaylorZeroReflection.instructions D) 0

theorem inverse_matrix (D : ℕ) : matrix (inverseInstructions D)=(matrix (instructions D))ᴴ :=
  matrix_wordAdjoint _ (resources D).1

theorem inverse_intertwining (D : ℕ) :
    matrix (inverseInstructions D)*initialFrame D=initialFrame D*target D := by
  rw [inverse_matrix]
  have hh := adjoint_intertwining _ _ _ (instructions_unitary D) (target_unitary D) (intertwining D)
  simpa only [target_adjoint] using hh

theorem inverse_coherent (D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg D)) :
    matrix (inverseInstructions D)*ᵥ(initialFrame D*ᵥψ)=initialFrame D*ᵥ(target D*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun A => A*ᵥψ) (inverse_intertwining D)

theorem inverse_resources (D : ℕ) :
    reflectionLegal ((inverseInstructions D).map interpret) ∧
      (inverseInstructions D).length=(instructions D).length ∧
      QueryCount (reflectionCompile ((inverseInstructions D).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions D).map interpret))≤31*TaylorZeroReflection.cost D := by
  simpa only [inverseInstructions,instructions,TaylorZeroReflection.instructions_length] using
    FiniteKnownControlWhole.physical_inverse_resources (TaylorZeroReflection.instructions D) 0

theorem instructions_zero : instructions 0=[] := rfl

theorem reflection_zero : reflection 0=1 := by
  ext x y
  have hx : x=ZeroStr 0 := Subsingleton.elim _ _
  have hy : y=ZeroStr 0 := Subsingleton.elim _ _
  subst x
  subst y
  norm_num [reflection,ReflectionAbout,outerProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem target_zero : target 0=1 := by simp only [target,reflection_zero,controlOracle_one]

end QuantumAlgorithmResearch.DenseHistory.PaidControlledSeedReflection
