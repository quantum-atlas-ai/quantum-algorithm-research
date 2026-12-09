import QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
import QuantumAlgorithmResearch.DenseHistory.PaidNumericalQFT
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
The actual h-counter QFT in the common AE layout, without touching the AE
flag or any of the D actual-A wires.  Local guard/eigen/counter addresses
remain at their original positions.  The local final AND is sent to the
global shared AND, not to the AE flag at h+2.

K below is a genuine context isometry for arbitrary local physical states
and arbitrary AE/data spectators.  The common frame is factored exactly as
K times the local QFT three-zero frame tensored with spectator identity.
Only this exact coordinate identity is proved by basis calculations.  The
approximation is transported as a complete rectangular operator estimate,
including any phase/guard leakage, with no dimension factor or reset law.

The common frame and numerical QFT are consumed through their public APIs.
This candidate has not been compiled by its author and does not assemble
an AE circuit.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEFourierContext

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord FiniteKnownControlReference
open PaidAECommonFrame
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

abbrev LocalWidth (h : ℕ) := PaidNumericalQFT.physicalWidth h
abbrev Passive (D : ℕ) := Bool × Reg D

def fourierAddress (h D i : ℕ) : ℕ :=
  if i<h+2 then i else originalWidth h D+2

private theorem fourierAddress_bound (h D : ℕ) (i : Fin (LocalWidth h)) :
    fourierAddress h D i.val<physicalWidth h D := by
  have hi := i.isLt
  unfold fourierAddress
  split_ifs <;> dsimp [physicalWidth,originalWidth,comparisonWidth] <;> omega

/-- In particular the last local AND jumps over AE flag/data/ladder/nodes. -/
def fourierEmbedding (h D : ℕ) : Fin (LocalWidth h) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨fourierAddress h D i.val,fourierAddress_bound h D i⟩
  inj' := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    change i.val<1+h+2 at hi
    change j.val<1+h+2 at hj
    have hv := congrArg Fin.val he
    change fourierAddress h D i.val=fourierAddress h D j.val at hv
    by_cases hai : i.val<h+2 <;> by_cases haj : j.val<h+2 <;>
      simp only [fourierAddress,hai,haj,if_true,if_false] at hv <;>
      apply Fin.ext <;> dsimp [originalWidth,comparisonWidth] at * <;> omega

theorem embedding_guard (h D : ℕ) :
    fourierEmbedding h D (outer (1+h))=guardWire h D := by
  apply Fin.ext
  change fourierAddress h D 0=0
  simp [fourierAddress]

theorem embedding_eigen (h D : ℕ) :
    fourierEmbedding h D (PaidPredicatePhase.phaseWire h)=eigenWire h D := by
  apply Fin.ext
  change fourierAddress h D 1=1
  simp [fourierAddress]

theorem embedding_counter (h D : ℕ) (i : Fin h) :
    fourierEmbedding h D (PaidNumericalQFT.dataWire i)=counterEmbedding h D i := by
  apply Fin.ext
  change fourierAddress h D (PaidNumericalQFT.dataWire i).val=2+i.val
  rw [PaidNumericalQFT.dataWire_val]
  have hi := i.isLt
  rw [fourierAddress,if_pos (by omega)]

theorem embedding_and (h D : ℕ) :
    fourierEmbedding h D (work (1+h))=andWire h D := by
  apply Fin.ext
  change fourierAddress h D ((1+h)+1)=originalWidth h D+2
  rw [fourierAddress,if_neg (by omega)]

private theorem mark_outside_fourier (h D : ℕ) (i : Fin (D+1)) :
    ¬∃ j,fourierEmbedding h D j=markEmbedding h D i := by
  rintro ⟨j,hj⟩
  have hv := congrArg Fin.val hj
  change fourierAddress h D j.val=2+h+i.val at hv
  have hi := i.isLt
  unfold fourierAddress at hv
  simp only [originalWidth,comparisonWidth] at hv
  split_ifs at hv <;> omega

noncomputable def passiveBackground (h D : ℕ) (p : Passive D) : Reg (physicalWidth h D) :=
  point h D (ZeroStr h,p)

private theorem background_mark (h D : ℕ) (p : Passive D) (i : Fin (D+1)) :
    passiveBackground h D p (markEmbedding h D i)=join D p.1 p.2 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have he : markEmbedding h D (0 : Fin (D+1))=aeWire h D := by
      apply Fin.ext
      change 2+h=h+2
      omega
    rw [he]
    exact point_ae h D (ZeroStr h,p)
  · have he : markEmbedding h D j.succ=dataEmbedding h D j := by
      apply Fin.ext
      change 2+h+(j.val+1)=3+h+j.val
      omega
    rw [he]
    exact point_data h D (ZeroStr h,p) j

noncomputable def fourierPoint (h D : ℕ) (y : Reg (LocalWidth h)) (p : Passive D) :
    Reg (physicalWidth h D) :=
  wireContextExtend (fourierEmbedding h D) (passiveBackground h D p) y

theorem fourierPoint_local (h D : ℕ) (y : Reg (LocalWidth h)) (p : Passive D)
    (i : Fin (LocalWidth h)) : fourierPoint h D y p (fourierEmbedding h D i)=y i :=
  (wire_context_extend _ _ (fourierEmbedding h D) (passiveBackground h D p)).1 y i

/-- The same Common.markEmbedding carries all AE flag and old-A spectators. -/
theorem fourierPoint_mark (h D : ℕ) (y : Reg (LocalWidth h)) (p : Passive D)
    (i : Fin (D+1)) : fourierPoint h D y p (markEmbedding h D i)=join D p.1 p.2 i := by
  rw [fourierPoint,(wire_context_extend _ _ (fourierEmbedding h D) _).2.1 _ _
    (mark_outside_fourier h D i)]
  exact background_mark h D p i

private theorem point_counter_independent (h D : ℕ) (c c' : Reg h) (p : Passive D)
    (r : Fin (physicalWidth h D)) (hr : ¬∃ j,counterEmbedding h D j=r) :
    point h D (c,p) r=point h D (c',p) r := by
  by_cases ha : ∃ i,controllerEmbedding h D i=r
  · obtain ⟨i,rfl⟩ := ha
    simp only [point,contextPoint_controller]
  · simp only [point,contextPoint]
    rw [(wire_context_extend _ _ (controllerEmbedding h D) _).2.1 _ _ ha,
      (wire_context_extend _ _ (controllerEmbedding h D) _).2.1 _ _ ha]
    unfold counterBackground
    rw [(wire_context_extend _ _ (counterEmbedding h D) _).2.1 _ _ hr,
      (wire_context_extend _ _ (counterEmbedding h D) _).2.1 _ _ hr]

private theorem commonPoint_local (h D : ℕ) (u : Logical h D) (i : Fin (LocalWidth h)) :
    point h D u (fourierEmbedding h D i)=PaidPredicatePhase.initialPoint h u.1 i := by
  by_cases h0 : i.val=0
  · have he : i=outer (1+h) := Fin.ext h0
    subst i
    rw [embedding_guard,point_guard,PaidPredicatePhase.initialPoint_outer]
  by_cases h1 : i.val=1
  · have he : i=PaidPredicatePhase.phaseWire h := Fin.ext h1
    subst i
    rw [embedding_eigen,point_eigen,PaidPredicatePhase.initialPoint_phase]
  by_cases hl : i.val=h+2
  · have he : i=work (1+h) := by apply Fin.ext; change i.val=(1+h)+1; omega
    subst i
    rw [embedding_and,point_and,PaidPredicatePhase.initialPoint_and]
  · let j : Fin h := ⟨i.val-2,by
      have hi := i.isLt
      change i.val<1+h+2 at hi
      omega⟩
    have he : i=PaidNumericalQFT.dataWire j := by
      apply Fin.ext
      rw [PaidNumericalQFT.dataWire_val]
      dsimp [j]
      omega
    rw [he,embedding_counter,point_counter]
    exact (PaidPredicatePhase.initialPoint_original h u.1 j).symm

/-- Full exact point identity. Tail ladder/nodes are the actual Common zeros. -/
theorem fourierPoint_initial (h D : ℕ) (u : Logical h D) :
    fourierPoint h D (PaidPredicatePhase.initialPoint h u.1) u.2=point h D u := by
  funext r
  by_cases hs : ∃ i,fourierEmbedding h D i=r
  · obtain ⟨i,rfl⟩ := hs
    rw [fourierPoint_local]
    exact (commonPoint_local h D u i).symm
  · rw [fourierPoint,(wire_context_extend _ _ (fourierEmbedding h D) _).2.1 _ _ hs]
    apply point_counter_independent h D (ZeroStr h) u.1 u.2 r
    rintro ⟨i,hi⟩
    apply hs
    exact ⟨PaidNumericalQFT.dataWire i,(embedding_counter h D i).trans hi⟩

/-- Genuine complete context isometry, not an assumed scratch/action law. -/
noncomputable def K (h D : ℕ) :
    Matrix (Reg (physicalWidth h D)) (Reg (LocalWidth h) × Passive D) ℂ :=
  fun z yp => Qatlib.Foundations.PureStateMath.Ket (fourierPoint h D yp.1 yp.2) z

theorem K_ket (h D : ℕ) (yp : Reg (LocalWidth h) × Passive D) :
    K h D*ᵥQatlib.Foundations.PureStateMath.Ket yp=Qatlib.Foundations.PureStateMath.Ket (fourierPoint h D yp.1 yp.2) := by
  funext z
  simp [K,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem K_isometry (h D : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (K h D) := by
  have hinj : Function.Injective (fun yp : Reg (LocalWidth h) × Passive D =>
      fourierPoint h D yp.1 yp.2) := by
    intro u v he
    apply Prod.ext
    · funext i
      simpa only [fourierPoint_local] using congrFun he (fourierEmbedding h D i)
    · have hj : join D u.2.1 u.2.2=join D v.2.1 v.2.2 := by
        funext i
        simpa only [fourierPoint_mark] using congrFun he (markEmbedding h D i)
      exact (FinitePauliControlPrefix.readEquiv D).symm.injective hj
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext u v
  by_cases huv : u=v
  · subst v
    simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,Qatlib.Foundations.PureStateMath.Ket]
  · have hn : fourierPoint h D u.1 u.2≠fourierPoint h D v.1 v.2 := fun he => huv (hinj he)
    simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,Qatlib.Foundations.PureStateMath.Ket,Ne.symm hn,huv]

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (hk : ∀ i,A*ᵥQatlib.Foundations.PureStateMath.Ket i=B*ᵥQatlib.Foundations.PureStateMath.Ket i) : A=B := by
  ext o i
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun (hk i) o

private theorem tensor_left_ket {O I P : Type*} [Fintype O] [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P] (F : Matrix O I ℂ) (i : I) (p : P) :
    (F ⊗ₖ (1 : Matrix P P ℂ))*ᵥQatlib.Foundations.PureStateMath.Ket (i,p)=TensorState (F*ᵥQatlib.Foundations.PureStateMath.Ket i) (Qatlib.Foundations.PureStateMath.Ket p) := by
  funext ⟨o,q⟩
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,TensorState,Matrix.one_apply]

/-- This factors precisely Common.frame, not a replacement initialization. -/
theorem frame_factor (h D : ℕ) :
    frame h D=K h D*(PaidNumericalQFT.frame h ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ)) := by
  apply matrix_eq_of_kets
  intro ⟨c,p⟩
  have hf : PaidNumericalQFT.frame h*ᵥQatlib.Foundations.PureStateMath.Ket c=Qatlib.Foundations.PureStateMath.Ket (PaidPredicatePhase.initialPoint h c) :=
    PaidPredicatePhase.initialFrame_ket h c
  rw [frame_ket,← Matrix.mulVec_mulVec (Qatlib.Foundations.PureStateMath.Ket (c,p)) (K h D)
    (PaidNumericalQFT.frame h ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ)),
    tensor_left_ket,hf,tensorState_ket_ket,K_ket]
  exact congrArg (fun z : Reg (physicalWidth h D) => Qatlib.Foundations.PureStateMath.Ket z)
    (fourierPoint_initial h D (c,p)).symm

theorem K_tensor (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (LocalWidth h))) (p : Passive D) :
    K h D*ᵥTensorState ψ (Qatlib.Foundations.PureStateMath.Ket p)=wireContextEmbed (fourierEmbedding h D)
      (passiveBackground h D p) ψ := by
  funext z
  simp only [Matrix.mulVec,dotProduct,TensorState,wireContextEmbed,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single p]
  · simp [K,fourierPoint,Qatlib.Foundations.PureStateMath.Ket,mul_comm]
  · intro q _ hqp
    simp [Qatlib.Foundations.PureStateMath.Ket,hqp]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

private theorem placed_context (h D : ℕ) (w : List (Instruction (LocalWidth h)))
    (hw : reflectionLegal (w.map interpret)) :
    matrix (renameWord (fourierEmbedding h D) w)*K h D=
      K h D*(matrix w ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ)) := by
  apply matrix_eq_of_kets
  intro ⟨y,p⟩
  simp only [← Matrix.mulVec_mulVec,K_ket,tensor_left_ket,K_tensor]
  have hh := context_program (fourierEmbedding h D) (passiveBackground h D p) w hw (Qatlib.Foundations.PureStateMath.Ket y)
  rw [wire_context_ket,run_reflectionCompile,run_reflectionCompile] at hh
  exact hh

private theorem placed_residual (h D : ℕ) (w : List (Instruction (LocalWidth h)))
    (hw : reflectionLegal (w.map interpret)) (U : Matrix (Reg h) (Reg h) ℂ) :
    matrix (renameWord (fourierEmbedding h D) w)*frame h D-
        frame h D*(U ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ))=
      K h D*((matrix w*PaidNumericalQFT.frame h-PaidNumericalQFT.frame h*U) ⊗ₖ
        (1 : Matrix (Passive D) (Passive D) ℂ)) := by
  rw [frame_factor]
  calc
    _ = K h D*(((matrix w ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ))*
          (PaidNumericalQFT.frame h ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ)))-
        (PaidNumericalQFT.frame h ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ))*
          (U ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ))) := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc _ (K h D),placed_context h D w hw]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [PauliFiniteEnvironmentEvolution.tensor_residual]

private theorem placed_operator_error (h D : ℕ) (w : List (Instruction (LocalWidth h)))
    (hw : reflectionLegal (w.map interpret)) (U : Matrix (Reg h) (Reg h) ℂ) (ε : ℝ)
    (he : ‖matrix w*PaidNumericalQFT.frame h-PaidNumericalQFT.frame h*U‖≤ε) :
    ‖matrix (renameWord (fourierEmbedding h D) w)*frame h D-
      frame h D*(U ⊗ₖ (1 : Matrix (Passive D) (Passive D) ℂ))‖≤ε := by
  rw [placed_residual h D w hw U]
  have ht : ‖(matrix w*PaidNumericalQFT.frame h-PaidNumericalQFT.frame h*U) ⊗ₖ
      (1 : Matrix (Passive D) (Passive D) ℂ)‖≤ε := by
    rw [l2_norm_kronecker]
    calc
      _ ≤ ‖matrix w*PaidNumericalQFT.frame h-PaidNumericalQFT.frame h*U‖*1 :=
        mul_le_mul_of_nonneg_left l2_norm_one_le (norm_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using he
  calc
    _ ≤ ‖K h D‖*‖(matrix w*PaidNumericalQFT.frame h-PaidNumericalQFT.frame h*U) ⊗ₖ
        (1 : Matrix (Passive D) (Passive D) ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*ε := mul_le_mul (isometry_norm_le (K_isometry h D)) ht (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The finite local QFT word is renamed, including its genuine last AND. -/
def instructions (h D k b : ℕ) : List (Instruction (physicalWidth h D)) :=
  renameWord (fourierEmbedding h D) (PaidNumericalQFT.qftInstructions h k b)

def inverseInstructions (h D k b : ℕ) : List (Instruction (physicalWidth h D)) :=
  wordAdjoint (instructions h D k b)

noncomputable def counterTarget (h : ℕ) : Matrix (Reg h) (Reg h) ℂ :=
  relabelGate (bitVecEquiv h).symm (QFTMatrix (2^h))

noncomputable def target (h D : ℕ) : Matrix (Logical h D) (Logical h D) ℂ :=
  TensorGate (counterTarget h) (1 : Matrix (Passive D) (Passive D) ℂ)

theorem operator_error (h D k b : ℕ) :
    ‖matrix (instructions h D k b)*frame h D-frame h D*target h D‖≤
      PaidNumericalQFT.totalError k b (localQFT h) := by
  have he : ‖matrix (PaidNumericalQFT.qftInstructions h k b)*PaidNumericalQFT.frame h-
      PaidNumericalQFT.frame h*counterTarget h‖≤PaidNumericalQFT.totalError k b (localQFT h) := by
    simpa only [PaidNumericalQFT.qftInstructions,counterTarget,localProgramMatrix_localQFT] using
      PaidNumericalQFT.ideal_operator_error k b (localQFT h)
  exact placed_operator_error h D _ (PaidNumericalQFT.resources k b (localQFT h)).1 _ _ he

theorem output_error (h D k b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (instructions h D k b)*ᵥ(frame h D*ᵥψ)-frame h D*ᵥ(target h D*ᵥψ))‖≤
      PaidNumericalQFT.totalError k b (localQFT h)*‖toEuclidean_fromVec ψ‖ := by
  have hh := l2_norm_mulVec_fromVec_le
    (matrix (instructions h D k b)*frame h D-frame h D*target h D) ψ
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (operator_error h D k b) (norm_nonneg _))

theorem instructions_length (h D k b : ℕ) :
    (instructions h D k b).length=(PaidNumericalQFT.qftInstructions h k b).length :=
  renameWord_length _ _

theorem resources (h D k b : ℕ) :
    reflectionLegal ((instructions h D k b).map interpret) ∧
      QueryCount (reflectionCompile ((instructions h D k b).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h D k b).map interpret))=
        (PaidNumericalQFT.qftInstructions h k b).length ∧
      GateCount (reflectionCompile ((instructions h D k b).map interpret))≤
        PaidNumericalQFT.gateBudget (localQFT h) := by
  have hl := (PaidNumericalQFT.resources k b (localQFT h)).1
  have hr := renameWord_resources (fourierEmbedding h D) (PaidNumericalQFT.qftInstructions h k b) hl
  refine ⟨hr.1,hr.2.1,hr.2.2,?_⟩
  rw [instructions,hr.2.2]
  exact PaidNumericalQFT.instructions_length_le k b (localQFT h)

theorem inverse_eq_rename (h D k b : ℕ) :
    inverseInstructions h D k b=
      renameWord (fourierEmbedding h D) (PaidNumericalQFT.qftInverseInstructions h k b) :=
  (renameWord_wordAdjoint _ _).symm

theorem inverse_matrix (h D k b : ℕ) :
    matrix (inverseInstructions h D k b)=(matrix (instructions h D k b))ᴴ :=
  matrix_wordAdjoint _ (resources h D k b).1

theorem inverse_operator_error (h D k b : ℕ) :
    ‖matrix (inverseInstructions h D k b)*frame h D-frame h D*(target h D)ᴴ‖≤
      PaidNumericalQFT.totalError k b (localQFT h) := by
  have he : ‖matrix (PaidNumericalQFT.qftInverseInstructions h k b)*PaidNumericalQFT.frame h-
      PaidNumericalQFT.frame h*(counterTarget h)ᴴ‖≤PaidNumericalQFT.totalError k b (localQFT h) := by
    simpa only [PaidNumericalQFT.qftInverseInstructions,counterTarget,localProgramMatrix_localQFT] using
      PaidNumericalQFT.inverse_ideal_operator_error k b (localQFT h)
  have hh := placed_operator_error h D _ (PaidNumericalQFT.inverse_resources k b (localQFT h)).1
    ((counterTarget h)ᴴ) _ he
  rw [inverse_eq_rename]
  simpa only [PaidNumericalQFT.qftInverseInstructions,target,TensorGate,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] using hh

theorem inverse_output_error (h D k b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (inverseInstructions h D k b)*ᵥ(frame h D*ᵥψ)-
        frame h D*ᵥ((target h D)ᴴ*ᵥψ))‖≤
      PaidNumericalQFT.totalError k b (localQFT h)*‖toEuclidean_fromVec ψ‖ := by
  have hh := l2_norm_mulVec_fromVec_le
    (matrix (inverseInstructions h D k b)*frame h D-frame h D*(target h D)ᴴ) ψ
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (inverse_operator_error h D k b) (norm_nonneg _))

theorem inverse_resources (h D k b : ℕ) :
    reflectionLegal ((inverseInstructions h D k b).map interpret) ∧
      (inverseInstructions h D k b).length=(instructions h D k b).length ∧
      QueryCount (reflectionCompile ((inverseInstructions h D k b).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions h D k b).map interpret))≤
        PaidNumericalQFT.gateBudget (localQFT h) := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources h D k b).1
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length,
      instructions_length]
    exact PaidNumericalQFT.instructions_length_le k b (localQFT h)

end QuantumAlgorithmResearch.DenseHistory.PaidAEFourierContext
