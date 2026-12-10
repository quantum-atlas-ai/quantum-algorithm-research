import QuantumAlgorithmResearch.DenseHistory.TaylorFrameReflection
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryPrefixLift
import QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeApproximation
import Qatlib.Concepts.CoherentSim.CoherentOAA.RobustCoherentImplementation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.Phase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual coherent amplification of the actual Taylor LCU word. The finite
constructor uses only the old finite body, four actual frame reflections,
its literal finite adjoint, and the actual six-tag global-minus word.
The paid source still acts on the old prefix with appended spectator wires;
the tensor/relabel expression below specifies that same access interpretation.

The complete operator intertwining is proved on the newly appended clean
scratch subspace. It makes no assertion about dirty new scratch. Old work,
comparison, bank, and data registers remain arbitrary coherent inputs.
The final Hamiltonian consumer takes any admissible actual p,Q and includes
the magnitude mismatch in its error; it is not an enclosure producer.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorCoherentOAA

open Matrix Qatlib
open TaylorFrameReflection TaylorReferenceLCU TaylorPrefixMasses
open TaylorStageAction TaylorRoutedStage
open scoped Classical Matrix.Norms.L2Operator

abbrev Old (q K a n : ℕ) := Reg (oldWidth q K a n)
abbrev Extended (q K a n : ℕ) := Reg (extendedWidth q K a n)

/-- Actual known finite reflection, with its real bank mask and new ladder work. -/
def reflectionWord (q K a n : ℕ) (seed : Reg a) :
    List (TaylorQueryInstructions.Instruction (extendedWidth q K a n)) :=
  (TaylorFrameReflection.instructions q K a n seed).map TaylorQueryInstructions.Instruction.known

def minusWord (q K a n : ℕ) :
    List (TaylorQueryInstructions.Instruction (extendedWidth q K a n)) :=
  (globalMinusWord q K a n).map TaylorQueryInstructions.Instruction.known

/-- No matrix-valued oracle or Hamiltonian occurs in the finite producer. -/
def amplify (q K a n : ℕ) (seed : Reg a)
    (body : List (TaylorQueryInstructions.Instruction (oldWidth q K a n))) :
    List (TaylorQueryInstructions.Instruction (extendedWidth q K a n)) :=
  let r := reflectionWord q K a n seed
  let b := TaylorQueryPrefixLift.prefixWord (scratchWidth q K a) body
  r ++ b ++ r ++ TaylorQueryInstructions.wordAdjoint b ++ r ++ b ++ r ++ minusWord q K a n

def instructions (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    List (TaylorQueryInstructions.Instruction (extendedWidth (width weights) K a n)) :=
  amplify (width weights) K a n seed (TaylorActualLCU.instructions weights k K a n τ)

/-- Interpretation of the same old paid source, with appended spectators.
This semantic definition is not used by either finite constructor. -/
noncomputable def source (q K a n : ℕ) (Q : Matrix (Old q K a n) (Old q K a n) ℂ) :
    Matrix (Extended q K a n) (Extended q K a n) ℂ :=
  TaylorQueryPrefixLift.matrixLift (oldWidth q K a n) (scratchWidth q K a) Q

/-- Concrete clean-scratch embedding, including every old physical wire. -/
noncomputable def scratchFrame (q K a n : ℕ) :
    Matrix (Extended q K a n) (Old q K a n) ℂ :=
  TaylorQueryPrefixLift.cleanFrame (oldWidth q K a n) (scratchWidth q K a)

theorem scratchFrame_isometry (q K a n : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (scratchFrame q K a n) :=
  TaylorQueryPrefixLift.cleanFrame_isometry _ _

theorem scratchFrame_mulVec (q K a n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Old q K a n)) :
    scratchFrame q K a n *ᵥ ψ = TaylorFrameReflection.cleanEmbed q K a n ψ := by
  rw [scratchFrame, TaylorQueryPrefixLift.cleanFrame_mulVec,
    TaylorFrameReflection.cleanEmbed_tensor]
  rfl

private theorem legal_append {N : ℕ} (p s : List (TaylorQueryInstructions.Instruction N))
    (hp : TaylorQueryInstructions.Legal p) (hs : TaylorQueryInstructions.Legal s) :
    TaylorQueryInstructions.Legal (p ++ s) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hp g) (hs g)

private theorem legal_adjoint {N : ℕ} (p : List (TaylorQueryInstructions.Instruction N))
    (hp : TaylorQueryInstructions.Legal p) :
    TaylorQueryInstructions.Legal (TaylorQueryInstructions.wordAdjoint p) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  have ht := hp tag (List.mem_reverse.mp htag)
  cases tag with
  | known tagData =>
    change reflectionGateLegal
      (TaylorFiniteInstructions.interpret (TaylorFiniteInstructions.instructionAdjoint tagData))
    rw [TaylorFiniteInstructions.interpret_adjoint]
    exact reflectionGateAdjoint_legal _ ht
  | forward => trivial
  | backward => trivial

theorem reflectionWord_legal (q K a n : ℕ) (seed : Reg a) :
    TaylorQueryInstructions.Legal (reflectionWord q K a n seed) :=
  TaylorQueryInstructions.legal_known _ (TaylorFrameReflection.instructions_legal q K a n seed)

theorem minusWord_legal (q K a n : ℕ) : TaylorQueryInstructions.Legal (minusWord q K a n) :=
  TaylorQueryInstructions.legal_known _ (globalMinusWord_legal q K a n)

theorem amplify_legal (q K a n : ℕ) (seed : Reg a)
    (body : List (TaylorQueryInstructions.Instruction (oldWidth q K a n)))
    (hb : TaylorQueryInstructions.Legal body) :
    TaylorQueryInstructions.Legal (amplify q K a n seed body) := by
  have hr := reflectionWord_legal q K a n seed
  have hbl := TaylorQueryPrefixLift.prefixWord_legal (scratchWidth q K a) body hb
  dsimp only [amplify]
  repeat' first
    | apply legal_append
    | assumption
    | exact legal_adjoint _ hbl
    | exact minusWord_legal q K a n

theorem instructions_legal (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    TaylorQueryInstructions.Legal (instructions weights k K a n τ seed) :=
  amplify_legal _ _ _ _ _ _ (TaylorActualLCU.instructions_legal weights k K a n τ)

private theorem known_counts {N : ℕ} (word : List (TaylorFiniteInstructions.Instruction N)) :
    TaylorQueryInstructions.forwardCount (word.map TaylorQueryInstructions.Instruction.known)=0 ∧
      TaylorQueryInstructions.backwardCount (word.map TaylorQueryInstructions.Instruction.known)=0 ∧
      TaylorQueryInstructions.gateCount (word.map TaylorQueryInstructions.Instruction.known)=word.length := by
  induction word with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons g word ih =>
    simp only [List.map_cons, List.length_cons, TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount, TaylorQueryInstructions.gateCount]
    exact ⟨ih.1,ih.2.1,congrArg (fun z : ℕ => z+1) ih.2.2⟩

/-- Raw syntax counts, before choosing any oracle interpretation. -/
theorem amplify_counts (q K a n : ℕ) (seed : Reg a)
    (body : List (TaylorQueryInstructions.Instruction (oldWidth q K a n))) :
    TaylorQueryInstructions.forwardCount (amplify q K a n seed body) =
        2*TaylorQueryInstructions.forwardCount body+TaylorQueryInstructions.backwardCount body ∧
      TaylorQueryInstructions.backwardCount (amplify q K a n seed body) =
        2*TaylorQueryInstructions.backwardCount body+TaylorQueryInstructions.forwardCount body ∧
      TaylorQueryInstructions.gateCount (amplify q K a n seed body) =
        3*TaylorQueryInstructions.gateCount body+
          4*(TaylorFrameReflection.instructions q K a n seed).length+6 := by
  have hr := known_counts (TaylorFrameReflection.instructions q K a n seed)
  have hm := known_counts (globalMinusWord q K a n)
  have hb := TaylorQueryPrefixLift.prefixWord_counts (scratchWidth q K a) body
  simp only [amplify, TaylorQueryInstructions.forwardCount_append,
    TaylorQueryInstructions.backwardCount_append,TaylorQueryInstructions.gateCount_append,
    TaylorQueryInstructions.forwardCount_wordAdjoint,TaylorQueryInstructions.backwardCount_wordAdjoint,
    TaylorQueryInstructions.gateCount_wordAdjoint, reflectionWord, minusWord,
    hr.1, hr.2.1, hr.2.2, hm.1, hm.2.1, hm.2.2, hb.1, hb.2.1, hb.2.2,
    globalMinusWord_length]
  omega

theorem direction_counts (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    TaylorQueryInstructions.forwardCount (instructions weights k K a n τ seed)=2*K ∧
      TaylorQueryInstructions.backwardCount (instructions weights k K a n τ seed)=K := by
  have h := amplify_counts (width weights) K a n seed
    (TaylorActualLCU.instructions weights k K a n τ)
  have hb := TaylorActualLCU.direction_counts weights k K a n τ
  exact ⟨by simpa [instructions,hb.1,hb.2] using h.1,
    by simpa [instructions,hb.1,hb.2] using h.2.1⟩

/-- Three actual body costs, four charged masked reflections, and six tags.
G is the real finite old-body known count, not a semantic oracle macro count. -/
theorem compiled_resources (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions weights k K a n τ seed))=3*K ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n τ seed)) ≤
        3*adjointGateCount (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions weights k K a n τ))+
          4*(2*(K*a)+TaylorZeroReflection.cost (auxWidth (width weights) K a))+6 := by
  constructor
  · rw [TaylorQueryInstructions.compiled_queryCount,
      (direction_counts weights k K a n τ seed).1,
      (direction_counts weights k K a n τ seed).2]
    omega
  · rw [TaylorQueryInstructions.compiled_gateCount,TaylorQueryInstructions.compiled_gateCount]
    have hc := (amplify_counts (width weights) K a n seed
      (TaylorActualLCU.instructions weights k K a n τ)).2.2
    have hr := TaylorFrameReflection.instructions_length (width weights) K a n seed
    change TaylorQueryInstructions.gateCount (amplify _ _ _ _ _ _) ≤ _
    rw [hc]
    omega

theorem compiled_gate_bound (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n τ seed)) ≤
      3*(2*(TaylorPreparationPlacement.instructions weights k K a n).length+
        K*(1200*width weights+604+6*a)+1200*width weights+606)+
        4*(2*(K*a)+TaylorZeroReflection.cost (auxWidth (width weights) K a))+6 := by
  exact (compiled_resources weights k K a n τ seed).2.trans
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 3 (TaylorActualLCU.compiled_resources weights k K a n τ).2) _) _)

private theorem known_matrix_unitary {N : ℕ}
    (word : List (TaylorFiniteInstructions.Instruction N))
    (hw : reflectionLegal (word.map TaylorFiniteInstructions.interpret))
    (Q : Matrix (Reg N) (Reg N) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (word.map TaylorQueryInstructions.Instruction.known)) ∈
      Matrix.unitaryGroup (Reg N) ℂ := by
  rw [TaylorQueryInstructions.evaluate_known]
  exact reflectionProgramMatrix_unitary _ hw

set_option maxHeartbeats 800000 in
/-- Unitarity of the complete evaluated matrix follows from the old-body
matrix and actual known gates. This alone does not certify an executed
nonunitary source operation; the actual consumer supplies source unitarity
when queried, and K=0 executes no query. -/
theorem amplify_unitary (q K a n : ℕ) (seed : Reg a)
    (body : List (TaylorQueryInstructions.Instruction (oldWidth q K a n)))
    (hb : TaylorQueryInstructions.Legal body)
    (Q : Matrix (Old q K a n) (Old q K a n) ℂ)
    (hU : evaluate Q (TaylorQueryInstructions.compile body) ∈ Matrix.unitaryGroup (Old q K a n) ℂ) :
    evaluate (source q K a n Q) (TaylorQueryInstructions.compile (amplify q K a n seed body)) ∈
      Matrix.unitaryGroup (Extended q K a n) ℂ := by
  have hbl := TaylorQueryPrefixLift.prefixWord_legal (scratchWidth q K a) body hb
  have hB := TaylorQueryPrefixLift.prefixWord_unitary_of_body (scratchWidth q K a) body hb Q hU
  have hR := known_matrix_unitary _ (TaylorFrameReflection.instructions_legal q K a n seed)
    (source q K a n Q)
  have hM := known_matrix_unitary _ (globalMinusWord_legal q K a n) (source q K a n Q)
  have hBa := adjoint_unitary hB
  have hprod := (Matrix.unitaryGroup _ ℂ).mul_mem hM
    ((Matrix.unitaryGroup _ ℂ).mul_mem hR
      ((Matrix.unitaryGroup _ ℂ).mul_mem hB
        ((Matrix.unitaryGroup _ ℂ).mul_mem hR
          ((Matrix.unitaryGroup _ ℂ).mul_mem hBa
            ((Matrix.unitaryGroup _ ℂ).mul_mem hR
              ((Matrix.unitaryGroup _ ℂ).mul_mem hB hR))))))
  simpa only [amplify,reflectionWord,minusWord,source,TaylorQueryInstructions.evaluate_compile_append,
    TaylorQueryInstructions.evaluate_wordAdjoint _ _ hbl] using hprod

theorem actual_unitary (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hsrc : ∀ hK : 0<K, Q=portOracle (width weights) K a n ⟨0,hK⟩ V) :
    evaluate (source (width weights) K a n Q)
      (TaylorQueryInstructions.compile (instructions weights k K a n τ seed)) ∈
      Matrix.unitaryGroup (Extended (width weights) K a n) ℂ :=
  amplify_unitary _ _ _ _ _ _ (TaylorActualLCU.instructions_legal weights k K a n τ) Q
    (TaylorActualLCU.actual_unitary weights k K a n τ V hV Q hsrc)

theorem workspace_count (q K a n : ℕ) :
    extendedWidth q K a n=oldWidth q K a n+(auxWidth q K a-1) := rfl

private theorem phase_I {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : phaseRotation P Complex.I=Complex.I • ReflectionAbout P := by
  ext i j
  simp [phaseRotation,ReflectionAbout]
  ring

private theorem phase_negI {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : phaseRotation P (-Complex.I)=(-Complex.I) • ReflectionAbout P := by
  ext i j
  simp [phaseRotation,ReflectionAbout]
  ring

/-- Exact full Frozen operator, including the terminal phase and global minus.
No unitarity or projector premise is needed for this algebraic identity. -/
theorem coherentOAAOperator_product {ι σ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (U : Matrix ι ι ℂ) (F : Matrix ι σ ℂ) :
    coherentOAAOperator U F =
      -(ReflectionAbout (rangeProjector F)*U*ReflectionAbout (rangeProjector F)*Uᴴ*
        ReflectionAbout (rangeProjector F)*U*ReflectionAbout (rangeProjector F)) := by
  rw [coherentOAAOperator,coherentOAAWord,evaluate_compileQSVT]
  simp only [cubicPhases,phasedAlternating,Matrix.conjTranspose_conjTranspose,
    phase_I,phase_negI,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hi : ((-Complex.I)*Complex.I*Complex.I*Complex.I:ℂ)=(-1:ℂ) := by
    simp [Complex.I_mul_I]
  simpa only [← smul_smul,Matrix.mul_assoc,neg_one_smul] using
    congrArg (fun z : ℂ => z •
      (ReflectionAbout (rangeProjector F)*U*ReflectionAbout (rangeProjector F)*Uᴴ*
        ReflectionAbout (rangeProjector F)*U*ReflectionAbout (rangeProjector F))) hi

private theorem intertwines_mul {ι σ : Type} [Fintype ι] [Fintype σ]
    (J : Matrix ι σ ℂ) (A B : Matrix ι ι ℂ) (A₀ B₀ : Matrix σ σ ℂ)
    (hA : A*J=J*A₀) (hB : B*J=J*B₀) : (A*B)*J=J*(A₀*B₀) := by
  rw [Matrix.mul_assoc,hB,← Matrix.mul_assoc,hA,Matrix.mul_assoc]

theorem reflection_intertwining (weights : List ℕ) (K a n : ℕ) (seed : Reg a)
    (Q : Matrix (Extended (width weights) K a n) (Extended (width weights) K a n) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (reflectionWord (width weights) K a n seed)) *
        scratchFrame (width weights) K a n =
      scratchFrame (width weights) K a n *
        ReflectionAbout (rangeProjector (initialFrame weights K a n seed)) := by
  ext z x
  have h := TaylorFrameReflection.clean_action weights K a n seed (Qatlib.Foundations.PureStateMath.Ket x)
  rw [TaylorQueryInstructions.run_known Q] at h
  rw [← scratchFrame_mulVec,← scratchFrame_mulVec] at h
  have hz := congrFun h z
  simpa [reflectionWord,ApplyGate,Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hz

theorem minus_intertwining (q K a n : ℕ)
    (Q : Matrix (Extended q K a n) (Extended q K a n) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (minusWord q K a n)) * scratchFrame q K a n =
      scratchFrame q K a n * (-1 : Matrix (Old q K a n) (Old q K a n) ℂ) := by
  rw [Matrix.mul_neg,Matrix.mul_one]
  ext z x
  have h := globalMinus_clean_action q K a n (Qatlib.Foundations.PureStateMath.Ket x)
  rw [TaylorQueryInstructions.run_known Q,← scratchFrame_mulVec] at h
  have hz := congrFun h z
  simpa [minusWord,ApplyGate,Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hz

/-- Complete coherent intertwining of the emitted finite word. Only new
scratch is clean; every old vector is covered. No source unitarity is assumed. -/
theorem amplify_intertwining (weights : List ℕ) (K a n : ℕ) (seed : Reg a)
    (body : List (TaylorQueryInstructions.Instruction (oldWidth (width weights) K a n)))
    (hb : TaylorQueryInstructions.Legal body)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ) :
    evaluate (source (width weights) K a n Q)
        (TaylorQueryInstructions.compile (amplify (width weights) K a n seed body)) *
      scratchFrame (width weights) K a n =
    scratchFrame (width weights) K a n *
      coherentOAAOperator (evaluate Q (TaylorQueryInstructions.compile body))
        (initialFrame weights K a n seed) := by
  let q := width weights
  let J := scratchFrame q K a n
  let Q' := source q K a n Q
  let U := evaluate Q (TaylorQueryInstructions.compile body)
  let R := ReflectionAbout (rangeProjector (initialFrame weights K a n seed))
  let b := TaylorQueryPrefixLift.prefixWord (scratchWidth q K a) body
  let B := evaluate Q' (TaylorQueryInstructions.compile b)
  let A := evaluate Q' (TaylorQueryInstructions.compile (TaylorQueryInstructions.wordAdjoint b))
  let T := evaluate Q' (TaylorQueryInstructions.compile (reflectionWord q K a n seed))
  let M := evaluate Q' (TaylorQueryInstructions.compile (minusWord q K a n))
  have hB : B*J=J*U := TaylorQueryPrefixLift.clean_intertwining _ body hb Q
  have hA : A*J=J*Uᴴ := by
    have h := TaylorQueryPrefixLift.clean_intertwining (scratchWidth q K a)
      (TaylorQueryInstructions.wordAdjoint body) (legal_adjoint body hb) Q
    rw [TaylorQueryPrefixLift.prefixWord_adjoint,
      TaylorQueryInstructions.evaluate_wordAdjoint Q body hb] at h
    exact h
  have hT : T*J=J*R := reflection_intertwining weights K a n seed Q'
  have hM : M*J=J*(-1 : Matrix (Old q K a n) (Old q K a n) ℂ) :=
    minus_intertwining q K a n Q'
  have hprod := intertwines_mul J M (T*B*T*A*T*B*T) (-1) (R*U*R*Uᴴ*R*U*R) hM
    (intertwines_mul J (T*B*T*A*T*B) T (R*U*R*Uᴴ*R*U) R
      (intertwines_mul J (T*B*T*A*T) B (R*U*R*Uᴴ*R) U
        (intertwines_mul J (T*B*T*A) T (R*U*R*Uᴴ) R
          (intertwines_mul J (T*B*T) A (R*U*R) Uᴴ
            (intertwines_mul J (T*B) T (R*U) R
              (intertwines_mul J T B R U hT hB) hT) hA) hT) hB) hT)
  rw [coherentOAAOperator_product]
  simpa only [amplify,q,J,Q',U,R,b,B,A,T,M,TaylorQueryInstructions.evaluate_compile_append,
    Matrix.mul_assoc,neg_one_mul] using hprod

theorem instructions_intertwining (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ) :
    evaluate (source (width weights) K a n Q)
        (TaylorQueryInstructions.compile (instructions weights k K a n τ seed)) *
      scratchFrame (width weights) K a n =
    scratchFrame (width weights) K a n *
      coherentOAAOperator
        (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
        (initialFrame weights K a n seed) :=
  amplify_intertwining weights K a n seed _ (TaylorActualLCU.instructions_legal weights k K a n τ) Q

/-- Frozen robust OAA error transported by the concrete isometry J. The
encoding premise is generic here; the final original-input theorem supplies
it from the actual Taylor finite word and original single-slot access. -/
theorem clean_workspace_error (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix (Old (width weights) K a n) (Old (width weights) K a n) ℂ)
    (V : Matrix (Reg n) (Reg n) ℂ) (ε : ℝ)
    (hV : V ∈ Matrix.unitaryGroup (Reg n) ℂ)
    (henc : BlockEncoding V
      (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
      (initialFrame weights K a n seed) (initialFrame weights K a n seed) 2 ε)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (source (width weights) K a n Q)
          (TaylorQueryInstructions.compile (instructions weights k K a n τ seed)) *ᵥ
            (scratchFrame (width weights) K a n *ᵥ (initialFrame weights K a n seed *ᵥ ψ)) -
        scratchFrame (width weights) K a n *ᵥ (initialFrame weights K a n seed *ᵥ (V*ᵥψ)))‖ ≤
      Real.sqrt (2*coherentOAAError ε)*‖toEuclidean_fromVec ψ‖ := by
  have h := coherent_oaa_clean_workspace_error V _ (initialFrame weights K a n seed) ε hV henc ψ
  have he := instructions_intertwining weights k K a n τ seed Q
  rw [Matrix.mulVec_mulVec (initialFrame weights K a n seed *ᵥ ψ)
    (evaluate (source (width weights) K a n Q)
      (TaylorQueryInstructions.compile (instructions weights k K a n τ seed)))
    (scratchFrame (width weights) K a n), he,← Matrix.mulVec_mulVec,← Matrix.mulVec_sub]
  have hn := Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.stateVector_norm (scratchFrame_isometry (width weights) K a n)
    (coherentOAAOperator
      (evaluate Q (TaylorQueryInstructions.compile (TaylorActualLCU.instructions weights k K a n τ)))
      (initialFrame weights K a n seed) *ᵥ initialFrame weights K a n seed *ᵥ ψ -
        initialFrame weights K a n seed *ᵥ V *ᵥ ψ)
  change ‖toEuclidean_fromVec (_ *ᵥ _)‖ = ‖toEuclidean_fromVec _‖ at hn
  exact hn.le.trans h

set_option maxHeartbeats 800000 in
/-- The same real finite OAA word approximates the original H evolution on
the whole coherent output workspace. It requires no exact magnitude equality,
no assumed reflection law, and no assumed LCU success law. K=0 retains its
original vacuous source condition and needs no unused-source unitarity. -/
theorem actual_hamiltonian_consumer (p Q K k a n : ℕ) (hQpos : 0<Q) (hp : 2*p≤Q)
    (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0<α) (hHnorm : ‖H‖≤α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0<K, Qsrc=portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed)=(α:ℂ)⁻¹ • H)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (source (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n Qsrc)
          (TaylorQueryInstructions.compile
            (instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ seed)) *ᵥ
          (scratchFrame (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n *ᵥ
            (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed *ᵥ ψ)) -
        scratchFrame (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n *ᵥ
          (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed *ᵥ
            (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ) *ᵥ ψ)))‖ ≤
      Real.sqrt (2*coherentOAAError (TaylorMagnitudeApproximation.totalError p Q K k α τ))*
        ‖toEuclidean_fromVec ψ‖ := by
  exact clean_workspace_error (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ seed Qsrc
    (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
    (TaylorMagnitudeApproximation.totalError p Q K k α τ)
    (TaylorHamiltonianPolynomial.target_unitary H hH τ)
    (TaylorMagnitudeApproximation.actual_scale_two_encoding p Q K k a n hQpos hp τ H hH α hα
      hHnorm V hV Qsrc hsrc seed hcorner) ψ

end QuantumAlgorithmResearch.DenseHistory.TaylorCoherentOAA
