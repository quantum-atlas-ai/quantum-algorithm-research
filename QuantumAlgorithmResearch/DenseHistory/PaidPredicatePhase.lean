import QuantumAlgorithmResearch.DenseHistory.FinitePredicateControl
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite predicate phase by an explicitly prepared Y-minus eigenwire.
Physical order is [predicate flag, phase eigenwire, N original bits, AND].
The three new bits start at zero; every original input vector is arbitrary.

The constructor reads only finite tags, the guard, z : Rat x Rat, and b.
The source is the actual single rotate tag. The two T-adjoint tags after H
prepare (|0> - i |1>)/sqrt(2), whose real-rotation eigenvalue is c+i*s.
The literal inverse of that three-tag preparation is paid too. The error
bound is on the complete physical output, including possible phase-wire
and flag leakage. It does not assume exact reset of those wires.

This is a generic guard primitive, not a QFT/AE compiler, a producer of z,
or fixed-alphabet synthesis of parameterized real rotations. Validation is recorded with the source PR.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.DenseHistory.PaidPredicatePhase

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord FinitePredicateControl
open scoped Classical BigOperators Matrix.Norms.L2Operator

def sourceWord (z : GaussianRat) : List (Instruction 1) := [.rotate 0 z]

def eigenPrep : List (Instruction 1) := [.h 0, .tadj 0, .tadj 0]

/-- The low source wire, shifted past the predicate flag; its value is one. -/
def phaseWire (N : ℕ) : Fin (1+N+2) := oldWire (Fin.castAdd N (0 : Fin 1))

/-- Three literal tags placed on the phase wire, preserving all other bits. -/
def prepWord (N : ℕ) : List (Instruction (1+N+2)) :=
  TaylorPrefixLift.prefixWord 1
    (FinitePauliControlPrefix.prependWord (prefixBody N eigenPrep))

theorem prepWord_literal (N : ℕ) :
    prepWord N = [.h (phaseWire N), .tadj (phaseWire N), .tadj (phaseWire N)] := rfl

def instructions {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    List (Instruction (1+N+2)) :=
  (prepWord N ++ guardedWord g (sourceWord z) b) ++ wordAdjoint (prepWord N)

def inverseInstructions {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    List (Instruction (1+N+2)) := wordAdjoint (instructions g z b)

/-- Only a semantic comparison scalar; never read by the instruction producer. -/
noncomputable def phaseData (z : GaussianRat) : ℂ := gaussianRatComplex z

noncomputable def target {N : ℕ} (g : Guard N) (z : GaussianRat) :
    Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => if g.enabled x then phaseData z else 1)

/-- Source/passive frame, with the source vector explicit and every old bit retained. -/
noncomputable def oldFrame (N : ℕ) (φ : Qatlib.Foundations.PureStateMath.QState (Reg 1)) :
    Matrix (Reg (1+N)) (Reg N) ℂ :=
  fun x d => φ (sourceRead 1 N x) *
    (1 : Matrix (Reg N) (Reg N) ℂ) (passiveRead 1 N x) d

/-- The actual three-zero initialization: phase zero and the guard's two zeros. -/
noncomputable def initialFrame (N : ℕ) : Matrix (Reg (1+N+2)) (Reg N) ℂ :=
  inputFrame 1 N * oldFrame N (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1))

noncomputable def initialPoint (N : ℕ) (d : Reg N) : Reg (1+N+2) :=
  inputPoint 1 N ((regAppendEquiv 1 N).symm (ZeroStr 1,d))

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (h : ∀ d, A *ᵥ Qatlib.Foundations.PureStateMath.Ket d = B *ᵥ Qatlib.Foundations.PureStateMath.Ket d) : A=B := by
  ext x d
  have hh := congrFun (h d) x
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

private theorem diagonal_ket {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℂ) (d : I) : Matrix.diagonal f *ᵥ Qatlib.Foundations.PureStateMath.Ket d = f d • Qatlib.Foundations.PureStateMath.Ket d := by
  funext x
  by_cases hxd : x=d
  · subst x
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,Qatlib.Foundations.PureStateMath.Ket]
  · simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,Qatlib.Foundations.PureStateMath.Ket,hxd]

private theorem legal_append {L : ℕ} (u v : List (Instruction L))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append,reflectionLegal_append]
  exact ⟨hu,hv⟩

theorem sourceWord_legal (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    reflectionLegal ((sourceWord z).map interpret) := by
  intro a ha
  have he : a=Sum.inl ((0 : Fin 1),TaylorTreeRotation.realRotation z) := by
    simpa [sourceWord,interpret] using ha
  subst a
  exact TaylorTreeRotation.realRotation_unitary z hz

theorem eigenPrep_legal : reflectionLegal (eigenPrep.map interpret) := by
  intro a ha
  have he : a=Sum.inl ((0 : Fin 1),Hadamard) ∨
      a=Sum.inl ((0 : Fin 1),tGateAdj) := by
    simpa [eigenPrep,interpret] using ha
  rcases he with rfl | rfl
  · exact hadamard_unitary
  · exact tGateAdj_mem_unitary

theorem prepWord_legal (N : ℕ) : reflectionLegal ((prepWord N).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources 1 _
    (FinitePauliControlPrefix.prependWord_legal _
      (TaylorPrefixLift.prefixWord_resources N eigenPrep eigenPrep_legal).1)).1

theorem prepWord_length (N : ℕ) : (prepWord N).length=3 := by
  simp [prepWord,prefixBody,TaylorPrefixLift.prefixWord_length,
    FinitePauliControlPrefix.prependWord_length,eigenPrep]

theorem instructions_legal {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((instructions g z b).map interpret) := by
  have hi : reflectionLegal ((wordAdjoint (prepWord N)).map interpret) := by
    rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (prepWord_legal N)
  exact legal_append _ _ (legal_append _ _ (prepWord_legal N)
    (guardedWord_legal g (sourceWord z) b)) hi

theorem instructions_unitary {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    matrix (instructions g z b) ∈ Matrix.unitaryGroup (Reg (1+N+2)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal g z b)

private def oneRead : Reg 1 ≃ Bool where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by
    funext i
    exact congrArg x (Subsingleton.elim (0 : Fin 1) i)
  right_inv _ := rfl

private theorem wire_one_entry (U : Matrix Bool Bool ℂ) (x y : Reg 1) :
    wireGate 1 0 U x y=U (x 0) (y 0) := by
  rw [wireGate_apply,if_pos]
  intro i hi
  exact False.elim (hi (Subsingleton.elim i 0))

private theorem source_entry (z : GaussianRat) (x y : Reg 1) :
    matrix (sourceWord z) x y=TaylorTreeRotation.realRotation z (x 0) (y 0) := by
  simp only [matrix,sourceWord,List.map_cons,List.map_nil,interpret,
    reflectionProgramMatrix,reflectionGateMatrix,Matrix.one_mul]
  exact wire_one_entry _ x y

/-- The sign is Y-minus, so the eigenvalue is z, not conjugate z. -/
noncomputable def eigenState : Qatlib.Foundations.PureStateMath.QState (Reg 1) :=
  fun x => if x 0 then -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ else (Real.sqrt 2 : ℂ)⁻¹

private theorem negative_exp_square :
    Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I) *
      Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I) = -Complex.I := by
  rw [← Complex.exp_add,
    show (((-(Real.pi/4):ℝ):ℂ)*Complex.I)+(((-(Real.pi/4):ℝ):ℂ)*Complex.I)=
      -((Real.pi:ℂ)/2*Complex.I) by push_cast; ring,
    Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]

private theorem negative_exp_square_cast :
    Complex.exp (-((Real.pi:ℂ)/4*Complex.I)) *
      Complex.exp (-((Real.pi:ℂ)/4*Complex.I)) = -Complex.I := by
  simpa using negative_exp_square

private theorem tadj_square : tGateAdj*tGateAdj=
    Matrix.diagonal (fun b : Bool => if b then -Complex.I else 1) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply,tGateAdj,Rz,negative_exp_square_cast]

/-- This state comes from the actual three-tag word on the actual zero seed. -/
theorem eigenPrep_zero : matrix eigenPrep *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1)=eigenState := by
  have hm : matrix eigenPrep=wireGate 1 0 ((tGateAdj*tGateAdj)*Hadamard) := by
    simp only [matrix,eigenPrep,List.map_cons,List.map_nil,reflectionProgramMatrix,
      interpret,reflectionGateMatrix,Matrix.one_mul]
    rw [← wireGate_mul,← wireGate_mul]
  funext x
  rw [show (matrix eigenPrep *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1)) x=matrix eigenPrep x (ZeroStr 1) by
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket],hm,wire_one_entry,tadj_square]
  simp [Matrix.diagonal_mul,Hadamard,eigenState,ZeroStr]

/-- Exact full vector eigenlaw for the supplied finite rotation data. -/
theorem source_eigen (z : GaussianRat) :
    matrix (sourceWord z) *ᵥ eigenState=phaseData z • eigenState := by
  funext x
  change (∑ y : Reg 1, matrix (sourceWord z) x y * eigenState y)=_
  rw [← oneRead.symm.sum_comp (fun y => matrix (sourceWord z) x y * eigenState y)]
  cases hx : x 0 <;>
    simp [source_entry,eigenState,oneRead,TaylorTreeRotation.realRotation,
      phaseData,gaussianRatComplex,hx,Pi.smul_apply,smul_eq_mul] <;>
    ring_nf
  all_goals (simp only [Complex.I_sq]; ring)

theorem oldFrame_ket (N : ℕ) (φ : Qatlib.Foundations.PureStateMath.QState (Reg 1)) (d : Reg N) :
    oldFrame N φ *ᵥ Qatlib.Foundations.PureStateMath.Ket d=
      relabelState (regAppendEquiv 1 N).symm (TensorState φ (Qatlib.Foundations.PureStateMath.Ket d)) := by
  funext x
  simp [oldFrame,Matrix.mulVec,dotProduct,TensorState,relabelState,Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply,
    sourceRead,passiveRead]

private theorem oldFrame_zero_entry (N : ℕ) (x : Reg (1+N)) (d : Reg N) :
    oldFrame N (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1)) x d=
      Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv 1 N).symm (ZeroStr 1,d)) x := by
  have he : x=(regAppendEquiv 1 N).symm (ZeroStr 1,d) ↔
      sourceRead 1 N x=ZeroStr 1 ∧ passiveRead 1 N x=d := by
    constructor
    · rintro rfl
      simp [sourceRead,passiveRead]
    · intro h
      apply (regAppendEquiv 1 N).injective
      simpa only [Equiv.apply_symm_apply] using Prod.ext h.1 h.2
  simp only [oldFrame,Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply,he]
  split_ifs <;> simp_all

theorem oldFrame_zero_isometry (N : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oldFrame N (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1))) := by
  have hinj : Function.Injective (fun d : Reg N =>
      (regAppendEquiv 1 N).symm (ZeroStr 1,d)) := by
    intro d e he
    exact congrArg Prod.snd ((regAppendEquiv 1 N).symm.injective he)
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext d e
  by_cases hde : d=e
  · subst e
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,oldFrame_zero_entry,Qatlib.Foundations.PureStateMath.Ket]
  · have hn : (regAppendEquiv 1 N).symm (ZeroStr 1,d) ≠
        (regAppendEquiv 1 N).symm (ZeroStr 1,e) := fun he => hde (hinj he)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,oldFrame_zero_entry,Qatlib.Foundations.PureStateMath.Ket,Ne.symm hn,hde]

theorem initialFrame_isometry (N : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame N) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (inputFrame_isometry 1 N) (oldFrame_zero_isometry N)

theorem initialFrame_ket (N : ℕ) (d : Reg N) :
    initialFrame N *ᵥ Qatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket (initialPoint N d) := by
  have hz : oldFrame N (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1)) *ᵥ Qatlib.Foundations.PureStateMath.Ket d=
      Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv 1 N).symm (ZeroStr 1,d)) := by
    funext x
    simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using oldFrame_zero_entry N x d
  rw [initialFrame,← Matrix.mulVec_mulVec,hz,inputFrame_ket]
  rfl

theorem initialPoint_phase (N : ℕ) (d : Reg N) : initialPoint N d (phaseWire N)=false := by
  rw [initialPoint,phaseWire,inputPoint_old]
  change (regAppendEquiv 1 N ((regAppendEquiv 1 N).symm (ZeroStr 1,d))).1 0=false
  simp [ZeroStr]

theorem initialPoint_original (N : ℕ) (d : Reg N) (i : Fin N) :
    initialPoint N d (oldWire (Fin.natAdd 1 i))=d i := by
  rw [initialPoint,inputPoint_old]
  change (regAppendEquiv 1 N ((regAppendEquiv 1 N).symm (ZeroStr 1,d))).2 i=d i
  simp

theorem initialPoint_outer (N : ℕ) (d : Reg N) : initialPoint N d (outer (1+N))=false :=
  inputPoint_outer _ _ _

theorem initialPoint_and (N : ℕ) (d : Reg N) : initialPoint N d (work (1+N))=false :=
  inputPoint_work _ _ _

private theorem oldFrame_program (N : ℕ) (w : List (Instruction 1))
    (hw : reflectionLegal (w.map interpret)) (φ : Qatlib.Foundations.PureStateMath.QState (Reg 1)) :
    matrix (prefixBody N w)*oldFrame N φ=oldFrame N (matrix w *ᵥ φ) := by
  apply matrix_eq_of_kets
  intro d
  rw [← Matrix.mulVec_mulVec,oldFrame_ket,oldFrame_ket]
  have hh := TaylorPrefixLift.prefixWord_run_tensor N w hw φ (Qatlib.Foundations.PureStateMath.Ket d)
  simpa only [prefixBody,matrix,run_reflectionCompile,ApplyGate] using hh

private theorem oldFrame_smul (N : ℕ) (c : ℂ) (φ : Qatlib.Foundations.PureStateMath.QState (Reg 1)) :
    oldFrame N (c • φ)=c • oldFrame N φ := by
  ext x d
  simp [oldFrame,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

private theorem prepend_flag_frame {G : ℕ} (w : List (Instruction G))
    (hw : reflectionLegal (w.map interpret)) :
    matrix (FinitePauliControlPrefix.prependWord w)*FinitePredicateControl.flagFrame G (fun _ => false)=
      FinitePredicateControl.flagFrame G (fun _ => false)*matrix w := by
  ext x d
  have he := congrFun (congrFun (FinitePauliControlPrefix.prependWord_matrix w hw)
    (FinitePauliControlPrefix.readEquiv G x)) (false,d)
  have hp : matrix (FinitePauliControlPrefix.prependWord w) x
      (FiniteKnownControlReference.join G false d)=
      if x 0=false then matrix w (FiniteKnownControlReference.oldRead G x) d else 0 := by
    change matrix (FinitePauliControlPrefix.prependWord w)
        ((FinitePauliControlPrefix.readEquiv G).symm (FinitePauliControlPrefix.readEquiv G x))
        ((FinitePauliControlPrefix.readEquiv G).symm (false,d)) =
      parallelOracle (J := Bool) (matrix w) (FinitePauliControlPrefix.readEquiv G x) (false,d) at he
    rw [Equiv.symm_apply_apply] at he
    exact he
  have hl : (matrix (FinitePauliControlPrefix.prependWord w)*
      FinitePredicateControl.flagFrame G (fun _ => false)) x d=
      matrix (FinitePauliControlPrefix.prependWord w) x (FiniteKnownControlReference.join G false d) := by
    simp [Matrix.mul_apply,FinitePredicateControl.flagFrame]
  rw [hl,hp]
  by_cases hx : x 0=false <;>
    simp [Matrix.mul_apply,FinitePredicateControl.flagFrame_entry,hx,ite_mul]

private theorem prep_input_frame (N : ℕ) :
    matrix (prepWord N)*inputFrame 1 N=inputFrame 1 N*matrix (prefixBody N eigenPrep) := by
  have hw := (TaylorPrefixLift.prefixWord_resources N eigenPrep eigenPrep_legal).1
  have hp := FiniteKnownControlWord.prefix_intertwining
    (FinitePauliControlPrefix.prependWord (prefixBody N eigenPrep))
    (FinitePauliControlPrefix.prependWord_legal _ hw)
  change matrix (prepWord N)*cleanFrame (1+N)=
    cleanFrame (1+N)*matrix (FinitePauliControlPrefix.prependWord (prefixBody N eigenPrep)) at hp
  rw [inputFrame,← Matrix.mul_assoc,hp,Matrix.mul_assoc]
  erw [prepend_flag_frame _ hw]
  simp only [Matrix.mul_assoc,prefixBody]

theorem prep_frame (N : ℕ) :
    matrix (prepWord N)*initialFrame N=inputFrame 1 N*oldFrame N eigenState := by
  rw [initialFrame,← Matrix.mul_assoc,prep_input_frame,Matrix.mul_assoc,
    oldFrame_program N eigenPrep eigenPrep_legal,eigenPrep_zero]

theorem oldFrame_eigen_isometry (N : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oldFrame N eigenState) := by
  have he : oldFrame N eigenState=
      matrix (prefixBody N eigenPrep)*oldFrame N (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1)) := by
    rw [oldFrame_program N eigenPrep eigenPrep_legal,eigenPrep_zero]
  rw [he]
  exact Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul
    (reflectionProgramMatrix_unitary _
      (TaylorPrefixLift.prefixWord_resources N eigenPrep eigenPrep_legal).1).1
    (oldFrame_zero_isometry N)

private theorem selected_fiber {N : ℕ} (g : Guard N) (w : List (Instruction 1))
    (φ : Qatlib.Foundations.PureStateMath.QState (Reg 1)) (d : Reg N) :
    selectedMatrix g w *ᵥ (oldFrame N φ *ᵥ Qatlib.Foundations.PureStateMath.Ket d)=
      (if g.enabled d then matrix (prefixBody N w) else 1) *ᵥ (oldFrame N φ *ᵥ Qatlib.Foundations.PureStateMath.Ket d) := by
  funext x
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : passiveRead 1 N y=d
  · by_cases hg : g.enabled d
    · simp only [selectedMatrix,hy,if_pos hg]
    · simp only [selectedMatrix,hy,if_neg hg]
  · have hv : (∑ j : Reg N,oldFrame N φ y j*Qatlib.Foundations.PureStateMath.Ket d j)=0 := by
      simp [oldFrame,Matrix.one_apply,Qatlib.Foundations.PureStateMath.Ket,hy]
    simp only [hv,mul_zero]

/-- A complete matrix identity before applying the finite controller approximation. -/
theorem selected_frame {N : ℕ} (g : Guard N) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) :
    selectedMatrix g (sourceWord z)*oldFrame N eigenState=
      oldFrame N eigenState*target g z := by
  have he : matrix (prefixBody N (sourceWord z))*oldFrame N eigenState=
      phaseData z • oldFrame N eigenState := by
    rw [oldFrame_program N (sourceWord z) (sourceWord_legal z hz),source_eigen,oldFrame_smul]
  apply matrix_eq_of_kets
  intro d
  rw [← Matrix.mulVec_mulVec,selected_fiber,← Matrix.mulVec_mulVec,
    target,diagonal_ket,Matrix.mulVec_smul]
  cases g.enabled d
  · simp only [Bool.false_eq_true,if_false,Matrix.one_mulVec,one_smul]
  · simp only [if_true]
    rw [Matrix.mulVec_mulVec,he,Matrix.smul_mulVec]

theorem target_unitary {N : ℕ} (g : Guard N) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) : target g z ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  have hr : (z.1:ℝ)^2+(z.2:ℝ)^2=1 := by exact_mod_cast hz
  have hs : star (phaseData z)*phaseData z=1 := by
    apply Complex.ext
    · simpa [phaseData,gaussianRatComplex,Complex.star_def,pow_two] using hr
    · simp [phaseData,gaussianRatComplex]; ring
  rw [target,Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext x
  change star (if g.enabled x then phaseData z else 1) *
    (if g.enabled x then phaseData z else 1)=1
  cases hg : g.enabled x
  · simp
  · simpa only [hg,if_true] using hs

theorem rotationCount_prefix (N : ℕ) (z : GaussianRat) :
    FiniteKnownControlWhole.rotationCount (prefixBody N (sourceWord z))=1 := rfl

/-- Full physical output, with no postselection and no reset assumption. -/
theorem output_error {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ)
    (hz : z.1^2+z.2^2=1) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (instructions g z b)*ᵥ(initialFrame N*ᵥψ)-
        initialFrame N*ᵥ(target g z*ᵥψ))‖ ≤
      (4/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  let A := matrix (prepWord N)
  let F := initialFrame N
  let Y := oldFrame N eigenState
  let Q := inputFrame 1 N
  let G := matrix (guardedWord g (sourceWord z) b)
  have hA : A ∈ Matrix.unitaryGroup (Reg (1+N+2)) ℂ :=
    reflectionProgramMatrix_unitary _ (prepWord_legal N)
  have hf : A*F=Q*Y := prep_frame N
  have hb : Aᴴ*(Q*Y)=F := by
    rw [← hf,← Matrix.mul_assoc,show Aᴴ*A=1 from hA.1,Matrix.one_mul]
  have he := guarded_output_error g (sourceWord z) b (sourceWord_legal z hz) (Y*ᵥψ)
  rw [rotationCount_prefix,isometry_mulVec_norm (oldFrame_eigen_isometry N)] at he
  norm_num only [Nat.cast_one,mul_one] at he
  have hs : selectedMatrix g (sourceWord z)*Y=Y*target g z := selected_frame g z hz
  have hi : matrix (instructions g z b)=Aᴴ*G*A := by
    rw [instructions,matrix_append,matrix_append,matrix_wordAdjoint _ (prepWord_legal N)]
    change Aᴴ*(G*A)=(Aᴴ*G)*A
    exact (Matrix.mul_assoc Aᴴ G A).symm
  have hm : matrix (instructions g z b)*F-F*target g z=
      Aᴴ*((G*Q-Q*selectedMatrix g (sourceWord z))*Y) := by
    calc
      _ = (Aᴴ*G)*(A*F)-F*target g z := by
        rw [hi]
        simp only [Matrix.mul_assoc]
      _ = (Aᴴ*G)*(Q*Y)-(Aᴴ*(Q*Y))*target g z := by rw [hf,hb]
      _ = _ := by
        rw [Matrix.sub_mul,Matrix.mul_sub]
        simp only [Matrix.mul_assoc,hs]
  have hv := congrArg (fun B => B*ᵥψ) hm
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hv
  change ‖toEuclidean_fromVec
    (matrix (instructions g z b)*ᵥ(F*ᵥψ)-F*ᵥ(target g z*ᵥψ))‖ ≤ _
  rw [hv]
  have hAi : Aᴴ ∈ Matrix.unitaryGroup (Reg (1+N+2)) ℂ := conjTranspose_mem_unitaryGroup hA
  change ‖toEuclidean_fromVec (ApplyGate Aᴴ _)‖ ≤ _
  rw [norm_applyGate_of_mem_unitaryGroup hAi]
  exact he

/-- Only the controller's newly added AND is exactly restored by the
existing strong law. This reference retains the real finite approximation;
it does not replace it by target or assert phase/flag reset. -/
theorem and_clean_intertwining {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ)
    (hz : z.1^2+z.2^2=1) :
    let P := matrix (FinitePauliControlPrefix.prependWord (prefixBody N eigenPrep))
    let C := matrix (computePrefix 1 g)
    let V := FiniteKnownControlWhole.referenceWord (prefixBody N (sourceWord z)) b
    matrix (instructions g z b)*cleanFrame (1+N)=
      cleanFrame (1+N)*(Pᴴ*(Cᴴ*(V*C))*P) := by
  dsimp only
  have hw := (TaylorPrefixLift.prefixWord_resources N eigenPrep eigenPrep_legal).1
  have hP := FinitePauliControlPrefix.prependWord_legal (prefixBody N eigenPrep) hw
  have hp := FiniteKnownControlWord.prefix_intertwining
    (FinitePauliControlPrefix.prependWord (prefixBody N eigenPrep)) hP
  have hg := guarded_clean_intertwining g (sourceWord z) b (sourceWord_legal z hz)
  have hi := FiniteKnownControlWord.adjoint_intertwining _ _ _
    (reflectionProgramMatrix_unitary _ (prepWord_legal N))
    (reflectionProgramMatrix_unitary _ hP) hp
  change (matrix (prepWord N))ᴴ*cleanFrame (1+N)=
    cleanFrame (1+N)*
      (matrix (FinitePauliControlPrefix.prependWord (prefixBody N eigenPrep)))ᴴ at hi
  rw [← matrix_wordAdjoint _ (prepWord_legal N)] at hi
  have hpg := FiniteKnownControlWord.compose_intertwining _ _ _ _ _ hp hg
  have hall := FiniteKnownControlWord.compose_intertwining _ _ _ _ _ hpg hi
  simpa only [instructions,prepWord,matrix_append,Matrix.mul_assoc] using hall

private theorem sourceWord_length (z : GaussianRat) : (sourceWord z).length=1 := rfl

theorem length_le {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    (instructions g z b).length ≤ 37+2*g.computeCost := by
  have hg := guarded_length_le g (sourceWord z) b
  rw [sourceWord_length] at hg
  simp only [instructions,List.length_append,wordAdjoint_length,prepWord_length]
  omega

theorem resources {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((instructions g z b).map interpret) ∧
      QueryCount (reflectionCompile ((instructions g z b).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions g z b).map interpret)) ≤ 37+2*g.computeCost := by
  refine ⟨instructions_legal g z b,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact length_le g z b

theorem inverse_matrix {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    matrix (inverseInstructions g z b)=(matrix (instructions g z b))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal g z b)

theorem inverse_resources {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((inverseInstructions g z b).map interpret) ∧
      (inverseInstructions g z b).length=(instructions g z b).length ∧
      QueryCount (reflectionCompile ((inverseInstructions g z b).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions g z b).map interpret)) ≤ 37+2*g.computeCost := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal g z b)
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length]
    exact length_le g z b

/-- Same literal inverse, same complete three-zero frame and same error constant. -/
theorem inverse_output_error {N : ℕ} (g : Guard N) (z : GaussianRat) (b : ℕ)
    (hz : z.1^2+z.2^2=1) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec
      (matrix (inverseInstructions g z b)*ᵥ(initialFrame N*ᵥψ)-
        initialFrame N*ᵥ((target g z)ᴴ*ᵥψ))‖ ≤
      (4/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  rw [inverse_matrix]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (instructions_unitary g z b) (target_unitary g z hz) _ (output_error g z b hz) ψ

end QuantumAlgorithmResearch.DenseHistory.PaidPredicatePhase
