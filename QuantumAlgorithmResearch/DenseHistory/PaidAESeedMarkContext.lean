import QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
import QuantumAlgorithmResearch.DenseHistory.PaidControlledSeedReflection
import QuantumAlgorithmResearch.DenseHistory.PaidReadoutMark
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual finite seed-reflection and readout-mark words in the one AE layout.
The seed reflects all D old A wires, including their readout and prior AND;
only its real D-1 ladder and the shared external-control AND are fresh.
The counter, phase wires and comparison reserve are spectators. No matrix
or source action law is an input to either finite instruction constructor.

The complete rectangular identities below use the existing PaidAECommonFrame.frame.
They hold for arbitrary joint counter/AE/old-register inputs. Their proof
uses exact local basis phases, actual known-gate context transport, and
linearity, rather than a dimension-dependent approximate column argument.
Nothing asserts ideal reflection on a dirty ladder, or builds an AE loop.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAESeedMarkContext

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord FiniteKnownControlReference
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator


/-- The actual local Whole layout is [AE flag, D old wires, D-1 ladder, AND]. -/
def seedAddress (h D i : ℕ) : ℕ :=
  if i=0 then h+2 else if i<PaidControlledSeedReflection.sourceWidth D+1 then h+2+i
  else PaidAECommonFrame.originalWidth h D+2

private theorem seedAddress_bound (h D : ℕ) (i : Fin (PaidControlledSeedReflection.sourceWidth D+2)) :
    seedAddress h D i.val<PaidAECommonFrame.physicalWidth h D := by
  have hi:=i.isLt
  unfold seedAddress
  split_ifs <;>
    dsimp [PaidControlledSeedReflection.sourceWidth,TaylorZeroReflection.totalWidth,PaidAECommonFrame.physicalWidth,
      PaidAECommonFrame.originalWidth,PaidAECommonFrame.ladderWidth,PaidAECommonFrame.comparisonWidth] at * <;> omega

def seedControllerEmbedding (h D : ℕ) :
    Fin (PaidControlledSeedReflection.sourceWidth D+2) ↪ Fin (PaidAECommonFrame.physicalWidth h D) where
  toFun i := ⟨seedAddress h D i.val,seedAddress_bound h D i⟩
  inj' := by
    intro i j he
    have hi:=i.isLt
    have hj:=j.isLt
    have hv:=congrArg Fin.val he
    change seedAddress h D i.val=seedAddress h D j.val at hv
    by_cases hi0 : i.val=0 <;> by_cases hi1 : i.val<PaidControlledSeedReflection.sourceWidth D+1 <;>
      by_cases hj0 : j.val=0 <;> by_cases hj1 : j.val<PaidControlledSeedReflection.sourceWidth D+1 <;>
      simp [seedAddress,hi0,hi1,hj0,hj1] at hv <;>
      apply Fin.ext <;>
      dsimp [PaidControlledSeedReflection.sourceWidth,TaylorZeroReflection.totalWidth,PaidAECommonFrame.originalWidth,
        PaidAECommonFrame.ladderWidth,PaidAECommonFrame.comparisonWidth] at * <;> omega

theorem seedControllerEmbedding_outer (h D : ℕ) :
    seedControllerEmbedding h D (outer (PaidControlledSeedReflection.sourceWidth D))=PaidAECommonFrame.aeWire h D := by
  apply Fin.ext
  change seedAddress h D 0=h+2
  simp [seedAddress]

theorem seedControllerEmbedding_source (h D : ℕ) (i : Fin (PaidControlledSeedReflection.sourceWidth D)) :
    seedControllerEmbedding h D (oldWire i)=PaidAECommonFrame.seedEmbedding h D i := by
  apply Fin.ext
  change seedAddress h D (i.val+1)=3+h+i.val
  have hi:=i.isLt
  have h0 : i.val+1≠0 := by omega
  have h1 : i.val+1<PaidControlledSeedReflection.sourceWidth D+1 := by omega
  simp only [seedAddress,if_neg h0,if_pos h1]
  omega

theorem seedControllerEmbedding_work (h D : ℕ) :
    seedControllerEmbedding h D (work (PaidControlledSeedReflection.sourceWidth D))=PaidAECommonFrame.andWire h D := by
  apply Fin.ext
  change seedAddress h D (PaidControlledSeedReflection.sourceWidth D+1)=PaidAECommonFrame.originalWidth h D+2
  simp [seedAddress]

theorem markEmbedding_outer (h D : ℕ) :
    PaidAECommonFrame.markEmbedding h D (0 : Fin (D+1))=PaidAECommonFrame.aeWire h D := by
  apply Fin.ext
  change 2+h=h+2
  omega

theorem markEmbedding_old (h D : ℕ) (i : Fin D) :
    PaidAECommonFrame.markEmbedding h D i.succ=PaidAECommonFrame.dataEmbedding h D i := by
  apply Fin.ext
  change 2+h+(i.val+1)=3+h+i.val
  omega

/-- Pure finite address renaming; no routing oracle or matrix is emitted. -/
def seedInstructions (h D : ℕ) : List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  renameWord (seedControllerEmbedding h D) (PaidControlledSeedReflection.instructions D)

def markInstructions (h : ℕ) {D : ℕ} (r : Fin D) :
    List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  renameWord (PaidAECommonFrame.markEmbedding h D) (PaidReadoutMark.instructions r)

noncomputable def sourcePoint (D : ℕ) (d : Reg D) : Reg (PaidControlledSeedReflection.sourceWidth D) :=
  (regAppendEquiv D (D-1)).symm (d,ZeroStr (D-1))

noncomputable def seedPoint (D : ℕ) (p : Bool × Reg D) : Reg (PaidControlledSeedReflection.sourceWidth D+2) :=
  cleanPoint (PaidControlledSeedReflection.sourceWidth D) (join (PaidControlledSeedReflection.sourceWidth D) p.1 (sourcePoint D p.2))

theorem sourcePoint_data (D : ℕ) (d : Reg D) (i : Fin D) :
    sourcePoint D d (Fin.castAdd (D-1) i)=d i := by
  change (regAppendEquiv D (D-1) (sourcePoint D d)).1 i=d i
  rw [sourcePoint,Equiv.apply_symm_apply]

theorem sourcePoint_ladder (D : ℕ) (d : Reg D) (i : Fin (D-1)) :
    sourcePoint D d (Fin.natAdd D i)=false := by
  change (regAppendEquiv D (D-1) (sourcePoint D d)).2 i=false
  rw [sourcePoint,Equiv.apply_symm_apply]
  rfl

theorem seedPoint_outer (D : ℕ) (p : Bool × Reg D) :
    seedPoint D p (outer (PaidControlledSeedReflection.sourceWidth D))=p.1 := by
  change cleanPoint (PaidControlledSeedReflection.sourceWidth D) _ (Fin.castAdd 1 0)=_
  rw [cleanPoint_prefix,join_zero]

theorem seedPoint_source (D : ℕ) (p : Bool × Reg D) (i : Fin (PaidControlledSeedReflection.sourceWidth D)) :
    seedPoint D p (oldWire i)=sourcePoint D p.2 i := by
  change cleanPoint (PaidControlledSeedReflection.sourceWidth D) _ (Fin.castAdd 1 i.succ)=_
  rw [cleanPoint_prefix,join_succ]

theorem seedPoint_work (D : ℕ) (p : Bool × Reg D) :
    seedPoint D p (work (PaidControlledSeedReflection.sourceWidth D))=false := cleanPoint_work _ _

private theorem relabel_ket {O I : Type*} [DecidableEq O] [DecidableEq I]
    (e : O ≃ I) (x : O) : relabelState e (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket (e x) := by
  funext y
  simp [relabelState,Qatlib.Foundations.PureStateMath.Ket,Equiv.symm_apply_eq]

private theorem identity_tensor_ket {C O I : Type*} [Fintype C] [DecidableEq C]
    [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (L : Matrix O I ℂ) (c : C) (i : I) :
    ((1 : Matrix C C ℂ) ⊗ₖ L)*ᵥQatlib.Foundations.PureStateMath.Ket (c,i)=TensorState (Qatlib.Foundations.PureStateMath.Ket c) (L*ᵥQatlib.Foundations.PureStateMath.Ket i) := by
  funext ⟨a,o⟩
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,TensorState,Matrix.one_apply]

theorem sourceFrame_ket (D : ℕ) (d : Reg D) :
    PaidControlledSeedReflection.sourceFrame D*ᵥQatlib.Foundations.PureStateMath.Ket d=Qatlib.Foundations.PureStateMath.Ket (sourcePoint D d) := by
  funext z
  simp [PaidControlledSeedReflection.sourceFrame,TaylorQueryPrefixLift.cleanFrame,sourcePoint,
    Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- Exact real local-frame column, including ladder and controller AND zeros. -/
theorem initialFrame_ket (D : ℕ) (p : Bool × Reg D) :
    PaidControlledSeedReflection.initialFrame D*ᵥQatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (seedPoint D p) := by
  rcases p with ⟨a,d⟩
  rw [PaidControlledSeedReflection.initialFrame,← Matrix.mulVec_mulVec,PaidControlledSeedReflection.controlFrame,
    PauliFiniteEnvironmentEvolution.rowRelabel_mulVec,identity_tensor_ket,sourceFrame_ket,
    tensorState_ket_ket,relabel_ket,cleanFrame_ket]
  rfl

/-- PaidAECommonFrame.point really reads as the existing seed input, with no D-bit premise. -/
theorem point_seed_read (h D : ℕ) (u : PaidAECommonFrame.Logical h D)
    (j : Fin (PaidControlledSeedReflection.sourceWidth D+2)) :
    PaidAECommonFrame.point h D u (seedControllerEmbedding h D j)=seedPoint D u.2 j := by
  by_cases h0 : j.val=0
  · have he : j=outer (PaidControlledSeedReflection.sourceWidth D) := Fin.ext h0
    rw [he,seedControllerEmbedding_outer,PaidAECommonFrame.point_ae,seedPoint_outer]
  by_cases hs : j.val<PaidControlledSeedReflection.sourceWidth D+1
  · let i : Fin (PaidControlledSeedReflection.sourceWidth D) := ⟨j.val-1,by omega⟩
    have he : j=oldWire i := by apply Fin.ext; change j.val=(j.val-1)+1; omega
    rw [he,seedControllerEmbedding_source,seedPoint_source]
    by_cases hd : i.val<D
    · let d : Fin D := ⟨i.val,hd⟩
      have hi : i=Fin.castAdd (D-1) d := Fin.ext rfl
      have ha : PaidAECommonFrame.seedEmbedding h D i=PaidAECommonFrame.dataEmbedding h D d := by
        apply Fin.ext
        rfl
      rw [ha,PaidAECommonFrame.point_data,hi,sourcePoint_data]
    · let l : Fin (D-1) := ⟨i.val-D,by
        have hb:=i.isLt
        change i.val<D+(D-1) at hb
        omega⟩
      have hi : i=Fin.natAdd D l := by apply Fin.ext; change i.val=D+(i.val-D); omega
      have ha : PaidAECommonFrame.seedEmbedding h D i=PaidAECommonFrame.ladderEmbedding h D l := by
        apply Fin.ext
        change 3+h+i.val=3+h+D+(i.val-D)
        omega
      rw [ha,PaidAECommonFrame.point_ladder,hi,sourcePoint_ladder]
  · have he : j=work (PaidControlledSeedReflection.sourceWidth D) := by
      apply Fin.ext
      have hb:=j.isLt
      change j.val=PaidControlledSeedReflection.sourceWidth D+1
      omega
    rw [he,seedControllerEmbedding_work,PaidAECommonFrame.point_and,seedPoint_work]

theorem point_mark_read (h D : ℕ) (u : PaidAECommonFrame.Logical h D) (j : Fin (D+1)) :
    PaidAECommonFrame.point h D u (PaidAECommonFrame.markEmbedding h D j)=join D u.2.1 u.2.2 j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [markEmbedding_outer,PaidAECommonFrame.point_ae,join_zero]
  · rw [markEmbedding_old,PaidAECommonFrame.point_data,join_succ]

private theorem extend_read {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L) (x : Reg a)
    (hr : ∀ i,s (e i)=x i) : wireContextExtend e s x=s := by
  funext j
  by_cases hj : ∃ i,e i=j
  · obtain ⟨i,rfl⟩:=hj
    exact ((wire_context_extend a L e s).1 x i).trans (hr i).symm
  · exact (wire_context_extend a L e s).2.1 x j hj

theorem point_seed_extend (h D : ℕ) (u : PaidAECommonFrame.Logical h D) :
    wireContextExtend (seedControllerEmbedding h D) (PaidAECommonFrame.point h D u)
      (seedPoint D u.2)=PaidAECommonFrame.point h D u :=
  extend_read _ _ _ (point_seed_read h D u)

theorem point_mark_extend (h D : ℕ) (u : PaidAECommonFrame.Logical h D) :
    wireContextExtend (PaidAECommonFrame.markEmbedding h D) (PaidAECommonFrame.point h D u)
      (join D u.2.1 u.2.2)=PaidAECommonFrame.point h D u :=
  extend_read _ _ _ (point_mark_read h D u)

noncomputable def seedPhase (D : ℕ) (p : Bool × Reg D) : ℂ :=
  if p.1 then (if p.2=ZeroStr D then 1 else -1) else 1

def markPhase (h : ℕ) {D : ℕ} (r : Fin D) (u : PaidAECommonFrame.Logical h D) : ℂ :=
  if u.2.1 && !(u.2.2 r) then -1 else 1

noncomputable def seedTarget (h D : ℕ) :
    Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ :=
  TensorGate (1 : Matrix (Reg h) (Reg h) ℂ) (PaidControlledSeedReflection.target D)

/-- Explicit signed-event diagonal; it is a proof specification, not a gate input. -/
noncomputable def markTarget (h : ℕ) {D : ℕ} (r : Fin D) :
    Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ := Matrix.diagonal (markPhase h r)

theorem seedTarget_unitary (h D : ℕ) :
    seedTarget h D ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ :=
  tensorGate_unitary (Submonoid.one_mem _) (PaidControlledSeedReflection.target_unitary D)

theorem seedTarget_adjoint (h D : ℕ) : (seedTarget h D)ᴴ=seedTarget h D := by
  rw [seedTarget,tensorGate_conjTranspose,Matrix.conjTranspose_one,
    PaidControlledSeedReflection.target_adjoint]

private theorem diagonal_ket {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (i : I) : Matrix.diagonal d*ᵥQatlib.Foundations.PureStateMath.Ket i=d i • Qatlib.Foundations.PureStateMath.Ket i := by
  funext j
  by_cases hj : j=i <;>
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,Matrix.diagonal_apply,Pi.smul_apply,smul_eq_mul,hj]

/-- Prove the zero-sector reflection before instantiating any register width
or real circuit aliases; this is pure finite-index matrix algebra. -/
private theorem basis_reflection_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (z : I) :
    (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket z)) : Matrix I I ℂ)=
      Matrix.diagonal (fun x => if x=z then (1:ℂ) else -1) := by
  ext x y
  by_cases hxy : x=y <;> by_cases hx : x=z <;> by_cases hy : y=z <;>
    simp_all [ReflectionAbout,outerProduct,Qatlib.Foundations.PureStateMath.Ket]
  all_goals norm_num

private theorem controlled_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℂ) :
    controlOracle (Matrix.diagonal f)=
      Matrix.diagonal (fun p : Bool × I => if p.1 then f p.2 else 1) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  cases a <;> cases b <;> by_cases hxy : x=y <;>
    simp [controlOracle,Qatlib.Concepts.BlockEncoding.LCU.select,hxy]

theorem local_seedTarget_diagonal (D : ℕ) : PaidControlledSeedReflection.target D=Matrix.diagonal (seedPhase D) := by
  have hr : (PaidControlledSeedReflection.reflection D : Matrix (Reg D) (Reg D) ℂ)=
      Matrix.diagonal (fun x : Reg D => if x=ZeroStr D then (1:ℂ) else -1) :=
    basis_reflection_diagonal (ZeroStr D)
  change controlOracle (PaidControlledSeedReflection.reflection D)=_
  rw [hr]
  exact controlled_diagonal _

theorem seedTarget_diagonal (h D : ℕ) :
    seedTarget h D=Matrix.diagonal (fun u : PaidAECommonFrame.Logical h D => seedPhase D u.2) := by
  rw [seedTarget,local_seedTarget_diagonal]
  ext ⟨x,p⟩ ⟨y,z⟩
  by_cases hxy : x=y <;> by_cases hpz : p=z <;>
    simp [TensorGate,hxy,hpz,Prod.mk.injEq]

theorem local_seed_basis (D : ℕ) (p : Bool × Reg D) :
    matrix (PaidControlledSeedReflection.instructions D)*ᵥQatlib.Foundations.PureStateMath.Ket (seedPoint D p)=seedPhase D p • Qatlib.Foundations.PureStateMath.Ket (seedPoint D p) := by
  have hh:=PaidControlledSeedReflection.coherent D (Qatlib.Foundations.PureStateMath.Ket p)
  rw [initialFrame_ket,local_seedTarget_diagonal,diagonal_ket,
    Matrix.mulVec_smul,initialFrame_ket] at hh
  exact hh

theorem local_seed_inverse_basis (D : ℕ) (p : Bool × Reg D) :
    matrix (PaidControlledSeedReflection.inverseInstructions D)*ᵥQatlib.Foundations.PureStateMath.Ket (seedPoint D p)=seedPhase D p • Qatlib.Foundations.PureStateMath.Ket (seedPoint D p) := by
  have hh:=PaidControlledSeedReflection.inverse_coherent D (Qatlib.Foundations.PureStateMath.Ket p)
  rw [initialFrame_ket,local_seedTarget_diagonal,diagonal_ket,
    Matrix.mulVec_smul,initialFrame_ket] at hh
  exact hh

private theorem context_smul {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e s (z • ψ)=z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

private theorem transport_phase {a L : ℕ} (e : Fin a ↪ Fin L) (s : Reg L)
    (word : List (Instruction a)) (hw : reflectionLegal (word.map interpret))
    (x : Reg a) (z : ℂ) (he : wireContextExtend e s x=s)
    (ha : matrix word*ᵥQatlib.Foundations.PureStateMath.Ket x=z • Qatlib.Foundations.PureStateMath.Ket x) :
    matrix (renameWord e word)*ᵥQatlib.Foundations.PureStateMath.Ket s=z • Qatlib.Foundations.PureStateMath.Ket s := by
  have hh:=context_program e s word hw (Qatlib.Foundations.PureStateMath.Ket x)
  simp only [run_reflectionCompile] at hh
  change matrix (renameWord e word)*ᵥwireContextEmbed e s (Qatlib.Foundations.PureStateMath.Ket x)=
    wireContextEmbed e s (matrix word*ᵥQatlib.Foundations.PureStateMath.Ket x) at hh
  rw [wire_context_ket,he,ha,context_smul,wire_context_ket,he] at hh
  exact hh

theorem seed_basis (h D : ℕ) (u : PaidAECommonFrame.Logical h D) :
    matrix (seedInstructions h D)*ᵥQatlib.Foundations.PureStateMath.Ket (PaidAECommonFrame.point h D u)=
      seedPhase D u.2 • Qatlib.Foundations.PureStateMath.Ket (PaidAECommonFrame.point h D u) :=
  transport_phase _ _ _ (PaidControlledSeedReflection.resources D).1 _ _ (point_seed_extend h D u) (local_seed_basis D u.2)

theorem mark_basis (h : ℕ) {D : ℕ} (r : Fin D) (u : PaidAECommonFrame.Logical h D) :
    matrix (markInstructions h r)*ᵥQatlib.Foundations.PureStateMath.Ket (PaidAECommonFrame.point h D u)=
      markPhase h r u • Qatlib.Foundations.PureStateMath.Ket (PaidAECommonFrame.point h D u) := by
  have hm : matrix (PaidReadoutMark.instructions r)*ᵥQatlib.Foundations.PureStateMath.Ket (join D u.2.1 u.2.2)=
      markPhase h r u • Qatlib.Foundations.PureStateMath.Ket (join D u.2.1 u.2.2) := by
    rw [PaidReadoutMark.matrix_eq_target]
    simpa only [PaidReadoutMark.target,PaidReadoutMark.phase,markPhase,join_zero,join_succ] using
      diagonal_ket (PaidReadoutMark.phase r) (join D u.2.1 u.2.2)
  exact transport_phase _ _ _ (PaidReadoutMark.instructions_legal r) _ _ (point_mark_extend h D u) hm

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (hk : ∀ i,A*ᵥQatlib.Foundations.PureStateMath.Ket i=B*ᵥQatlib.Foundations.PureStateMath.Ket i) : A=B := by
  ext o i
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun (hk i) o

/-- Strong common-frame identity, not only a compressed reflection corner. -/
theorem seed_intertwining (h D : ℕ) :
    matrix (seedInstructions h D)*PaidAECommonFrame.frame h D=PaidAECommonFrame.frame h D*seedTarget h D := by
  apply matrix_eq_of_kets
  intro u
  simp only [← Matrix.mulVec_mulVec,PaidAECommonFrame.frame_ket]
  rw [seedTarget_diagonal,diagonal_ket,Matrix.mulVec_smul,PaidAECommonFrame.frame_ket]
  exact seed_basis h D u

/-- Full old-register marking; no old bit or comparison scratch is borrowed. -/
theorem mark_intertwining (h : ℕ) {D : ℕ} (r : Fin D) :
    matrix (markInstructions h r)*PaidAECommonFrame.frame h D=PaidAECommonFrame.frame h D*markTarget h r := by
  apply matrix_eq_of_kets
  intro u
  simp only [← Matrix.mulVec_mulVec,PaidAECommonFrame.frame_ket]
  rw [markTarget,diagonal_ket,Matrix.mulVec_smul,PaidAECommonFrame.frame_ket]
  exact mark_basis h r u

theorem seed_coherent (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (seedInstructions h D)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(seedTarget h D*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M => M*ᵥψ) (seed_intertwining h D)

theorem mark_coherent (h : ℕ) {D : ℕ} (r : Fin D) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (markInstructions h r)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(markTarget h r*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M => M*ᵥψ) (mark_intertwining h r)

theorem seed_inverse_word (h D : ℕ) :
    wordAdjoint (seedInstructions h D)=
      renameWord (seedControllerEmbedding h D) (PaidControlledSeedReflection.inverseInstructions D) :=
  (renameWord_wordAdjoint _ _).symm

theorem seed_inverse_intertwining (h D : ℕ) :
    matrix (wordAdjoint (seedInstructions h D))*PaidAECommonFrame.frame h D=
      PaidAECommonFrame.frame h D*seedTarget h D := by
  apply matrix_eq_of_kets
  intro u
  simp only [← Matrix.mulVec_mulVec,PaidAECommonFrame.frame_ket]
  rw [seedTarget_diagonal,diagonal_ket,Matrix.mulVec_smul,PaidAECommonFrame.frame_ket,seed_inverse_word]
  exact transport_phase _ _ _ (PaidControlledSeedReflection.inverse_resources D).1 _ _
    (point_seed_extend h D u) (local_seed_inverse_basis D u.2)

theorem mark_inverse_word (h : ℕ) {D : ℕ} (r : Fin D) :
    wordAdjoint (markInstructions h r)=markInstructions h r := by
  rw [markInstructions,← renameWord_wordAdjoint]
  rfl

theorem mark_inverse_intertwining (h : ℕ) {D : ℕ} (r : Fin D) :
    matrix (wordAdjoint (markInstructions h r))*PaidAECommonFrame.frame h D=
      PaidAECommonFrame.frame h D*markTarget h r := by
  rw [mark_inverse_word]
  exact mark_intertwining h r

theorem seed_inverse_coherent (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (wordAdjoint (seedInstructions h D))*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(seedTarget h D*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M => M*ᵥψ) (seed_inverse_intertwining h D)

theorem mark_inverse_coherent (h : ℕ) {D : ℕ} (r : Fin D) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (wordAdjoint (markInstructions h r))*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(markTarget h r*ᵥψ) := by
  rw [mark_inverse_word]
  exact mark_coherent h r ψ

theorem seed_resources (h D : ℕ) :
    reflectionLegal ((seedInstructions h D).map interpret) ∧
      QueryCount (reflectionCompile ((seedInstructions h D).map interpret))=0 ∧
      GateCount (reflectionCompile ((seedInstructions h D).map interpret))≤31*TaylorZeroReflection.cost D := by
  refine ⟨renameWord_legal _ _ (PaidControlledSeedReflection.resources D).1,queryCount_reflectionCompile _,?_⟩
  simpa only [seedInstructions,gateCount_reflectionCompile,List.length_map,renameWord_length]
    using PaidControlledSeedReflection.instructions_length_le D

theorem seed_unitary (h D : ℕ) :
    matrix (seedInstructions h D) ∈ Matrix.unitaryGroup (Reg (PaidAECommonFrame.physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (seed_resources h D).1

theorem seed_inverse_resources (h D : ℕ) :
    reflectionLegal ((wordAdjoint (seedInstructions h D)).map interpret) ∧
      (wordAdjoint (seedInstructions h D)).length=(seedInstructions h D).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (seedInstructions h D)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (seedInstructions h D)).map interpret))≤31*TaylorZeroReflection.cost D := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [seed_inverse_word]
    exact renameWord_legal _ _ (PaidControlledSeedReflection.inverse_resources D).1
  · simpa only [gateCount_reflectionCompile,List.length_map,wordAdjoint_length] using
      (seed_resources h D).2.2

theorem mark_resources (h : ℕ) {D : ℕ} (r : Fin D) :
    reflectionLegal ((markInstructions h r).map interpret) ∧
      (markInstructions h r).length=5 ∧
      QueryCount (reflectionCompile ((markInstructions h r).map interpret))=0 ∧
      GateCount (reflectionCompile ((markInstructions h r).map interpret))=5 := by
  refine ⟨renameWord_legal _ _ (PaidReadoutMark.instructions_legal r),?_,queryCount_reflectionCompile _,?_⟩
  · rw [markInstructions,renameWord_length,PaidReadoutMark.instructions_length]
  · rw [gateCount_reflectionCompile,List.length_map,markInstructions,renameWord_length,PaidReadoutMark.instructions_length]

theorem mark_unitary (h : ℕ) {D : ℕ} (r : Fin D) :
    matrix (markInstructions h r) ∈ Matrix.unitaryGroup (Reg (PaidAECommonFrame.physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (mark_resources h r).1

theorem mark_inverse_resources (h : ℕ) {D : ℕ} (r : Fin D) :
    reflectionLegal ((wordAdjoint (markInstructions h r)).map interpret) ∧
      (wordAdjoint (markInstructions h r)).length=5 ∧
      QueryCount (reflectionCompile ((wordAdjoint (markInstructions h r)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (markInstructions h r)).map interpret))=5 := by
  rw [mark_inverse_word]
  exact mark_resources h r

theorem seed_inverse_matrix (h D : ℕ) :
    matrix (wordAdjoint (seedInstructions h D))=(matrix (seedInstructions h D))ᴴ :=
  matrix_wordAdjoint _ (seed_resources h D).1

theorem mark_inverse_matrix (h : ℕ) {D : ℕ} (r : Fin D) :
    matrix (wordAdjoint (markInstructions h r))=(matrix (markInstructions h r))ᴴ :=
  matrix_wordAdjoint _ (mark_resources h r).1

/-- Width is still PaidAECommonFrame.physicalWidth h 0; only the real local word is empty. -/
theorem seedInstructions_zero (h : ℕ) : seedInstructions h 0=[] := by
  simp [seedInstructions,PaidControlledSeedReflection.instructions_zero,renameWord]

theorem seedTarget_zero (h : ℕ) : seedTarget h 0=1 := by
  rw [seedTarget,PaidControlledSeedReflection.target_zero,tensorGate_one]

end QuantumAlgorithmResearch.DenseHistory.PaidAESeedMarkContext
