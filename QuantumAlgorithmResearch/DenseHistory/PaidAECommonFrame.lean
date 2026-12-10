import QuantumAlgorithmResearch.DenseHistory.PaidPredicatePhase
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
One actual AE register layout:
[phase guard, phase eigenwire, counter h, AE flag, all D old A wires,
 seed ladder D-1, comparison nodes 20h+10, shared AND].
The logical input is Reg h x (Bool x Reg D), without a cleanliness premise
on any of the D old wires. Every other coordinate is initialized to zero.

The finite embeddings below are literal gate-address maps. The common frame
is proved isometric from its real point coordinates; the outer/eigen/AND
coordinates match PaidPredicatePhase, hence the numerical-QFT layout. No
semantic equivalence is executed as a routing gate.

The one implemented consumer renames the actual Whole.controlWord of a
supplied finite legal Aword. Its full output estimate is uniform on all
joint counter/AE/data vectors, including entanglement. The proof transports
the whole rectangular Whole error by a genuine context isometry and tensor
identity. It never infers an operator bound from approximate basis columns.
No R0, mark, threshold, Grover iteration, QFT or AE loop is assembled here.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord FiniteKnownControlReference
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

abbrev Logical (h D : ℕ) := Reg h × (Bool × Reg D)
def ladderWidth (D : ℕ) : ℕ := D-1
def comparisonWidth (h : ℕ) : ℕ := 20*h+10
def originalWidth (h D : ℕ) : ℕ := h+1+D+ladderWidth D+comparisonWidth h
def physicalWidth (h D : ℕ) : ℕ := 1+originalWidth h D+2

def guardWire (h D : ℕ) : Fin (physicalWidth h D) := ⟨0,by unfold physicalWidth; omega⟩
def eigenWire (h D : ℕ) : Fin (physicalWidth h D) := ⟨1,by unfold physicalWidth; omega⟩
def aeWire (h D : ℕ) : Fin (physicalWidth h D) :=
  ⟨h+2,by dsimp [physicalWidth,originalWidth,comparisonWidth]; omega⟩
def andWire (h D : ℕ) : Fin (physicalWidth h D) :=
  ⟨originalWidth h D+2,by unfold physicalWidth; omega⟩

def originalEmbedding (h D : ℕ) : Fin (originalWidth h D) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨2+i.val,by have := i.isLt; unfold physicalWidth; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

theorem originalEmbedding_phase_address (h D : ℕ) (i : Fin (originalWidth h D)) :
    originalEmbedding h D i=oldWire (Fin.natAdd 1 i) := by
  apply Fin.ext
  change 2+i.val=(1+i.val)+1
  omega

def counterEmbedding (h D : ℕ) : Fin h ↪ Fin (physicalWidth h D) where
  toFun i := ⟨2+i.val,by have := i.isLt; dsimp [physicalWidth,originalWidth,comparisonWidth]; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

def dataEmbedding (h D : ℕ) : Fin D ↪ Fin (physicalWidth h D) where
  toFun i := ⟨3+h+i.val,by have := i.isLt; dsimp [physicalWidth,originalWidth,comparisonWidth]; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

/-- The entire real zero-reflection source window: D data plus D-1 ladder. -/
def seedEmbedding (h D : ℕ) : Fin (D+ladderWidth D) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨3+h+i.val,by have := i.isLt; dsimp [physicalWidth,originalWidth,comparisonWidth]; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

def ladderEmbedding (h D : ℕ) : Fin (ladderWidth D) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨3+h+D+i.val,by have := i.isLt; dsimp [physicalWidth,originalWidth,comparisonWidth]; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

def comparisonEmbedding (h D : ℕ) : Fin (comparisonWidth h) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨3+h+D+ladderWidth D+i.val,by have := i.isLt; dsimp [physicalWidth,originalWidth]; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

/-- AE flag followed by every old A wire, for future full-space marking. -/
def markEmbedding (h D : ℕ) : Fin (D+1) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨2+h+i.val,by have := i.isLt; dsimp [physicalWidth,originalWidth,comparisonWidth]; omega⟩
  inj' := by intro i j he; apply Fin.ext; have hv:=congrArg Fin.val he; dsimp at hv; omega

/-- These eight actual coordinate classes exhaust the physical register,
including all reserved scratch and the one shared AND. -/
theorem physical_ext (h D : ℕ) (u v : Reg (physicalWidth h D))
    (hguard : u (guardWire h D)=v (guardWire h D))
    (heigen : u (eigenWire h D)=v (eigenWire h D))
    (hcounter : ∀ i : Fin h,u (counterEmbedding h D i)=v (counterEmbedding h D i))
    (hae : u (aeWire h D)=v (aeWire h D))
    (hdata : ∀ i : Fin D,u (dataEmbedding h D i)=v (dataEmbedding h D i))
    (hladder : ∀ i : Fin (ladderWidth D),u (ladderEmbedding h D i)=v (ladderEmbedding h D i))
    (hcomparison : ∀ i : Fin (comparisonWidth h),
      u (comparisonEmbedding h D i)=v (comparisonEmbedding h D i))
    (hand : u (andWire h D)=v (andWire h D)) : u=v := by
  funext r
  have hr:=r.isLt
  by_cases h0 : r.val=0
  · have he : r=guardWire h D := Fin.ext h0
    subst r
    exact hguard
  by_cases h1 : r.val=1
  · have he : r=eigenWire h D := Fin.ext h1
    subst r
    exact heigen
  by_cases hc : r.val<h+2
  · let i : Fin h := ⟨r.val-2,by omega⟩
    have he : counterEmbedding h D i=r := by
      apply Fin.ext
      change 2+(r.val-2)=r.val
      omega
    simpa only [he] using hcounter i
  by_cases ha : r.val=h+2
  · have he : r=aeWire h D := Fin.ext ha
    subst r
    exact hae
  by_cases hd : r.val<3+h+D
  · let i : Fin D := ⟨r.val-(3+h),by omega⟩
    have he : dataEmbedding h D i=r := by
      apply Fin.ext
      change 3+h+(r.val-(3+h))=r.val
      omega
    simpa only [he] using hdata i
  by_cases hl : r.val<3+h+D+ladderWidth D
  · let i : Fin (ladderWidth D) := ⟨r.val-(3+h+D),by omega⟩
    have he : ladderEmbedding h D i=r := by
      apply Fin.ext
      change 3+h+D+(r.val-(3+h+D))=r.val
      omega
    simpa only [he] using hladder i
  by_cases hm : r.val<3+h+D+ladderWidth D+comparisonWidth h
  · let i : Fin (comparisonWidth h) := ⟨r.val-(3+h+D+ladderWidth D),by omega⟩
    have he : comparisonEmbedding h D i=r := by
      apply Fin.ext
      change 3+h+D+ladderWidth D+(r.val-(3+h+D+ladderWidth D))=r.val
      omega
    simpa only [he] using hcomparison i
  · have he : r=andWire h D := by
      apply Fin.ext
      change r.val=originalWidth h D+2
      dsimp [physicalWidth,originalWidth] at hr ⊢
      omega
    subst r
    exact hand

def controllerAddress (h D i : ℕ) : ℕ :=
  if i=0 then h+2 else if i<D+1 then h+2+i else originalWidth h D+2

private theorem controllerAddress_bound (h D : ℕ) (i : Fin (D+2)) :
    controllerAddress h D i.val<physicalWidth h D := by
  have hi:=i.isLt
  unfold controllerAddress
  split_ifs <;> dsimp [physicalWidth,originalWidth,comparisonWidth] <;> omega

/-- Actual Whole outer/data/AND wires, with the shared AND at the global end. -/
def controllerEmbedding (h D : ℕ) : Fin (D+2) ↪ Fin (physicalWidth h D) where
  toFun i := ⟨controllerAddress h D i.val,controllerAddress_bound h D i⟩
  inj' := by
    intro i j he
    have hi:=i.isLt
    have hj:=j.isLt
    have hv:=congrArg Fin.val he
    change controllerAddress h D i.val=controllerAddress h D j.val at hv
    by_cases hi0 : i.val=0 <;> by_cases hi1 : i.val<D+1 <;>
      by_cases hj0 : j.val=0 <;> by_cases hj1 : j.val<D+1 <;>
      simp [controllerAddress,hi0,hi1,hj0,hj1] at hv <;>
      apply Fin.ext <;> dsimp [originalWidth,comparisonWidth] at * <;> omega

theorem controllerEmbedding_outer (h D : ℕ) :
    controllerEmbedding h D (outer D)=aeWire h D := by
  apply Fin.ext
  change controllerAddress h D 0=h+2
  simp [controllerAddress]

theorem controllerEmbedding_old (h D : ℕ) (i : Fin D) :
    controllerEmbedding h D (oldWire i)=dataEmbedding h D i := by
  apply Fin.ext
  change controllerAddress h D (i.val+1)=3+h+i.val
  have hi:=i.isLt
  have h0 : i.val+1≠0 := by omega
  have h1 : i.val+1<D+1 := by omega
  simp only [controllerAddress,if_neg h0,if_pos h1]
  omega

theorem controllerEmbedding_work (h D : ℕ) :
    controllerEmbedding h D (work D)=andWire h D := by
  apply Fin.ext
  change controllerAddress h D (D+1)=originalWidth h D+2
  simp [controllerAddress]

private theorem controller_range (h D : ℕ) (i : Fin (D+2)) :
    (h+2≤(controllerEmbedding h D i).val ∧ (controllerEmbedding h D i).val≤h+D+2) ∨
      (controllerEmbedding h D i).val=originalWidth h D+2 := by
  change (h+2≤controllerAddress h D i.val ∧ controllerAddress h D i.val≤h+D+2) ∨
    controllerAddress h D i.val=originalWidth h D+2
  unfold controllerAddress
  split_ifs <;> omega

private theorem counter_outside_controller (h D : ℕ) (j : Fin h) :
    ¬∃ i,controllerEmbedding h D i=counterEmbedding h D j := by
  rintro ⟨i,he⟩
  have hr:=controller_range h D i
  have hv:=congrArg Fin.val he
  change (controllerEmbedding h D i).val=2+j.val at hv
  have hj:=j.isLt
  have hw : h≤originalWidth h D := by unfold originalWidth; omega
  rcases hr with hr | hr <;> omega

noncomputable def counterBackground (h D : ℕ) (x : Reg h) : Reg (physicalWidth h D) :=
  wireContextExtend (counterEmbedding h D) (ZeroStr (physicalWidth h D)) x

noncomputable def contextPoint (h D : ℕ) (x : Reg h) (y : Reg (D+2)) : Reg (physicalWidth h D) :=
  wireContextExtend (controllerEmbedding h D) (counterBackground h D x) y

theorem contextPoint_controller (h D : ℕ) (x : Reg h) (y : Reg (D+2)) (i : Fin (D+2)) :
    contextPoint h D x y (controllerEmbedding h D i)=y i :=
  (wire_context_extend _ _ (controllerEmbedding h D) (counterBackground h D x)).1 y i

theorem contextPoint_counter (h D : ℕ) (x : Reg h) (y : Reg (D+2)) (j : Fin h) :
    contextPoint h D x y (counterEmbedding h D j)=x j := by
  rw [contextPoint,(wire_context_extend _ _ (controllerEmbedding h D) _).2.1 _ _
    (counter_outside_controller h D j)]
  exact (wire_context_extend _ _ (counterEmbedding h D) _).1 x j

noncomputable def point (h D : ℕ) (u : Logical h D) : Reg (physicalWidth h D) :=
  contextPoint h D u.1 (cleanPoint D (join D u.2.1 u.2.2))

theorem point_counter (h D : ℕ) (u : Logical h D) (j : Fin h) :
    point h D u (counterEmbedding h D j)=u.1 j := contextPoint_counter _ _ _ _ _

theorem point_ae (h D : ℕ) (u : Logical h D) : point h D u (aeWire h D)=u.2.1 := by
  rw [point,← controllerEmbedding_outer,contextPoint_controller]
  change cleanPoint D (join D u.2.1 u.2.2) (Fin.castAdd 1 (0 : Fin (D+1)))=_
  rw [cleanPoint_prefix,join_zero]

theorem point_data (h D : ℕ) (u : Logical h D) (i : Fin D) :
    point h D u (dataEmbedding h D i)=u.2.2 i := by
  rw [point,← controllerEmbedding_old,contextPoint_controller]
  change cleanPoint D (join D u.2.1 u.2.2) (Fin.castAdd 1 i.succ)=_
  rw [cleanPoint_prefix,join_succ]

theorem point_and (h D : ℕ) (u : Logical h D) : point h D u (andWire h D)=false := by
  rw [point,← controllerEmbedding_work,contextPoint_controller,cleanPoint_work]

private theorem point_outside (h D : ℕ) (u : Logical h D) (r : Fin (physicalWidth h D))
    (hc : ¬∃ i,counterEmbedding h D i=r) (ha : ¬∃ i,controllerEmbedding h D i=r) :
    point h D u r=false := by
  rw [point,contextPoint,(wire_context_extend _ _ (controllerEmbedding h D) _).2.1 _ r ha]
  exact (wire_context_extend _ _ (counterEmbedding h D) _).2.1 _ r hc

private theorem point_low_zero (h D : ℕ) (u : Logical h D) (r : Fin (physicalWidth h D))
    (hr : r.val<2) : point h D u r=false := by
  apply point_outside h D u r
  · rintro ⟨i,he⟩
    have hv:=congrArg Fin.val he
    change 2+i.val=r.val at hv
    omega
  · rintro ⟨i,he⟩
    have hv:=congrArg Fin.val he
    have hh:=controller_range h D i
    rcases hh with hh | hh <;> omega

theorem point_guard (h D : ℕ) (u : Logical h D) : point h D u (guardWire h D)=false :=
  point_low_zero h D u _ (by change 0<2; omega)

theorem point_eigen (h D : ℕ) (u : Logical h D) : point h D u (eigenWire h D)=false :=
  point_low_zero h D u _ (by change 1<2; omega)

private theorem point_tail_zero (h D : ℕ) (u : Logical h D) (r : Fin (physicalWidth h D))
    (hr : h+D+2<r.val) (hl : r.val<originalWidth h D+2) : point h D u r=false := by
  apply point_outside h D u r
  · rintro ⟨i,he⟩
    have hv:=congrArg Fin.val he
    change 2+i.val=r.val at hv
    have hi:=i.isLt
    omega
  · rintro ⟨i,he⟩
    have hv:=congrArg Fin.val he
    have hh:=controller_range h D i
    rcases hh with hh | hh <;> omega

theorem point_ladder (h D : ℕ) (u : Logical h D) (i : Fin (ladderWidth D)) :
    point h D u (ladderEmbedding h D i)=false := by
  apply point_tail_zero h D u _
  · change h+D+2<3+h+D+i.val
    omega
  · have hi:=i.isLt
    change 3+h+D+i.val<originalWidth h D+2
    dsimp [originalWidth,comparisonWidth]
    omega

theorem point_comparison (h D : ℕ) (u : Logical h D) (i : Fin (comparisonWidth h)) :
    point h D u (comparisonEmbedding h D i)=false := by
  apply point_tail_zero h D u _
  · change h+D+2<3+h+D+ladderWidth D+i.val
    omega
  · have hi:=i.isLt
    change 3+h+D+ladderWidth D+i.val<originalWidth h D+2
    dsimp [originalWidth]
    omega

private theorem ketFrame_isometry {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (p : I → O) (hp : Function.Injective p) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (fun z i => Qatlib.Foundations.PureStateMath.Ket (p i) z : Matrix O I ℂ) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Qatlib.Foundations.PureStateMath.Ket]
  · have hn : p i≠p j := fun he => hij (hp he)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Qatlib.Foundations.PureStateMath.Ket,Ne.symm hn,hij]

noncomputable def contextFrame (h D : ℕ) :
    Matrix (Reg (physicalWidth h D)) (Reg h × Reg (D+2)) ℂ :=
  fun z u => Qatlib.Foundations.PureStateMath.Ket (contextPoint h D u.1 u.2) z

noncomputable def frame (h D : ℕ) : Matrix (Reg (physicalWidth h D)) (Logical h D) ℂ :=
  fun z u => Qatlib.Foundations.PureStateMath.Ket (point h D u) z

theorem frame_ket (h D : ℕ) (u : Logical h D) : frame h D*ᵥQatlib.Foundations.PureStateMath.Ket u=Qatlib.Foundations.PureStateMath.Ket (point h D u) := by
  funext z
  simp [frame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem contextFrame_ket (h D : ℕ) (u : Reg h × Reg (D+2)) :
    contextFrame h D*ᵥQatlib.Foundations.PureStateMath.Ket u=Qatlib.Foundations.PureStateMath.Ket (contextPoint h D u.1 u.2) := by
  funext z
  simp [contextFrame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem contextFrame_isometry (h D : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (contextFrame h D) := by
  apply ketFrame_isometry
  intro u v he
  apply Prod.ext
  · funext i
    simpa only [contextPoint_counter] using congrFun he (counterEmbedding h D i)
  · funext i
    simpa only [contextPoint_controller] using congrFun he (controllerEmbedding h D i)

theorem point_injective (h D : ℕ) : Function.Injective (point h D) := by
  intro u v he
  apply Prod.ext
  · funext i
    simpa only [point_counter] using congrFun he (counterEmbedding h D i)
  · apply Prod.ext
    · simpa only [point_ae] using congrFun he (aeWire h D)
    · funext i
      simpa only [point_data] using congrFun he (dataEmbedding h D i)

theorem frame_isometry (h D : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame h D) :=
  ketFrame_isometry _ (point_injective h D)

/-- The real old area read by the numerical-QFT implementation, including
both reserved scratch blocks; it is a proof-side reader only. -/
noncomputable def oldPoint (h D : ℕ) (u : Logical h D) : Reg (originalWidth h D) :=
  fun i => point h D u (originalEmbedding h D i)

theorem point_phase_compatible (h D : ℕ) (u : Logical h D) :
    point h D u=PaidPredicatePhase.initialPoint (originalWidth h D) (oldPoint h D u) := by
  funext r
  by_cases h0 : r.val=0
  · have he : r=guardWire h D := Fin.ext h0
    subst r
    rw [point_guard]
    exact (PaidPredicatePhase.initialPoint_outer _ _).symm
  by_cases h1 : r.val=1
  · have he : r=eigenWire h D := Fin.ext h1
    subst r
    rw [point_eigen]
    exact (PaidPredicatePhase.initialPoint_phase _ _).symm
  by_cases hl : r.val=originalWidth h D+2
  · have he : r=andWire h D := Fin.ext hl
    subst r
    rw [point_and]
    have ha : andWire h D=work (1+originalWidth h D) := by
      apply Fin.ext
      change originalWidth h D+2=(1+originalWidth h D)+1
      omega
    rw [ha]
    exact (PaidPredicatePhase.initialPoint_and _ _).symm
  · let i : Fin (originalWidth h D) := ⟨r.val-2,by
      have hb:=r.isLt
      dsimp [physicalWidth] at hb
      omega⟩
    have he : originalEmbedding h D i=r := by apply Fin.ext; dsimp [originalEmbedding,i]; omega
    rw [← he]
    change oldPoint h D u i=
      PaidPredicatePhase.initialPoint (originalWidth h D) (oldPoint h D u)
        (originalEmbedding h D i)
    rw [originalEmbedding_phase_address,PaidPredicatePhase.initialPoint_original]

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (hk : ∀ i,A*ᵥQatlib.Foundations.PureStateMath.Ket i=B*ᵥQatlib.Foundations.PureStateMath.Ket i) : A=B := by
  ext o i
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun (hk i) o

noncomputable def originalFrame (h D : ℕ) : Matrix (Reg (originalWidth h D)) (Logical h D) ℂ :=
  fun z u => Qatlib.Foundations.PureStateMath.Ket (oldPoint h D u) z

theorem originalFrame_ket (h D : ℕ) (u : Logical h D) :
    originalFrame h D*ᵥQatlib.Foundations.PureStateMath.Ket u=Qatlib.Foundations.PureStateMath.Ket (oldPoint h D u) := by
  funext z
  simp [originalFrame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem originalFrame_isometry (h D : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (originalFrame h D) := by
  apply ketFrame_isometry
  intro u v he
  apply point_injective h D
  rw [point_phase_compatible,point_phase_compatible,he]

/-- Exact compatibility with the real phase/QFT three-zero input frame. -/
theorem frame_phase_compatible (h D : ℕ) :
    frame h D=PaidPredicatePhase.initialFrame (originalWidth h D)*originalFrame h D := by
  apply matrix_eq_of_kets
  intro u
  have hh := Matrix.mulVec_mulVec (Qatlib.Foundations.PureStateMath.Ket u) (PaidPredicatePhase.initialFrame (originalWidth h D))
    (originalFrame h D)
  rw [originalFrame_ket,PaidPredicatePhase.initialFrame_ket,← point_phase_compatible] at hh
  exact (frame_ket h D u).trans hh

private theorem relabel_ket {O I : Type*} [DecidableEq O] [DecidableEq I]
    (e : O ≃ I) (x : O) : relabelState e (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket (e x) := by
  funext y
  simp [relabelState,Qatlib.Foundations.PureStateMath.Ket,Equiv.symm_apply_eq]

noncomputable def readerFrame (D : ℕ) : Matrix (Reg (D+1)) (Bool × Reg D) ℂ :=
  PauliFiniteEnvironmentEvolution.rowRelabel (FinitePauliControlPrefix.readEquiv D).symm
    (1 : Matrix (Bool × Reg D) (Bool × Reg D) ℂ)

theorem readerFrame_isometry (D : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (readerFrame D) := by
  apply PauliFiniteEnvironmentEvolution.rowRelabel_isometry
  change (1 : Matrix (Bool × Reg D) (Bool × Reg D) ℂ)ᴴ*1=1
  simp only [Matrix.conjTranspose_one,Matrix.one_mul]

theorem readerFrame_ket (D : ℕ) (p : Bool × Reg D) :
    readerFrame D*ᵥQatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (join D p.1 p.2) := by
  simp only [readerFrame,PauliFiniteEnvironmentEvolution.rowRelabel_mulVec,Matrix.one_mulVec]
  exact relabel_ket (FinitePauliControlPrefix.readEquiv D).symm p

noncomputable def localInputFrame (D : ℕ) : Matrix (Reg (D+2)) (Bool × Reg D) ℂ :=
  cleanFrame D*readerFrame D

theorem localInputFrame_ket (D : ℕ) (p : Bool × Reg D) :
    localInputFrame D*ᵥQatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (cleanPoint D (join D p.1 p.2)) := by
  rw [localInputFrame,← Matrix.mulVec_mulVec,readerFrame_ket,cleanFrame_ket]

private theorem identity_tensor_ket {C O I : Type*} [Fintype C] [DecidableEq C]
    [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (L : Matrix O I ℂ) (c : C) (i : I) :
    ((1 : Matrix C C ℂ) ⊗ₖ L)*ᵥQatlib.Foundations.PureStateMath.Ket (c,i)=TensorState (Qatlib.Foundations.PureStateMath.Ket c) (L*ᵥQatlib.Foundations.PureStateMath.Ket i) := by
  funext ⟨a,o⟩
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,TensorState,Matrix.one_apply]

theorem frame_factor (h D : ℕ) :
    frame h D=contextFrame h D*((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ localInputFrame D) := by
  apply matrix_eq_of_kets
  intro ⟨x,p⟩
  simp only [frame_ket,← Matrix.mulVec_mulVec,identity_tensor_ket,localInputFrame_ket,
    tensorState_ket_ket,contextFrame_ket,point]

theorem contextFrame_tensor (h D : ℕ) (x : Reg h) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (D+2))) :
    contextFrame h D*ᵥTensorState (Qatlib.Foundations.PureStateMath.Ket x) ψ=
      wireContextEmbed (controllerEmbedding h D) (counterBackground h D x) ψ := by
  funext z
  simp [contextFrame,contextPoint,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    TensorState,wireContextEmbed,Qatlib.Foundations.PureStateMath.Ket,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ hax
    simp [hax]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

/-- The actual finite control word is renamed tag by tag; no oracle appears. -/
def controlledA (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    List (Instruction (physicalWidth h D)) :=
  renameWord (controllerEmbedding h D) (controlWord Aword b)

noncomputable def controlledTarget (h D : ℕ) (Aword : List (Instruction D)) :
    Matrix (Logical h D) (Logical h D) ℂ :=
  TensorGate (1 : Matrix (Reg h) (Reg h) ℂ) (controlOracle (matrix Aword))

/-- Exact context transport of the complete physical local controller, on
arbitrary counter/local states. This identity does not idealize dirty AND. -/
theorem controlledA_context (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    matrix (controlledA h D Aword b)*contextFrame h D=
      contextFrame h D*((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ matrix (controlWord Aword b)) := by
  apply matrix_eq_of_kets
  intro ⟨x,y⟩
  simp only [← Matrix.mulVec_mulVec,contextFrame_ket,identity_tensor_ket,contextFrame_tensor]
  have hh := context_program (controllerEmbedding h D) (counterBackground h D x)
    (controlWord Aword b) (controlWord_legal Aword b) (Qatlib.Foundations.PureStateMath.Ket y)
  rw [wire_context_ket,run_reflectionCompile,run_reflectionCompile] at hh
  exact hh

private theorem reader_control (D : ℕ) (M : Matrix (Reg D) (Reg D) ℂ) :
    controlLift D M*readerFrame D=readerFrame D*controlOracle M := by
  apply matrix_eq_of_kets
  intro p
  simp only [← Matrix.mulVec_mulVec,readerFrame,PauliFiniteEnvironmentEvolution.rowRelabel_mulVec,
    Matrix.one_mulVec]
  exact controlLift_run_joint D M (Qatlib.Foundations.PureStateMath.Ket p)

private theorem local_control_error (D : ℕ) (Aword : List (Instruction D)) (b : ℕ)
    (hA : reflectionLegal (Aword.map interpret)) :
    ‖matrix (controlWord Aword b)*localInputFrame D-
      localInputFrame D*controlOracle (matrix Aword)‖ ≤
        4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^b := by
  have he : matrix (controlWord Aword b)*localInputFrame D-
      localInputFrame D*controlOracle (matrix Aword)=
      (matrix (controlWord Aword b)*cleanFrame D-
        cleanFrame D*controlLift D (matrix Aword))*readerFrame D := by
    simp only [localInputFrame,Matrix.sub_mul,Matrix.mul_assoc]
    rw [reader_control]
  rw [he]
  calc
    _ ≤ ‖matrix (controlWord Aword b)*cleanFrame D-
        cleanFrame D*controlLift D (matrix Aword)‖*‖readerFrame D‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖matrix (controlWord Aword b)*cleanFrame D-
        cleanFrame D*controlLift D (matrix Aword)‖*1 :=
      mul_le_mul_of_nonneg_left (isometry_norm_le (readerFrame_isometry D)) (norm_nonneg _)
    _ ≤ _ := by
      simpa only [mul_one] using FiniteKnownControlWhole.controlWord_operator_error Aword b hA

private theorem context_tensor_residual {G C O I : Type*}
    [Fintype G] [Fintype C] [DecidableEq C] [Fintype O] [Fintype I]
    (M : Matrix G G ℂ) (K : Matrix G (C × O) ℂ) (S : Matrix O O ℂ)
    (L : Matrix O I ℂ) (T : Matrix I I ℂ)
    (hm : M*K=K*((1 : Matrix C C ℂ) ⊗ₖ S)) :
    M*(K*((1 : Matrix C C ℂ) ⊗ₖ L))-
      (K*((1 : Matrix C C ℂ) ⊗ₖ L))*((1 : Matrix C C ℂ) ⊗ₖ T)=
      K*((1 : Matrix C C ℂ) ⊗ₖ (S*L-L*T)) := by
  calc
    _ = K*(((1 : Matrix C C ℂ) ⊗ₖ S)*((1 : Matrix C C ℂ) ⊗ₖ L)-
          ((1 : Matrix C C ℂ) ⊗ₖ L)*((1 : Matrix C C ℂ) ⊗ₖ T)) := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc M K,hm]
      simp only [Matrix.mul_assoc]
    _ = K*(((1 : Matrix C C ℂ) ⊗ₖ (S*L))-((1 : Matrix C C ℂ) ⊗ₖ (L*T))) := by
      rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
      simp only [Matrix.one_mul]
    _ = _ := by
      congr 1
      ext ⟨c,o⟩ ⟨d,i⟩
      simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]

/-- No loss from an arbitrarily entangled counter. All D old A bits remain
logical inputs; only the real new ladder/comparison/phase/AND bits are zero. -/
theorem controlledA_operator_error (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ)
    (hA : reflectionLegal (Aword.map interpret)) :
    ‖matrix (controlledA h D Aword b)*frame h D-frame h D*controlledTarget h D Aword‖ ≤
      4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^b := by
  rw [frame_factor]
  change ‖matrix (controlledA h D Aword b)*
      (contextFrame h D*((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ localInputFrame D))-
    (contextFrame h D*((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ localInputFrame D))*
      ((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ controlOracle (matrix Aword))‖ ≤ _
  rw [context_tensor_residual _ _ _ _ _ (controlledA_context h D Aword b)]
  have ht : ‖(1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ
      (matrix (controlWord Aword b)*localInputFrame D-localInputFrame D*controlOracle (matrix Aword))‖ ≤
        4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^b := by
    rw [l2_norm_kronecker]
    calc
      _ ≤ 1*‖matrix (controlWord Aword b)*localInputFrame D-
          localInputFrame D*controlOracle (matrix Aword)‖ :=
        mul_le_mul_of_nonneg_right l2_norm_one_le (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using local_control_error D Aword b hA
  calc
    _ ≤ ‖contextFrame h D‖*‖(1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ
        (matrix (controlWord Aword b)*localInputFrame D-localInputFrame D*controlOracle (matrix Aword))‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ 1*(4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^b) :=
      mul_le_mul (isometry_norm_le (contextFrame_isometry h D)) ht (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem controlledA_output_error (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ)
    (hA : reflectionLegal (Aword.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (controlledA h D Aword b)*ᵥ(frame h D*ᵥψ)-
        frame h D*ᵥ(controlledTarget h D Aword*ᵥψ))‖ ≤
      (4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  have hh := l2_norm_mulVec_fromVec_le
    (matrix (controlledA h D Aword b)*frame h D-frame h D*controlledTarget h D Aword) ψ
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (controlledA_operator_error h D Aword b hA) (norm_nonneg _))

theorem controlledA_length_le (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    (controlledA h D Aword b).length≤31*Aword.length := by
  rw [controlledA,renameWord_length]
  exact controlWord_length_le Aword b

theorem controlledA_resources (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    reflectionLegal ((controlledA h D Aword b).map interpret) ∧
      QueryCount (reflectionCompile ((controlledA h D Aword b).map interpret))=0 ∧
      GateCount (reflectionCompile ((controlledA h D Aword b).map interpret))≤31*Aword.length := by
  refine ⟨renameWord_legal _ _ (controlWord_legal Aword b),queryCount_reflectionCompile _,?_⟩
  simpa only [gateCount_reflectionCompile,List.length_map] using controlledA_length_le h D Aword b

theorem controlledA_inverse_matrix (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    matrix (wordAdjoint (controlledA h D Aword b))=(matrix (controlledA h D Aword b))ᴴ :=
  matrix_wordAdjoint _ (controlledA_resources h D Aword b).1

theorem controlledA_inverse_length (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    (wordAdjoint (controlledA h D Aword b)).length=(controlledA h D Aword b).length :=
  wordAdjoint_length _

theorem controlledA_unitary (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ) :
    matrix (controlledA h D Aword b) ∈ Matrix.unitaryGroup (Reg (physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (controlledA_resources h D Aword b).1

theorem controlledTarget_unitary (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    controlledTarget h D Aword ∈ Matrix.unitaryGroup (Logical h D) ℂ :=
  tensorGate_unitary ((Matrix.unitaryGroup (Reg h) ℂ).one_mem)
    (controlOracle_unitary (reflectionProgramMatrix_unitary _ hA))

/-- The actual backward access is the literal inverse of this same common
word. Its complete residual uses the original common initialization frame. -/
theorem controlledA_inverse_output_error (h D : ℕ) (Aword : List (Instruction D)) (b : ℕ)
    (hA : reflectionLegal (Aword.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (wordAdjoint (controlledA h D Aword b))*ᵥ(frame h D*ᵥψ)-
        frame h D*ᵥ((controlledTarget h D Aword)ᴴ*ᵥψ))‖ ≤
      (4*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  rw [controlledA_inverse_matrix]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (controlledA_unitary h D Aword b) (controlledTarget_unitary h D Aword hA) _
    (controlledA_output_error h D Aword b hA) ψ

end QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
