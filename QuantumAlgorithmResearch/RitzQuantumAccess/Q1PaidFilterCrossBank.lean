import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterSquare
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! cross-bank bridge for the ACTUAL BooleanDAG word.
The node bank is shared. Only the output flag changes its physical wire.
There is no supplied code predicate or compressed-corner premise. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterCrossBank
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false
abbrev native {W : ℕ} (p : BooleanDAGWord W 1) := W+p.nodes+1
abbrev width {W : ℕ} (p : BooleanDAGWord W 1) := native p+1
def wires0 {W : ℕ} (p : BooleanDAGWord W 1) : Fin (native p) ↪ Fin (width p) :=
  ⟨Fin.castSucc,by intro i j h; exact Fin.ext (congrArg (fun z : Fin (width p) => z.val) h)⟩
def wires1 {W : ℕ} (p : BooleanDAGWord W 1) : Fin (native p) ↪ Fin (width p) :=
  ⟨(fun i => if hi : i.val<W+p.nodes then ⟨i.val,by
      have hbound := i.isLt
      dsimp only [width,native] at hbound ⊢
      omega⟩
    else Fin.last (native p)),by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (width p) => z.val) h
    have hi := i.isLt; have hj := j.isLt
    dsimp only at hv
    dsimp only [native,width] at hi hj
    by_cases hi0 : i.val<W+p.nodes
    · by_cases hj0 : j.val<W+p.nodes
      · simpa only [dif_pos hi0,dif_pos hj0] using hv
      · simp only [dif_pos hi0,dif_neg hj0,Fin.val_last] at hv
        dsimp only [native,width] at hv
        omega
    · by_cases hj0 : j.val<W+p.nodes
      · simp only [dif_neg hi0,dif_pos hj0,Fin.val_last] at hv
        dsimp only [native,width] at hv
        omega
      · omega⟩
noncomputable def join0 {W : ℕ} (p : BooleanDAGWord W 1) (z : Reg (native p)) : Reg (width p) :=
  wireContextExtend (wires0 p) (fun _ => false) z
noncomputable def join1 {W : ℕ} (p : BooleanDAGWord W 1) (z : Reg (native p)) : Reg (width p) :=
  wireContextExtend (wires1 p) (fun _ => false) z
noncomputable def B0 {W : ℕ} (p : BooleanDAGWord W 1) : Matrix (Reg (width p)) (Reg (native p)) ℂ :=
  finiteBasisPadding (join0 p)
noncomputable def B1 {W : ℕ} (p : BooleanDAGWord W 1) : Matrix (Reg (width p)) (Reg (native p)) ℂ :=
  finiteBasisPadding (join1 p)
noncomputable def C0 {W : ℕ} (p : BooleanDAGWord W 1) : List (ReflectionGate (width p)) :=
  (PaidFilterSquare.checkSteps p).map (knownWireGateMap (wires0 p))
def input {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) (b : Bool) : Reg (native p) :=
  booleanDAGInput W p.nodes 1 x (fun _ => b)
private def body {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) : Reg (W+p.nodes) :=
  fun i => if hi : i.val<W then x ⟨i.val,hi⟩ else false

private theorem input_snoc {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) (b : Bool) :
    input p x b=Fin.snoc (body p x) b := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hn : ¬W+p.nodes<W := by omega
    simp [input,booleanDAGInput,hn]
  · simp [input,booleanDAGInput,body,i.isLt]

private theorem join0_snoc {W : ℕ} (p : BooleanDAGWord W 1) (z : Reg (native p)) :
    join0 p z=Fin.snoc z false := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    have ho : ¬∃ i, wires0 p i=Fin.last (native p) := by
      rintro ⟨i,hi⟩; have hv := congrArg Fin.val hi; have := i.isLt; change i.val=native p at hv; omega
    exact (wire_context_extend _ _ (wires0 p) (fun _ => false)).2.1 z _ ho
  · simp only [Fin.snoc_castSucc]
    exact (wire_context_extend _ _ (wires0 p) (fun _ => false)).1 z i

private theorem join1_snoc {W : ℕ} (p : BooleanDAGWord W 1) (z : Reg (native p)) :
    join1 p z=Fin.snoc (Fin.snoc (Fin.init z) false) (z (Fin.last (W+p.nodes))) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    have he : wires1 p (Fin.last (W+p.nodes))=Fin.last (native p) := by
      simp [wires1]
    rw [←he]
    exact (wire_context_extend _ _ (wires1 p) (fun _ => false)).1 z _
  · simp only [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Fin.snoc_last]
      have ho : ¬∃ i, wires1 p i=(Fin.last (W+p.nodes)).castSucc := by
        rintro ⟨i,hi⟩
        have hv := congrArg Fin.val hi
        dsimp only [wires1,Function.Embedding.coeFn_mk] at hv
        split_ifs at hv <;> dsimp only [Fin.val_last,Fin.val_castSucc] at hv <;> omega
      exact (wire_context_extend _ _ (wires1 p) (fun _ => false)).2.1 z _ ho
    · simp only [Fin.snoc_castSucc,Fin.init]
      have he : wires1 p k.castSucc=k.castSucc.castSucc := by
        simp only [wires1,Function.Embedding.coeFn_mk,Fin.val_castSucc,dif_pos k.isLt]
        apply Fin.ext
        rfl
      rw [←he]
      exact (wire_context_extend _ _ (wires1 p) (fun _ => false)).1 z _

/-- Both physical banks contain the same fully clean raw input. -/
theorem join_pad {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) :
    join0 p (PaidFilterSquare.pad p x)=join1 p (PaidFilterSquare.pad p x) := by
  change join0 p (input p x false)=join1 p (input p x false)
  rw [join0_snoc,join1_snoc,input_snoc]
  simp only [Fin.init_snoc,Fin.snoc_last]

private theorem project_output {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) (b : Bool) :
    (B1 p)ᴴ *ᵥ Qatlib.Foundations.PureStateMath.Ket (join0 p (input p x b))=
      if b then 0 else Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x) := by
  have hj : Function.Injective (join1 p) :=
    (wire_context_extend _ _ (wires1 p) (fun _ => false)).2.2
  cases b
  · have he : join0 p (input p x false)=join1 p (PaidFilterSquare.pad p x) := join_pad p x
    funext z
    simp [B1,Matrix.mulVec,dotProduct,finiteBasisPadding,Qatlib.Foundations.PureStateMath.Ket,he,hj.eq_iff,eq_comm]
  · funext z
    have hn : join0 p (input p x true)≠join1 p z := by
      intro h
      have hv := congrFun h (Fin.last (W+p.nodes)).castSucc
      have hf : (true : Bool)=false := by
        simpa only [join0_snoc,join1_snoc,input_snoc,Fin.snoc_castSucc,Fin.snoc_last] using hv
      cases hf
    simp [B1,Matrix.mulVec,dotProduct,finiteBasisPadding,Qatlib.Foundations.PureStateMath.Ket,hn]

private theorem check_run {W : ℕ} (p : BooleanDAGWord W 1) (x : Reg W) :
    reflectionProgramMatrix (C0 p) *ᵥ Qatlib.Foundations.PureStateMath.Ket (join0 p (PaidFilterSquare.pad p x))=
      Qatlib.Foundations.PureStateMath.Ket (join0 p (input p x (PaidFilterSquare.bit p x))) := by
  have hr := boolean_dag_basis p.graph p.output x (fun _ => false)
  have ho : booleanDAGOutput p.graph p.output x (fun _ => false)=
      (fun _ => PaidFilterSquare.bit p x) := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp only [booleanDAGOutput,PaidFilterSquare.bit,Bool.false_xor]
  rw [ho] at hr
  change Run 1 (reflectionCompile (PaidFilterSquare.checkSteps p))
    (Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x))=Qatlib.Foundations.PureStateMath.Ket (input p x (PaidFilterSquare.bit p x)) at hr
  have hm := wire_context_program (native p) (width p) (wires0 p) (fun _ => false)
    (PaidFilterSquare.checkSteps p) (boolean_dag_resources p.graph p.output).1
    (Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x))
  rw [wire_context_ket,hr,wire_context_ket] at hm
  simpa only [C0,join0,run_reflectionCompile,ApplyGate] using hm

/-- Actual shared-node checker: flag0 is preserved as a real failure label;
projection into the flag1 frame discards it precisely when it is true. -/
theorem cross_bank {W : ℕ} (p : BooleanDAGWord W 1) :
    (B1 p)ᴴ*reflectionProgramMatrix (C0 p)*B0 p*PaidFilterSquare.padFrame p=
      PaidFilterSquare.padFrame p*Matrix.diagonal
        (fun x : Reg W => if PaidFilterSquare.bit p x then (0:ℂ) else 1) := by
  have hb (x : Reg W) :
      ((B1 p)ᴴ*reflectionProgramMatrix (C0 p)*B0 p*PaidFilterSquare.padFrame p) *ᵥ Qatlib.Foundations.PureStateMath.Ket x=
        if PaidFilterSquare.bit p x then 0 else Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x) := by
    have hp : PaidFilterSquare.padFrame p *ᵥ Qatlib.Foundations.PureStateMath.Ket x=Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x) :=
      finiteBasisPadState_ket (PaidFilterSquare.pad p) x
    have hj : B0 p *ᵥ Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x)=Qatlib.Foundations.PureStateMath.Ket (join0 p (PaidFilterSquare.pad p x)) :=
      finiteBasisPadState_ket (join0 p) (PaidFilterSquare.pad p x)
    simp only [←Matrix.mulVec_mulVec]
    rw [hp,hj,check_run,project_output]
  ext y x
  have hv := congrFun (hb x) y
  have he : ((B1 p)ᴴ*reflectionProgramMatrix (C0 p)*B0 p*PaidFilterSquare.padFrame p) y x=
      (if PaidFilterSquare.bit p x then (0 : Qatlib.Foundations.PureStateMath.QState (Reg (native p))) else Qatlib.Foundations.PureStateMath.Ket (PaidFilterSquare.pad p x)) y := by
    simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hv
  rw [he,Matrix.mul_diagonal]
  cases PaidFilterSquare.bit p x <;>
    simp [PaidFilterSquare.padFrame,finiteBasisPadding,Qatlib.Foundations.PureStateMath.Ket]

end QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterCrossBank
