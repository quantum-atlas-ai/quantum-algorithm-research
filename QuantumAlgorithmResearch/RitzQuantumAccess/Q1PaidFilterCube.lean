import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterCrossBank
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! literal three-U/two-checker consumer. The same
checker nodes are reused; two physical history flags are retained. Only the
successful clean-code corner is a cube. The invalid-bit premise is generic
and must be discharged by an actual code-image consumer. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterCube
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
abbrev width {W : ℕ} (p : BooleanDAGWord W 1) := PaidFilterCrossBank.width p
noncomputable def headSteps {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p)) :=
  (PaidFilterSquare.oldSteps p gs).map (knownWireGateMap (PaidFilterCrossBank.wires0 p))
noncomputable def tailSteps {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p)) :=
  (PaidFilterSquare.steps p gs).map (knownWireGateMap (PaidFilterCrossBank.wires1 p))
noncomputable def steps {W : ℕ} (p : BooleanDAGWord W 1) (gs : List (ReflectionGate W)) :
    List (ReflectionGate (width p)) := headSteps p gs ++ PaidFilterCrossBank.C0 p ++ tailSteps p gs
noncomputable def frame {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) : Matrix (Reg (width p)) I ℂ :=
  PaidFilterCrossBank.B1 p*PaidFilterSquare.codeFrame p e

/-- All outside contents are arbitrary; the local source includes every
checker node and its output flag, without a hidden clean-work restriction. -/
private theorem context_word {a L : ℕ} (f : Fin a ↪ Fin L) (s : Reg L)
    (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap f))*
        finiteBasisPadding (wireContextExtend f s)=
      finiteBasisPadding (wireContextExtend f s)*reflectionProgramMatrix gs := by
  have hf (psi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
      finiteBasisPadding (wireContextExtend f s) *ᵥ psi=wireContextEmbed f s psi := by
    funext z
    simp [finiteBasisPadding,Matrix.mulVec,dotProduct,wireContextEmbed,Qatlib.Foundations.PureStateMath.Ket,mul_comm]
  apply Matrix.ext_iff_mulVec.mpr
  intro psi
  simp only [←Matrix.mulVec_mulVec]
  rw [hf,hf]
  simpa only [run_reflectionCompile,ApplyGate] using wire_context_program a L f s gs hgs psi

private theorem banks_pad {W : ℕ} (p : BooleanDAGWord W 1) :
    PaidFilterCrossBank.B0 p*PaidFilterSquare.padFrame p=
      PaidFilterCrossBank.B1 p*PaidFilterSquare.padFrame p := by
  ext z x
  simp [PaidFilterCrossBank.B0,PaidFilterCrossBank.B1,PaidFilterSquare.padFrame,
    Matrix.mul_apply,finiteBasisPadding,PaidFilterCrossBank.join_pad]

theorem frame_isometry {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame p e) := by
  have hb : (PaidFilterCrossBank.B1 p)ᴴ*PaidFilterCrossBank.B1 p=1 :=
    finiteBasisPadding_isometry (PaidFilterCrossBank.join1 p)
      (wire_context_extend _ _ (PaidFilterCrossBank.wires1 p) (fun _ => false)).2.2
  have hf := PaidFilterSquare.frame_isometry p e he
  change (PaidFilterCrossBank.B1 p*PaidFilterSquare.codeFrame p e)ᴴ*
    (PaidFilterCrossBank.B1 p*PaidFilterSquare.codeFrame p e)=1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (PaidFilterSquare.codeFrame p e)ᴴ*((PaidFilterCrossBank.B1 p)ᴴ*
        PaidFilterCrossBank.B1 p)*PaidFilterSquare.codeFrame p e := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hb,Matrix.mul_one]; exact hf

theorem cube_corner {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x)) :
    (frame p e)ᴴ*reflectionProgramMatrix (steps p gs)*frame p e=
      ((finiteBasisPadding e)ᴴ*reflectionProgramMatrix gs*finiteBasisPadding e)^3 := by
  let P := PaidFilterSquare.padFrame p
  let E := finiteBasisPadding e
  let B0 := PaidFilterCrossBank.B0 p
  let B1 := PaidFilterCrossBank.B1 p
  let A := reflectionProgramMatrix (headSteps p gs)
  let C := reflectionProgramMatrix (PaidFilterCrossBank.C0 p)
  let Q := reflectionProgramMatrix (tailSteps p gs)
  let S := reflectionProgramMatrix (PaidFilterSquare.steps p gs)
  let U := reflectionProgramMatrix gs
  let N := P*E
  let F := B1*N
  let T := Eᴴ*U*E
  have ho := knownWireMapList_legal (PaidFilterSquare.oldWires p) gs hgs
  have hs := (PaidFilterSquare.resources p gs hgs).1
  have h0 : A*B0=B0*reflectionProgramMatrix (PaidFilterSquare.oldSteps p gs) :=
    context_word (PaidFilterCrossBank.wires0 p) (fun _ => false) _ ho
  have h1 : Q*B1=B1*S := context_word (PaidFilterCrossBank.wires1 p) (fun _ => false) _ hs
  have hL : B1ᴴ*Q=S*B1ᴴ := PaidFilterSquare.unitary_frame_left Q S B1
    (reflectionProgramMatrix_unitary _ (knownWireMapList_legal (PaidFilterCrossBank.wires1 p) _ hs))
    (reflectionProgramMatrix_unitary _ hs) h1
  have hOld : A*(B1*P)=(B0*P)*U := by
    rw [←banks_pad p,←Matrix.mul_assoc,h0,Matrix.mul_assoc,PaidFilterSquare.old_word_frame p gs hgs]
    simp only [Matrix.mul_assoc,P,U]
  have hD : Matrix.diagonal (fun x : Reg W => if PaidFilterSquare.bit p x then (0:ℂ) else 1)=E*Eᴴ := by
    rw [PaidFilterSquare.padding_image_projector e he]
    ext x y
    by_cases hxy : x=y
    · subst y
      by_cases hx : ∃ i, e i=x <;> simp [hbit,hx]
    · simp [hxy]
  have hH : B1ᴴ*C*A*F=N*T := by
    calc
      _ = B1ᴴ*C*(A*(B1*P))*E := by dsimp only [F,N]; simp only [Matrix.mul_assoc]
      _ = (B1ᴴ*C*B0*P)*U*E := by rw [hOld]; simp only [Matrix.mul_assoc]
      _ = P*(E*Eᴴ)*U*E := by rw [PaidFilterCrossBank.cross_bank p,hD]
      _ = N*T := by dsimp only [N,T]; simp only [Matrix.mul_assoc]
  have hSq := PaidFilterSquare.square_corner p e he gs hgs hbit
  change Nᴴ*S*N=T^2 at hSq
  have hm : reflectionProgramMatrix (steps p gs)=Q*C*A := by
    simp only [steps,reflectionProgramMatrix_append,A,C,Q,Matrix.mul_assoc]
  change Fᴴ*reflectionProgramMatrix (steps p gs)*F=T^3
  rw [hm]
  calc
    _ = Nᴴ*(B1ᴴ*Q)*C*A*F := by dsimp only [F]; simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = Nᴴ*S*(B1ᴴ*C*A*F) := by rw [hL]; simp only [Matrix.mul_assoc]
    _ = (Nᴴ*S*N)*T := by rw [hH]; simp only [Matrix.mul_assoc]
    _ = T^3 := by rw [hSq]; exact (pow_succ T 2).symm

theorem resources {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) :
    reflectionLegal (steps p gs) ∧
      (steps p gs).length=3*gs.length+2*(PaidFilterSquare.checkSteps p).length ∧
      (steps p gs).length ≤ 3*gs.length+60*p.nodes+2 ∧
      QueryCount (reflectionCompile (steps p gs))=0 ∧
      GateCount (reflectionCompile (steps p gs))=(steps p gs).length ∧
      reflectionProgramMatrix (steps p gs) ∈ Matrix.unitaryGroup (Reg (width p)) ℂ ∧
      width p=W+p.nodes+2 := by
  have ho := knownWireMapList_legal (PaidFilterSquare.oldWires p) gs hgs
  have hc := boolean_dag_resources p.graph p.output
  have hs := PaidFilterSquare.resources p gs hgs
  have hl : reflectionLegal (steps p gs) := by
    simp only [steps,reflectionLegal_append]
    exact ⟨⟨knownWireMapList_legal _ _ ho,knownWireMapList_legal _ _ hc.1⟩,
      knownWireMapList_legal _ _ hs.1⟩
  have hn : (steps p gs).length=3*gs.length+2*(PaidFilterSquare.checkSteps p).length := by
    simp only [steps,headSteps,tailSteps,PaidFilterCrossBank.C0,List.length_append,List.length_map,
      PaidFilterSquare.steps,PaidFilterSquare.oldSteps]
    omega
  refine ⟨hl,hn,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ hl,rfl⟩
  have hb : (PaidFilterSquare.checkSteps p).length ≤ 30*p.nodes+1 := hc.2.1
  omega

end QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterCube
