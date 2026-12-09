import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordLayout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! The actual copy-x ++ scanner word on the same physical banks. Copy never
masks raw values by validity. Classical primitive contracts imply phase-one
cleanup on valid support; arbitrary coherent outside families are retained. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open GrandDAGScan
open scoped BigOperators
namespace GrandDAGWord
variable {n κ b J R L : ℕ} {S : CouplingSource (Fin n)}
variable (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)

def copyCode (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) : List FiniteGateCode :=
  grandBooleanCode pre.graph (fun i => pre.out i.succ)
    ((copyWire b J R pre.nodes (block image pre).nodes).trans e)

def clearCode (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) : List FiniteGateCode :=
  grandBooleanCode (block image pre).graph (block image pre).out
    ((clearWire b J R pre.nodes (block image pre).nodes).trans e)

def code (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) : List FiniteGateCode := copyCode image pre e ++ clearCode image pre e

/-- Raw invalid values are copied as supplied by the primitive DAG. Output
targets may initially be arbitrary; only both node-work regions start zero. -/
theorem copy_basis_raw (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b) :
    ApplyGate (finiteCodeWordMatrix L (copyCode image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg a j r (fun i => x i ^^ pre.value (copyInput a j r) i.succ)) := by
  have h := grandBooleanCode_basis pre.graph (fun i => pre.out i.succ)
    ((copyWire b J R pre.nodes (block image pre).nodes).trans e) (state e bg a j r x) (copyInput a j r) x
  change ApplyGate (finiteCodeWordMatrix L (copyCode image pre e))
    (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend _ (state e bg a j r x)
      (booleanDAGInput (b+R+J) pre.nodes b (copyInput a j r) x))) =
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend _ (state e bg a j r x)
      (booleanDAGInput (b+R+J) pre.nodes b (copyInput a j r)
        (fun i => x i ^^ pre.value (copyInput a j r) i.succ))) at h
  simpa only [copy_extend] using h

/-- Full raw clear-stage action, including nonzero or malformed old/rank
banks. No totalization of the primitive preimage outputs is assumed. -/
theorem clear_basis_raw (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b) :
    ApplyGate (finiteCodeWordMatrix L (clearCode image pre e)) (Qatlib.Foundations.PureStateMath.Ket (state e bg a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (fun i => a i ^^ image.value (Fin.addCases x r) i)
        (fun i => j i ^^ scanBit image pre (Fin.addCases x r) i) r x) := by
  have hc := GrandDAGScan.code_basis image pre
    ((clearWire b J R pre.nodes (block image pre).nodes).trans e)
    (state e bg a j r x) (Fin.addCases x r) (Fin.addCases a j)
  have ho : outputValue image pre (Fin.addCases x r) (Fin.addCases a j) =
      Fin.addCases (fun i => a i ^^ image.value (Fin.addCases x r) i)
        (fun i => j i ^^ scanBit image pre (Fin.addCases x r) i) := by
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [outputValue]
  rw [ho] at hc
  simpa only [clearCode, clear_extend] using hc

/-- Every raw bank column of the SAME complete word. Both scratch regions
are restored; no source legality, initial output zero or quantum certificate
is required for this XOR action. -/
theorem basis_raw (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b) :
    let x' := fun i => x i ^^ pre.value (copyInput a j r) i.succ
    ApplyGate (finiteCodeWordMatrix L (code image pre e)) (Qatlib.Foundations.PureStateMath.Ket (state e bg a j r x)) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (fun i => a i ^^ image.value (Fin.addCases x' r) i)
        (fun i => j i ^^ scanBit image pre (Fin.addCases x' r) i) r x') := by
  dsimp only
  rw [code, finiteWordMatrix_append, applyGate_mul, copy_basis_raw, clear_basis_raw]

variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (h : Matches G P image pre)
include h

theorem copy_basis_source (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j = some x) :
    ApplyGate (finiteCodeWordMatrix L (copyCode image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val)) := by
  have hr : (fun i => false ^^
      pre.value (copyInput (bits b a.val) (bits J j.val) (bits R r.val)) i.succ) = bits b x.val := by
    funext i
    have hinput : copyInput (bits b a.val) (bits J j.val) (bits R r.val) =
        GrandDAGScan.sourcePreInput (b := b) (R := R) (J := J) a r j := rfl
    simp only [Bool.false_xor]
    rw [hinput]
    exact h.pre_raw a r j x hj i
  simpa only [hr] using copy_basis_raw image pre e bg
    (bits b a.val) (bits J j.val) (bits R r.val) (fun _ => false)

theorem clear_basis_source (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j = some x) :
    ApplyGate (finiteCodeWordMatrix L (clearCode image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val))) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (fun _ => false) (fun _ => false) (bits R r.val) (bits b x.val)) := by
  have hc := source_code_cleanup G P image pre h
    ((clearWire b J R pre.nodes (block image pre).nodes).trans e)
    (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val)) a r j x hj
  change ApplyGate (finiteCodeWordMatrix L (clearCode image pre e))
    (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend _
      (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val))
      (booleanDAGInput (b+R) (block image pre).nodes (b+J)
        (Fin.addCases (bits b x.val) (bits R r.val))
        (Fin.addCases (bits b a.val) (bits J j.val))))) =
    Qatlib.Foundations.PureStateMath.Ket (wireContextExtend _
      (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val))
      (booleanDAGInput (b+R) (block image pre).nodes (b+J)
        (Fin.addCases (bits b x.val) (bits R r.val)) (fun _ => false))) at hc
  have hz : (fun _ : Fin (b+J) => false) =
      Fin.addCases (fun _ : Fin b => false) (fun _ : Fin J => false) := by
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  rw [hz] at hc
  simpa only [clear_extend] using hc

/-- The original source banks are transformed by one concrete concatenated
finite word. No comparison permutation or desired quantum-output premise is
used. Both scratch blocks and old/rank are exactly zero afterwards. -/
theorem basis_source (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j = some x) :
    ApplyGate (finiteCodeWordMatrix L (code image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (fun _ => false) (fun _ => false) (bits R r.val) (bits b x.val)) := by
  rw [code, finiteWordMatrix_append, applyGate_mul,
    copy_basis_source image pre G P h e bg a r j x hj,
    clear_basis_source image pre G P h e bg a r j x hj]

theorem coherent_source (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (T : Type) [Fintype T]
    (bg : T → Reg L) (amplitude : T → ℂ)
    (a : T → Fin n) (r : T → Fin κ) (j : T → Fin (2^J)) (x : T → Fin n)
    (hj : ∀ t, P.lookup (a t) (r t) (j t) = some (x t)) :
    ApplyGate (finiteCodeWordMatrix L (code image pre e))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (state e (bg t)
        (bits b (a t).val) (bits J (j t).val) (bits R (r t).val) (fun _ => false))) =
      ∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (state e (bg t)
        (fun _ => false) (fun _ => false) (bits R (r t).val) (bits b (x t).val)) := by
  classical
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun v => amplitude t • v)
    (basis_source image pre G P h e (bg t) (a t) (r t) (j t) (x t) (hj t))

omit h in
/-- Same-word legality and resources, independent of source correctness and
of its executed matrix identity. Full pre DAG compute/uncompute is paid even
though its validity output is not copied. -/
theorem resources (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) :
    finiteWordLegal L (code image pre e) = true ∧
      QueryCount (finiteCodeCircuit L (code image pre e)) = 0 ∧
      GateCount (finiteCodeCircuit L (code image pre e)) = (code image pre e).length ∧
      (code image pre e).length ≤ 30*(pre.nodes+(block image pre).nodes)+2*b+J := by
  have hc := grandBooleanCode_resources pre.graph (fun i => pre.out i.succ)
    ((copyWire b J R pre.nodes (block image pre).nodes).trans e)
  have hs := grandBooleanCode_resources (block image pre).graph (block image pre).out
    ((clearWire b J R pre.nodes (block image pre).nodes).trans e)
  refine ⟨?_, (finiteCodeCircuit_counts L _).1, (finiteCodeCircuit_counts L _).2, ?_⟩
  · simpa only [code, copyCode, clearCode, finiteWordLegal, List.all_append, Bool.and_eq_true]
      using And.intro hc.1 hs.1
  · change (copyCode image pre e ++ clearCode image pre e).length ≤ _
    rw [List.length_append]
    dsimp only [copyCode, clearCode]
    omega

omit h in
theorem unitary (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) :
    finiteCodeWordMatrix L (code image pre e) ∈ Matrix.unitaryGroup (Reg L) ℂ :=
  (finite_code_word_determinant_invariant L _ (resources image pre e).1).1
end GrandDAGWord
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
