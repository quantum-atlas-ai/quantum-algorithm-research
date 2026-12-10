import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordExecution
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! The existing copy/scanner gate word on sound, unique partial slot lists.
Every valid returned branch cleans exactly, regardless of seed probability.
Only semantic consumers are added: the emitted word, layout and paid gate
resources remain the existing `GrandDAGWord.code`. -/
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
variable (G : GrandRepresentation S κ) (P : PartialGrandSlots G (2^J))
variable (h : MatchesLookup G P.lookup image pre)
include h

private theorem copy_basis_partial (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j=some x) :
    ApplyGate (finiteCodeWordMatrix L (copyCode image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val)) := by
  have hr : (fun i => false ^^
      pre.value (copyInput (bits b a.val) (bits J j.val) (bits R r.val)) i.succ)=bits b x.val := by
    funext i
    have hinput : copyInput (bits b a.val) (bits J j.val) (bits R r.val) =
        GrandDAGScan.sourcePreInput (b := b) (R := R) (J := J) a r j := rfl
    simp only [Bool.false_xor]
    rw [hinput]
    exact h.pre_raw a r j x hj i
  simpa only [hr] using copy_basis_raw image pre e bg
    (bits b a.val) (bits J j.val) (bits R r.val) (fun _ => false)

private theorem clear_basis_partial (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j=some x) :
    ApplyGate (finiteCodeWordMatrix L (clearCode image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (bits b x.val))) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (fun _ => false) (fun _ => false) (bits R r.val) (bits b x.val)) := by
  have hc := source_code_cleanup_partial G P image pre h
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
  have hz : (fun _ : Fin (b+J) => false)=
      Fin.addCases (fun _ : Fin b => false) (fun _ : Fin J => false) := by
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  rw [hz] at hc
  simpa only [clear_extend] using hc

/-- Same actual complete word, same arbitrary injection and same phase-one
action. Neither completeness nor positivity of the seed is assumed. -/
theorem basis_source_partial (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j=some x) :
    ApplyGate (finiteCodeWordMatrix L (code image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (state e bg (bits b a.val) (bits J j.val) (bits R r.val) (fun _ => false))) =
      Qatlib.Foundations.PureStateMath.Ket (state e bg (fun _ => false) (fun _ => false) (bits R r.val) (bits b x.val)) := by
  rw [code,finiteWordMatrix_append,applyGate_mul,
    copy_basis_partial image pre G P h e bg a r j x hj,
    clear_basis_partial image pre G P h e bg a r j x hj]

/-- Arbitrary complex coherent families consume the identical actual word.
Valid partial zero-seed branches are retained with their full amplitudes. -/
theorem coherent_partial (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L) (amplitude : T → ℂ)
    (a : T → Fin n) (r : T → Fin κ) (j : T → Fin (2^J)) (x : T → Fin n)
    (hj : ∀ t,P.lookup (a t) (r t) (j t)=some (x t)) :
    ApplyGate (finiteCodeWordMatrix L (code image pre e))
      (∑ t,amplitude t • Qatlib.Foundations.PureStateMath.Ket (state e (bg t)
        (bits b (a t).val) (bits J (j t).val) (bits R (r t).val) (fun _ => false))) =
      ∑ t,amplitude t • Qatlib.Foundations.PureStateMath.Ket (state e (bg t)
        (fun _ => false) (fun _ => false) (bits R (r t).val) (bits b (x t).val)) := by
  classical
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun v => amplitude t • v)
    (basis_source_partial image pre G P h e (bg t) (a t) (r t) (j t) (x t) (hj t))

end GrandDAGWord
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
