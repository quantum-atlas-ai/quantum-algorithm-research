import QuantumAlgorithmResearch.CouplingCPCharacterization.PhysicalPreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Paid preparation of the actual vacuum and zero site label

The input register is the standard all-zero basis state. The literal prefix
has one X at address 2*i+1 for each site, not a legal-state loader. All work,
environment and label wires remain zero. Classical compiler costs are separate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical

/-- Head-first initialization word, with the actual system high-bit addresses. -/
def compilerVacuumWord (n : ℕ) : List FiniteGateCode :=
  (List.range n).map (fun i => .x (2 * i + 1))

@[simp] theorem compilerVacuumWord_length (n : ℕ) : (compilerVacuumWord n).length = n := by
  simp [compilerVacuumWord]

theorem compilerVacuumWord_legal (n q degree : ℕ) :
    finiteWordLegal (compilerQubits n q degree) (compilerVacuumWord n) = true := by
  simp only [finiteWordLegal, compilerVacuumWord, List.all_map, Function.comp_def,
    List.all_eq_true, List.mem_range, finiteCodeLegal, decide_eq_true_eq]
  intro i hi
  unfold compilerQubits
  omega

private def partialVacuum (N m : ℕ) : Reg N := fun w => decide (w.val < 2 * m ∧ w.val % 2 = 1)

private theorem vacuum_word_run (N m : ℕ) (hm : 2 * m ≤ N) :
    Run 1 (finiteCodeCircuit N (compilerVacuumWord m)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      Qatlib.Foundations.PureStateMath.Ket (partialVacuum N m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hi : 2 * m + 1 < N := by omega
    let w : Fin N := ⟨2 * m + 1, hi⟩
    have hx (x : Reg N) : ApplyGate (finiteCodeMatrix N (.x w.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
      simp only [finiteCodeMatrix, dif_pos w.isLt]
      rw [applyGate_wireGate_ket]
      cases h : x w <;> simp [PauliX, permMatrix]
    have he : Function.update (partialVacuum N m) w (!(partialVacuum N m w)) =
        partialVacuum N (m + 1) := by
      funext v
      by_cases hv : v = w
      · subst v
        simp [partialVacuum, w]
        omega
      · have hval : v.val ≠ 2 * m + 1 := fun h => hv (Fin.ext h)
        rw [Function.update_of_ne hv]
        unfold partialVacuum
        have heq : (v.val < 2 * m ∧ v.val % 2 = 1) ↔
            (v.val < 2 * (m + 1) ∧ v.val % 2 = 1) := by omega
        simp only [heq]
    rw [compilerVacuumWord, List.range_succ, List.map_append, finiteCodeCircuit,
      List.map_append, run_append]
    change Run 1 (finiteCodeCircuit N [.x (2 * m + 1)])
      (Run 1 (finiteCodeCircuit N (compilerVacuumWord m)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) = _
    rw [ih (by omega)]
    change ApplyGate (finiteCodeMatrix N (.x w.val)) (Qatlib.Foundations.PureStateMath.Ket (partialVacuum N m)) = _
    rw [hx, he]

/-- Actual finite-code execution produces precisely the legal vacuum frame. -/
theorem compilerVacuumWord_run {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) :
    Run 1 (finiteCodeCircuit (compilerQubits n q degree) (compilerVacuumWord n))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (graphVacuum G).val (fun _ => false)) := by
  rw [vacuum_word_run _ n (by unfold compilerQubits; omega)]
  congr 1
  funext w
  unfold partialVacuum graphEncode
  by_cases hw : w.val < 2 * n
  · rw [dif_pos hw]
    simp only [graphVacuum]
    have hmod : w.val % 2 = 0 ∨ w.val % 2 = 1 := by omega
    have ht : (2 : ℕ).testBit 1 = true := by decide
    rcases hmod with hmod | hmod <;> norm_num [hmod, hw, ht]
  · simp [hw]

/-- Exact state and counts for the prefix's unique observed trace. -/
theorem compilerVacuumWord_traces {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) :
    observedTraces 1
      (labelPrepend (compilerVacuumWord n) (.halt (I := Reg (compilerQubits n q degree)) true))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      [{ state := Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (graphVacuum G).val (fun _ => false))
         accepted := true, queries := 0, gates := n, measurements := 0, outcomes := [] }] := by
  rw [labelPrepend_traces, compilerVacuumWord_run G q degree]
  simp [observedTraces]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
