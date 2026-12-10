import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFiber
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Coherent amplitudes of an actual label trial, including its flag branch -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

def labelTrialWord {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ) : List FiniteGateCode :=
  labelFairWord label ++ labelComparator label flag work n

private theorem flag_outside {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup) :
    flag ∉ (List.finRange q).map label := fun h => hd.notMem (List.mem_append_left _ h)

private theorem work_outside {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (w : Fin N) (hw : w ∈ work) : w ∉ (List.finRange q).map label := by
  intro hl
  exact (List.nodup_append.mp hd.of_cons).2.2 w hl w hw rfl

/-- Uniform amplitudes are carried by the actual threshold word, with no flag measurement yet. -/
theorem labelTrialWord_vector {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) (x : Reg N)
    (hl : ∀ i, x (label i) = false) (hf : x flag = false)
    (hc : ∀ w ∈ work, x w = false) :
    Run 1 (finiteCodeCircuit N (labelTrialWord label flag work n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ q • ∑ j : Fin (2 ^ q),
        Qatlib.Foundations.PureStateMath.Ket (Function.update (labelFill label x j) flag (decide (j.val < n))) := by
  have hsplit : finiteCodeCircuit N (labelTrialWord label flag work n) =
      finiteCodeCircuit N (labelFairWord label) ++
        finiteCodeCircuit N (labelComparator label flag work n) := by
    simp [labelTrialWord, finiteCodeCircuit]
  rw [hsplit, run_append, labelFairWord_vector label hinj x hl, finite_phase_word_run]
  change (finiteCodeWordMatrix N (labelComparator label flag work n)) *ᵥ
      (((Real.sqrt 2 : ℂ)⁻¹) ^ q • ∑ j : Fin (2 ^ q), Qatlib.Foundations.PureStateMath.Ket (labelFill label x j)) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := labelComparator_action label hinj flag work hd hw n hn (labelFill label x j)
    (fun w hm => (labelFill_off label x j w (work_outside label flag work hd w hm)).trans (hc w hm))
  rw [labelFill_off label x j flag (flag_outside label flag work hd), hf,
    Bool.false_xor, labelFill_value label hinj] at hj
  simpa only [finite_phase_word_run, ApplyGate] using hj

private theorem flag_selected_sum {N : ℕ} {J : Type*} [Fintype J]
    (flag : Fin N) (o : Fin 2) (c : ℂ) (v : J → Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    labelResetState flag o
      (Collapse (c • ∑ j, v j) (Finset.univ.filter (fun y => labelReadWire flag y = o))) =
      c • ∑ j, labelResetState flag o
        (Collapse (v j) (Finset.univ.filter (fun y => labelReadWire flag y = o))) := by
  by_cases ho : o = 0
  · simp only [labelResetState, if_pos ho]
    change (Projector (Finset.univ.filter (fun y => labelReadWire flag y = o))) *ᵥ
      (c • ∑ j, v j) = c • ∑ j, (Projector _) *ᵥ v j
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  · simp only [labelResetState, if_neg ho]
    change (finiteCodeMatrix N (.x flag.val)) *ᵥ
      ((Projector (Finset.univ.filter (fun y => labelReadWire flag y = o))) *ᵥ
      (c • ∑ j, v j)) = c • ∑ j, (finiteCodeMatrix N (.x flag.val)) *ᵥ ((Projector _) *ᵥ v j)
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sum]

/-- The actual coarse flag measurement and paid reset preserve each whole accepted fiber. -/
theorem labelTrialFlag_vector {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) (x : Reg N)
    (hl : ∀ i, x (label i) = false) (hf : x flag = false)
    (hc : ∀ w ∈ work, x w = false) (o : Fin 2) :
    labelResetState flag o (Collapse
      (Run 1 (finiteCodeCircuit N (labelTrialWord label flag work n)) (Qatlib.Foundations.PureStateMath.Ket x))
      (Finset.univ.filter (fun y => labelReadWire flag y = o))) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ q • ∑ j : Fin (2 ^ q),
        if (if j.val < n then (1 : Fin 2) else 0) = o
        then Qatlib.Foundations.PureStateMath.Ket (labelFill label x j) else 0 := by
  rw [labelTrialWord_vector label hinj flag work hd hw n hn x hl hf hc, flag_selected_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [labelResetState_collapse_basis]
  have hfill : labelFill label x j flag = false :=
    (labelFill_off label x j flag (flag_outside label flag work hd)).trans hf
  have hclear : Function.update
      (Function.update (labelFill label x j) flag (decide (j.val < n))) flag false =
      labelFill label x j := by
    rw [Function.update_idem, ← hfill, Function.update_eq_self]
  rw [hclear]
  by_cases hj : j.val < n <;> simp [labelReadWire, hj]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
