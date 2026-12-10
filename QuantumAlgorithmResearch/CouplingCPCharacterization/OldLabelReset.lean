import QuantumAlgorithmResearch.CouplingCPCharacterization.OldLabelRead
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Paid conditional resets from the previously recorded old label

These are only conditional X gates, after the site update, not a second label
measurement. Their continuation can be the actual bounded fresh-label retry.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

noncomputable def oldLabelReset {N : ℕ} : List (Fin N) → List (Fin 2) →
    ObservedCircuit (Reg N) → ObservedCircuit (Reg N)
  | w :: ws, o :: history, next => labelResetMeasured w o (oldLabelReset ws history next)
  | _, _, next => next

theorem oldLabelReset_wellFormed {N : ℕ} (ws : List (Fin N)) (history : List (Fin 2))
    (next : ObservedCircuit (Reg N)) (hp : observedWellFormed next) :
    observedWellFormed (oldLabelReset ws history next) := by
  induction ws generalizing history with
  | nil => exact hp
  | cons w ws ih =>
    cases history with
    | nil => exact hp
    | cons o history => exact labelResetMeasured_wellFormed w o _ (ih history)

private theorem matching_reset {N : ℕ} (w : Fin N) (next : ObservedCircuit (Reg N))
    (x y : Reg N) (h : labelReadWire w x = labelReadWire w y) :
    labelQuantumMap (labelResetMeasured w (labelReadWire w x) next)
      (Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1) =
      labelQuantumMap next (Matrix.single (bitVecEquiv N (Function.update x w false))
        (bitVecEquiv N (Function.update y w false)) 1) := by
  have hxy : x w = y w := by
    cases hx : x w <;> cases hy : y w <;> simp_all [labelReadWire]
  cases hx : x w
  · have hy : y w = false := hxy.symm.trans hx
    have hux : Function.update x w false = x := by rw [← hx, Function.update_eq_self]
    have huy : Function.update y w false = y := by rw [← hy, Function.update_eq_self]
    simp [labelResetMeasured, labelReadWire, hx, hux, huy]
  · have hy : y w = true := hxy.symm.trans hx
    rw [show labelReadWire w x = 1 by simp [labelReadWire, hx],
      labelResetMeasured, if_neg (by decide : ¬ (1 : Fin 2) = 0)]
    rw [labelQuantumMap_prepend]
    have hu : finiteCodeWordMatrix N [.x w.val] = finiteCodeMatrix N (.x w.val) := by
      simp [finiteCodeWordMatrix]
    rw [hu, ← labelPair_ket, labelPair_conjugate]
    have ha (z : Reg N) (hz : z w = true) :
        ApplyGate (finiteCodeMatrix N (.x w.val)) (Qatlib.Foundations.PureStateMath.Ket z) = Qatlib.Foundations.PureStateMath.Ket (Function.update z w false) := by
      simp only [finiteCodeMatrix, dif_pos w.isLt]
      rw [applyGate_wireGate_ket]
      simp [PauliX, permMatrix, hz]
    rw [ha x hx, ha y hy, labelPair_ket]

private theorem record_update {N : ℕ} (ws : List (Fin N)) (w : Fin N) (hw : w ∉ ws)
    (x : Reg N) : oldLabelRecord ws (Function.update x w false) = oldLabelRecord ws x := by
  unfold oldLabelRecord
  apply List.map_congr_left
  intro v hv
  have hvw : v ≠ w := by intro he; subst v; exact hw hv
  simp only [labelReadWire, Function.update_of_ne hvw]

private theorem cleared_update {N : ℕ} (ws : List (Fin N)) (w : Fin N) (_hw : w ∉ ws)
    (x : Reg N) : labelCleared ws (Function.update x w false) = labelCleared (w :: ws) x := by
  funext v
  by_cases hv : v ∈ ws
  · simp [labelCleared, hv]
  · by_cases he : v = w
    · subst v
      simp [labelCleared]
    · simp [labelCleared, hv, he, Function.update_of_ne]

/-- Reset using the saved matching old-label record, with no remeasurement.
The proof applies to any coherent outside ket/bra and any continuation. -/
theorem oldLabelReset_matrixUnit {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup)
    (next : ObservedCircuit (Reg N)) (x y : Reg N)
    (h : oldLabelRecord ws x = oldLabelRecord ws y) :
    labelQuantumMap (oldLabelReset ws (oldLabelRecord ws x) next)
      (Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1) =
      labelQuantumMap next (Matrix.single (bitVecEquiv N (labelCleared ws x))
        (bitVecEquiv N (labelCleared ws y)) 1) := by
  induction ws generalizing x y with
  | nil =>
    have hc (z : Reg N) : labelCleared [] z = z := by funext v; simp [labelCleared]
    simp [oldLabelReset, hc]
  | cons w ws ih =>
    have hh : labelReadWire w x = labelReadWire w y ∧ oldLabelRecord ws x = oldLabelRecord ws y := by
      simpa only [oldLabelRecord, List.map_cons, List.cons.injEq] using h
    simp only [oldLabelRecord, List.map_cons, oldLabelReset]
    rw [matching_reset w _ x y hh.1]
    change labelQuantumMap (oldLabelReset ws (oldLabelRecord ws x) next) _ = _
    rw [← record_update ws w hd.notMem x]
    rw [ih hd.of_cons (Function.update x w false) (Function.update y w false)
      (by simpa only [record_update ws w hd.notMem] using hh.2)]
    rw [cleared_update ws w hd.notMem, cleared_update ws w hd.notMem]

/-- Conditional resets use at most one paid X per recorded wire and add no
measurement or query, even for histories that have zero Born weight. -/
theorem oldLabelReset_paths {N : ℕ} (ws : List (Fin N)) (history : List (Fin 2))
    (next : ObservedCircuit (Reg N)) (g h : ℕ)
    (hp : ∀ ψ t, t ∈ observedTraces 1 next ψ →
      t.queries = 0 ∧ t.gates ≤ g ∧ t.measurements ≤ h) :
    ∀ ψ t, t ∈ observedTraces 1 (oldLabelReset ws history next) ψ →
      t.queries = 0 ∧ t.gates ≤ g + ws.length ∧ t.measurements ≤ h := by
  induction ws generalizing history with
  | nil => simpa [oldLabelReset] using hp
  | cons w ws ih =>
    cases history with
    | nil =>
      intro ψ t ht
      obtain ⟨hq, hg, hm⟩ := hp ψ t ht
      exact ⟨hq, hg.trans (by omega), hm⟩
    | cons o history =>
      intro ψ t ht
      rw [oldLabelReset, labelResetMeasured_traces] at ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hq, hg, hm⟩ := ih history _ s hs
      refine ⟨hq, ?_, hm⟩
      simp only [List.length_cons]
      split_ifs <;> omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
