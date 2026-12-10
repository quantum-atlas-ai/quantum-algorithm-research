import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetrySemantics
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The actual old-label bit measurements with recorded classical dispatch

Each bit is measured separately, in the emitter's order, before the selected
site runs. All outcomes, including impossible ones, have a continuation. No
coherent SELECT or simultaneous fresh-site sampling is substituted here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

noncomputable def oldLabelObserve {N : ℕ} : List (Fin N) →
    (List (Fin 2) → ObservedCircuit (Reg N)) → ObservedCircuit (Reg N)
  | [], next => next []
  | w :: ws, next => .measure 2 (labelReadWire w)
      (fun o => oldLabelObserve ws (fun history => next (o :: history)))

def oldLabelRecord {N : ℕ} (ws : List (Fin N)) (x : Reg N) : List (Fin 2) :=
  ws.map (fun w => labelReadWire w x)

theorem oldLabelObserve_wellFormed {N : ℕ} (ws : List (Fin N))
    (next : List (Fin 2) → ObservedCircuit (Reg N))
    (hp : ∀ history, observedWellFormed (next history)) :
    observedWellFormed (oldLabelObserve ws next) := by
  induction ws generalizing next with
  | nil => exact hp []
  | cons w ws ih => exact fun o => ih _ (fun history => hp (o :: history))

private theorem projector_basis {N : ℕ} (w : Fin N) (o : Fin 2) (x : Reg N) :
    ApplyGate (labelFlagProjector w o) (Qatlib.Foundations.PureStateMath.Ket x) =
      if labelReadWire w x = o then Qatlib.Foundations.PureStateMath.Ket x else 0 := by
  change Collapse (Qatlib.Foundations.PureStateMath.Ket x) (Finset.univ.filter (fun y => labelReadWire w y = o)) = _
  funext y
  rw [collapse_apply]
  by_cases hy : y = x
  · subst y
    by_cases hx : labelReadWire w x = o <;> simp [Qatlib.Foundations.PureStateMath.Ket, hx]
  · by_cases hx : labelReadWire w x = o <;> simp [Qatlib.Foundations.PureStateMath.Ket, hy, hx]

private theorem projector_matrixUnit {N : ℕ} (w : Fin N) (o : Fin 2) (x y : Reg N) :
    let e := bitVecEquiv N
    let P := relabelGate e (labelFlagProjector w o)
    P * Matrix.single (e x) (e y) 1 * P.conjTranspose =
      if labelReadWire w x = o ∧ labelReadWire w y = o
      then Matrix.single (e x) (e y) 1 else 0 := by
  dsimp only
  rw [← labelPair_ket, labelPair_conjugate, projector_basis, projector_basis]
  by_cases hx : labelReadWire w x = o <;> by_cases hy : labelReadWire w y = o <;>
    simp [hx, hy, labelPair_ket]

/-- On arbitrary raw ket/bra, a shared actual outcome survives iff every old
label bit agrees. The unmodified raw unit then enters its recorded continuation.
No normalization, positive input or product-state premise is needed. -/
theorem oldLabelObserve_matrixUnit {N : ℕ} (ws : List (Fin N))
    (next : List (Fin 2) → ObservedCircuit (Reg N)) (x y : Reg N) :
    let e := bitVecEquiv N
    labelQuantumMap (oldLabelObserve ws next) (Matrix.single (e x) (e y) 1) =
      if oldLabelRecord ws x = oldLabelRecord ws y then
        labelQuantumMap (next (oldLabelRecord ws x)) (Matrix.single (e x) (e y) 1)
      else 0 := by
  induction ws generalizing next with
  | nil => simp [oldLabelObserve, oldLabelRecord]
  | cons w ws ih =>
    dsimp only
    rw [oldLabelObserve, labelQuantumMap_measure]
    simp_rw [projector_matrixUnit]
    by_cases h : labelReadWire w x = labelReadWire w y
    · simp only [← h, and_self, apply_ite, map_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [ih]
      simp only [oldLabelRecord, List.map_cons, List.cons.injEq, h, true_and]
      split_ifs <;> rfl
    · have hz (o : Fin 2) : ¬ (labelReadWire w x = o ∧ labelReadWire w y = o) :=
        fun ho => h (ho.1.trans ho.2.symm)
      simp only [if_neg (hz _), map_zero, Finset.sum_const_zero]
      simp [oldLabelRecord, h]

/-- Every syntactic path pays all old-label measurements, including paths of
zero Born weight; no query or gate is added by the read itself. -/
theorem oldLabelObserve_paths {N : ℕ} (ws : List (Fin N))
    (next : List (Fin 2) → ObservedCircuit (Reg N)) (g h : ℕ)
    (hp : ∀ history ψ t, t ∈ observedTraces 1 (next history) ψ →
      t.queries = 0 ∧ t.gates ≤ g ∧ t.measurements ≤ h) :
    ∀ ψ t, t ∈ observedTraces 1 (oldLabelObserve ws next) ψ →
      t.queries = 0 ∧ t.gates ≤ g ∧ t.measurements ≤ h + ws.length := by
  induction ws generalizing next with
  | nil => simpa [oldLabelObserve] using hp []
  | cons w ws ih =>
    intro ψ t ht
    simp only [oldLabelObserve, observedTraces, List.mem_flatten, List.mem_ofFn] at ht
    obtain ⟨ts, ⟨o, rfl⟩, ht⟩ := ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hq, hg, hm⟩ := ih _ (fun history => hp (o :: history)) _ s hs
    exact ⟨hq, hg, by simpa only [List.length_cons, Nat.add_assoc] using Nat.add_le_add_right hm 1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
