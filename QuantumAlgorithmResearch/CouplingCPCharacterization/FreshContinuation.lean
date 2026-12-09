import QuantumAlgorithmResearch.CouplingCPCharacterization.PreRefreshPaths
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetrySchedule
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Same actual old-label prefix followed by the actual fresh-label retry

Continuation identities below are proved from the emitted measurements and
paid gates. No abstract bind operation or cleanup certificate is assumed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

theorem oldLabelReset_continue_map {N : ℕ} (ws : List (Fin N)) (history : List (Fin 2))
    (next : ObservedCircuit (Reg N)) (A : Operator (2 ^ N)) :
    labelQuantumMap (oldLabelReset ws history next) A =
      labelQuantumMap next (labelQuantumMap (oldLabelReset ws history (.halt true)) A) := by
  induction ws generalizing history A with
  | nil => simp [oldLabelReset]
  | cons w ws ih =>
    cases history with
    | nil => simp [oldLabelReset]
    | cons o history =>
      by_cases ho : o = 0 <;>
        simp only [oldLabelReset, labelResetMeasured, ho, if_true, if_false, labelQuantumMap_prepend]
      · exact ih history A
      · exact ih history _

/-- Every recorded continuation can be followed by the same linear map.
The actual shared measurement record is preserved on both sides. -/
theorem oldLabelObserve_postcompose {N : ℕ} (ws : List (Fin N))
    (next base : List (Fin 2) → ObservedCircuit (Reg N))
    (F : Operator (2 ^ N) →ₗ[ℂ] Operator (2 ^ N))
    (h : ∀ history A, labelQuantumMap (next history) A = F (labelQuantumMap (base history) A))
    (A : Operator (2 ^ N)) :
    labelQuantumMap (oldLabelObserve ws next) A = F (labelQuantumMap (oldLabelObserve ws base) A) := by
  induction ws generalizing next base A with
  | nil => exact h [] A
  | cons w ws ih =>
    simp only [oldLabelObserve, labelQuantumMap_measure, map_sum]
    apply Finset.sum_congr rfl
    intro o _
    exact ih _ _ (fun history => h (o :: history)) _

/-- Complete one-step quantum denotation in the actual emitter order. The
bounded retry has all failure/fallback leaves and occurs AFTER saved-label reset. -/
noncomputable def compilerGraphStepProgram (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k : ℕ) : ObservedCircuit (Reg (compilerQubits n q degree)) :=
  oldLabelObserve (compilerOldLabelWires n q degree) (fun history =>
    let site := oldLabelSelect n hn history
    compilerSiteContinue n q degree site (rows site)
      (oldLabelReset (compilerOldLabelWires n q degree) history
        (labelRetryProgram (compilerLabelWire n q degree) (compilerFlag n q degree)
          (compilerWork n q degree) n k)))

theorem compilerGraphStepProgram_wellFormed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) :
    observedWellFormed (compilerGraphStepProgram n q degree hn rows k) := by
  obtain ⟨hd, hw⟩ := compiler_label_layout n q degree
  apply oldLabelObserve_wellFormed
  intro history
  exact compilerSiteContinue_wellFormed _ _ _ _ _ (hrows _) (fun h => ((hmem _ _).mp h).ne rfl)
    (hdegree _) _ (oldLabelReset_wellFormed _ _ _
      (labelRetryProgram_wellFormed _ _ _ hd hw n k))

noncomputable def compilerGraphStepChannel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ) :
    QuantumChannel (2 ^ compilerQubits n q degree) (2 ^ compilerQubits n q degree) :=
  (observedInstrument 1 (by simp) (relabelObserved (bitVecEquiv _) (compilerGraphStepProgram n q degree hn rows k))
    (relabelObserved_wellFormed _ _ (compilerGraphStepProgram_wellFormed G q degree hn rows hrows hmem hdegree k))).forget

/-- Exact composition on ALL physical operators, not merely clean inputs.
The right side consists of the same two genuine executed CPTP maps. -/
theorem compiler_graph_step_comp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    (compilerGraphStepChannel G q degree hn rows hrows hmem hdegree k).map A =
      labelQuantumMap (labelRetryProgram (compilerLabelWire n q degree) (compilerFlag n q degree)
        (compilerWork n q degree) n k)
        ((compilerPreRefreshChannel G q degree hn rows hrows hmem hdegree).map A) := by
  change labelQuantumMap (compilerGraphStepProgram n q degree hn rows k) A =
    labelQuantumMap _ (labelQuantumMap (compilerPreRefreshProgram n q degree hn rows) A)
  apply oldLabelObserve_postcompose
  intro history B
  rw [compilerSiteContinue_map _ _ _ _ _ (hrows _) (fun h => ((hmem _ _).mp h).ne rfl) (hdegree _),
    compilerSiteContinue_map _ _ _ _ _ (hrows _) (fun h => ((hmem _ _).mp h).ne rfl) (hdegree _),
    oldLabelReset_continue_map]

/-- Whole actual one-step paths, including old reads, site/env reset, saved X,
and every failure of the new-label retry. Expanded tree storage is not charged here. -/
theorem compiler_graph_step_paths (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (k : ℕ) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerGraphStepProgram n q degree hn rows k) ψ →
      t.queries = 0 ∧
      t.gates ≤ 1720 + q + (if n = 2 ^ q then q else k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1)) ∧
      t.measurements ≤ q + 3 + (if n = 2 ^ q then 0 else k * (q + 1)) := by
  obtain ⟨_, hw⟩ := compiler_label_layout n q degree
  let g := if n = 2 ^ q then q else k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1)
  let m := if n = 2 ^ q then 0 else k * (q + 1)
  have hc (history : List (Fin 2)) :
      ∀ ψ t, t ∈ observedTraces 1
        (compilerSiteContinue n q degree (oldLabelSelect n hn history) (rows (oldLabelSelect n hn history))
          (oldLabelReset (compilerOldLabelWires n q degree) history
            (labelRetryProgram (compilerLabelWire n q degree) (compilerFlag n q degree) (compilerWork n q degree) n k))) ψ →
        t.queries = 0 ∧ t.gates ≤ g + q + 1720 ∧ t.measurements ≤ m + 3 := by
    apply compilerSiteContinue_paths _ _ _ _ _ (hdegree _) hmax _ (g + q) m
    simpa only [compilerOldLabelWires, List.length_map, List.length_finRange] using
      oldLabelReset_paths (compilerOldLabelWires n q degree) history _ g m
        (labelRetryProgram_paths _ _ _ hw n k)
  intro ψ t ht
  obtain ⟨hq, hg, hm⟩ := oldLabelObserve_paths (compilerOldLabelWires n q degree) _ (g + q + 1720) (m + 3) hc ψ t ht
  simp only [compilerOldLabelWires, List.length_map, List.length_finRange] at hm
  exact ⟨hq, by change t.gates ≤ 1720 + q + g; omega, by change t.measurements ≤ q + 3 + m; omega⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
