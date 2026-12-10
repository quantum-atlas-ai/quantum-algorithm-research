import QuantumAlgorithmResearch.CouplingCPCharacterization.PreRefreshSemantics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # All-path cost of the actual old-label pre-refresh prefix -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical

theorem compilerSiteContinue_paths (n q degree : ℕ) (site : Fin n) (ns : List (Fin n))
    (hdegree : ns.length ≤ degree) (hmax : degree ≤ 6)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) (g h : ℕ)
    (hp : ∀ ψ t, t ∈ observedTraces 1 next ψ →
      t.queries = 0 ∧ t.gates ≤ g ∧ t.measurements ≤ h) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerSiteContinue n q degree site ns next) ψ →
      t.queries = 0 ∧ t.gates ≤ g + 1720 ∧ t.measurements ≤ h + 3 := by
  have hb := compiler_site_gate_bound n q degree site ns hdegree hmax
  rw [(finiteCodeCircuit_counts _ _).2] at hb
  intro ψ t ht
  obtain ⟨hq, hg, hm⟩ := labelPrependErase_continue_paths (compilerSiteWord n q degree site ns)
    (siteEnvironment (siteWire n q degree site)) next g h hp ψ t ht
  simp only [siteEnvironment, List.length_cons, List.length_nil] at hg hm
  exact ⟨hq, by omega, hm⟩

/-- Matches the emitter's q old measurements, ≤q saved conditional X gates,
and the same complete actual site operation. Fresh retry costs are separate. -/
theorem compiler_preRefresh_paths (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) :
    ∀ ψ t, t ∈ observedTraces 1 (compilerPreRefreshProgram n q degree hn rows) ψ →
      t.queries = 0 ∧ t.gates ≤ 1720 + q ∧ t.measurements ≤ q + 3 := by
  have hhalt : ∀ ψ t, t ∈ observedTraces 1 (Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.halt (I := Reg (compilerQubits n q degree)) true) ψ →
      t.queries = 0 ∧ t.gates ≤ 0 ∧ t.measurements ≤ 0 := by
    intro ψ t ht
    simp only [observedTraces, List.mem_singleton] at ht
    subst t
    simp
  have hc (history : List (Fin 2)) :
      ∀ ψ t, t ∈ observedTraces 1
        (compilerSiteContinue n q degree (oldLabelSelect n hn history) (rows (oldLabelSelect n hn history))
          (oldLabelReset (compilerOldLabelWires n q degree) history (.halt true))) ψ →
        t.queries = 0 ∧ t.gates ≤ q + 1720 ∧ t.measurements ≤ 3 := by
    apply compilerSiteContinue_paths _ _ _ _ _ (hdegree _) hmax _ q 0
    simpa only [compilerOldLabelWires, List.length_map, List.length_finRange, Nat.zero_add] using
      oldLabelReset_paths (compilerOldLabelWires n q degree) history (.halt true) 0 0 hhalt
  intro ψ t ht
  obtain ⟨hq, hg, hm⟩ := oldLabelObserve_paths (compilerOldLabelWires n q degree) _ (q + 1720) 3 hc ψ t ht
  simp only [compilerOldLabelWires, List.length_map, List.length_finRange] at hm
  exact ⟨hq, by omega, by omega⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
