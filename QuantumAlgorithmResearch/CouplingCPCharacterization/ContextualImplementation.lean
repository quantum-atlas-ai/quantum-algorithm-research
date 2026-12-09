import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSemantics
import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualApproximation
import QuantumAlgorithmResearch.CouplingCPCharacterization.ReferenceEmbedding
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstruction
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # The complete SAME finite contextual source consumer

Combines the actual syntax ledger, clean encoding, independently specified
source, exact ideal columns/observed-map identity and the whole adaptive raw
reference error. It does not assert a uniform compiler or a sampling speedup.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
set_option autoImplicit false
open FixedWord
open scoped BigOperators

/-- The exact ideal/source identity extends to every off-diagonal reference block. -/
theorem ideal_program_reference_source (r : ℕ)
    (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ) :
    withReference (programMap idealProgram) r (embedReference r X) =
      embedReference r (withReference taggedWeightedLift r X) := by
  rw [embedReference_eq_withReference_embed, embedReference_eq_withReference_embed]
  ext ⟨p,s⟩ ⟨q,t⟩
  exact congrFun (congrFun (ideal_program_source (fun a b => X (a,s) (b,t))) p) q

/-- Actual finite instructions approximate the prescribed tagged source, not a
replacement channel picked after compiling. All physical work/reset errors count. -/
theorem contextual_source_reference_error (r : ℕ)
    (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ) :
    Matrix.traceNorm
      (withReference (programMap contextualProgram) r (embedReference r X) -
       embedReference r (withReference taggedWeightedLift r X)) / 2 ≤
      (1 / 64 : ℝ) * Matrix.traceNorm X := by
  have h := actual_ideal_reference_error r (embedReference r X)
  rw [ideal_program_reference_source, embedReference_traceNorm] at h
  exact h

/-- Complete frozen endpoint, with every source/error obligation a conclusion. -/
theorem contextual_endpoint :
    embedding.conjTranspose * embedding = 1 ∧
    (∀ (site : Bool) (a : GibbsEdge.State),
      ApplyGate (idealPrefix site) (Qatlib.Foundations.PureStateMath.Ket (encode a site 0)) =
        ∑ x : GibbsEdge.State, ∑ env : Fin 4, ∑ label : Bool,
          (GibbsEdge.kraus site env x a / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (encode x label env)) ∧
    (∀ A : Matrix Logical Logical ℂ,
      programMap idealProgram (embed A) = embed (taggedWeightedLift A)) ∧
    (∀ (r : ℕ) (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ),
      Matrix.traceNorm
        (withReference (programMap contextualProgram) r (embedReference r X) -
         embedReference r (withReference taggedWeightedLift r X)) / 2 ≤
        (1 / 64 : ℝ) * Matrix.traceNorm X) :=
  ⟨embedding_isometry, contextual_columns, ideal_program_source,
    contextual_source_reference_error⟩

/-- All eight real syntax paths have charged gates, all measurements and no queries. -/
theorem contextual_path_budget (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) (t : BranchTrace (Reg 11))
    (ht : t ∈ observedTraces 1 contextualProgram ψ) :
    t.queries = 0 ∧ t.gates ≤ 978 ∧ t.measurements = 3 := by
  have hm := List.mem_map.mpr (show ∃ s ∈ observedTraces 1 contextualProgram ψ,
    (s.queries,s.gates,s.measurements) = (t.queries,t.gates,t.measurements) from ⟨t,ht,rfl⟩)
  rw [contextual_program_metadata] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨hq,hg,hm⟩; exact ⟨hq, by omega, hm⟩

/-- One physical non-grand-source step: actual legal syntax, charged paths and
uniform raw/reference error to the ORIGINAL ten-state stationary-ratio source. -/
theorem finite_contextual_step :
    observedWellFormed contextualProgram ∧
    (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) (t : BranchTrace (Reg 11)),
      t ∈ observedTraces 1 contextualProgram ψ →
        t.queries = 0 ∧ t.gates ≤ 978 ∧ t.measurements = 3) ∧
    ¬ GrandObstruction.HasGrand taggedCoupling ∧
    (∀ (r : ℕ) (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ),
      Matrix.traceNorm
        (withReference (programMap contextualProgram) r (embedReference r X) -
         embedReference r (withReference taggedWeightedLift r X)) / 2 ≤
        (1 / 64 : ℝ) * Matrix.traceNorm X) :=
  ⟨contextual_program_wellFormed, contextual_path_budget,
    GrandObstruction.tagged_not_grand, contextual_source_reference_error⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
